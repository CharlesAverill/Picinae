(* Long-buffer setup, alignment, REP iteration and saved-register restoration. *)
Require Import Picinae_i386.
From Stdlib Require Import NArith Lia.
From Picinae.coqettu.codex.x86 Require Import
  i386_common i386_bits i386_memory i386_byte_search i386_strings.
Import X86Notations.
Open Scope N.
From Picinae.coqettu.codex.x86 Require Import i386_byte_fill memset_i386 memset_support.

Lemma memset_long_entry_segment:forall s0 s (PRE0:memset_pre s0) t1,
  memset_dispatch s0 s /\ 62<memset_count s0 ->
  nextinv memset_i386 (memset_invs s0) memset_exit false ((Addr 0x75e90,s)::t1).
Proof.
  intros s0 s PRE0 t1 PRE. unfold memset_dispatch,memset_frame in PRE.
  destruct PRE as [((SP & BX & SI & BP & RD & WR & DF) & DI & MEM & CX) LONG].
  assert (SEED:memset_seed s0=setmem 32 LittleE 4 (s0 V_MEM32) (12+s0 R_ESP) (s0 R_EDI)).
  { unfold memset_seed. rewrite (proj2 (N.ltb_lt _ _) LONG). reflexivity. }
  pose proof (memset_byte_bound s0) as C.
  pose proof (fill_scast64_small (memset_char s0) (N.lt_trans _ _ (2^31) C eq_refl)) as SC.
  pose proof (fill_scast64_small 16843009 eq_refl) as SCNUM.
  assert (NB:memset_count s0<=2^32) by (apply N.lt_le_incl,memset_count_bound).
  assert (WB:memset_char s0*16843009<2^32).
  { set (c:=memset_char s0) in *;clearbody c;clear - C;nia. }
  pose proof (byte_fill_tail (memset_seed s0) (memset_seed s0) (cdecl_arg s0) (memset_char s0)
    (memset_count s0) 0 0 4 (memset_char s0*16843009) NB ltac:(clear - LONG;lia)
    (memset_repeat32_lanes _ C) (byte_fill_initial (memset_seed s0) (cdecl_arg s0) (memset_char s0) (memset_count s0))) as STEP.
  rewrite N.sub_0_r in STEP.
  repeat x86_step.
  all: unfold memset_align,memset_long_start,memset_frame;psimpl;elimstore;psimpl.
  all: fold (memset_char s0);fold (cdecl_arg s0).
  all: rewrite SC,SCNUM,<-SEED.
  all: rewrite (N.mod_small _ _ WB).
  all: rewrite fill_tail_address by (clear - LONG;lia).
  - split;[repeat split;first [reflexivity|assumption]|].
    split;[reflexivity|]. split;[exact LONG|]. exists 0. split;[reflexivity|].
    split;[unfold cdecl_arg;rewrite N.add_0_r,N.mod_small by apply getmem_bound;reflexivity|].
    split;[rewrite N.sub_0_r;reflexivity|exact STEP].
  - split;[repeat split;first [reflexivity|assumption]|].
    split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[exact LONG|exact STEP].
Qed.

Lemma memset_align_segment:forall s0 s (PRE0:memset_pre s0) t1,
  memset_align s0 s ->
  nextinv memset_i386 (memset_invs s0) memset_exit false ((Addr 0x75eaf,s)::t1).
Proof.
  intros s0 s PRE0 t1 PRE. unfold memset_align,memset_frame in PRE.
  destruct PRE as ((SP & BX & SI & BP & RD & WR & DF) & AX & LONG & d & D & DI & CX & FILLED).
  repeat x86_step.
  unfold memset_repeat,memset_frame;psimpl.
  split;[repeat split;first [reflexivity|assumption]|].
  split;[exact AX|]. split;[exact LONG|]. exists d,0.
  split;[exact D|]. split;[apply N.le_0_l|].
  split;[rewrite N.mul_0_r,N.add_0_r;exact DI|].
  split;[rewrite N.sub_0_r,N.shiftr_div_pow2;reflexivity|].
  rewrite N.mul_0_r,N.add_0_r. exact FILLED.
Qed.

Lemma memset_repeat_segment:forall s0 s (PRE0:memset_pre s0) t1,
  memset_repeat s0 s ->
  nextinv memset_i386 (memset_invs s0) memset_exit false ((Addr 0x75eb2,s)::t1).
Proof.
  intros s0 s PRE0 t1 PRE. unfold memset_repeat,memset_frame in PRE.
  destruct PRE as ((SP & BX & SI & BP & RD & WR & DF) & AX & LONG & d & k & D & K & DI & CX & FILLED).
  assert (DLE:d<=memset_count s0) by
    (set (n:=memset_count s0) in *;clearbody n;clear - D LONG;lia).
  assert (NB:memset_count s0<=2^32) by (apply N.lt_le_incl,memset_count_bound).
  pose proof (fill_repeat_count_bound (memset_count s0) d (memset_count_bound s0)) as QB.
  repeat x86_step.
  destruct ((memset_count s0-d)/4-k =? 0) eqn:BC in XS;
    ISA_step_and_simplify XS.
  all: destruct XS as [STORE JUMP];rewrite STORE,JUMP,exitof_some;clear STORE JUMP.
  all: repeat x86_step.
  all: unfold memset_repeat,memset_restore,memset_frame;psimpl;elimstore;psimpl.
  all: repeat rewrite setmem_mod_l;csimpl.
  - split;[repeat split;first [reflexivity|assumption]|]. split;[exact LONG|].
    assert (EQ:k=(memset_count s0-d)/4) by
      (set (n:=memset_count s0) in *;clearbody n;clear - K BC;lia).
    rewrite EQ in FILLED. unfold memset_result.
    exact (byte_fill_finish (memset_seed s0) (s V_MEM32) (cdecl_arg s0) (memset_char s0)
      (memset_count s0) (d+4*((memset_count s0-d)/4)) 4
      (fill_repeat_complete _ _ DLE) FILLED).
  - assert (LT:k<(memset_count s0-d)/4) by
      (set (n:=memset_count s0) in *;clearbody n;clear - K BC;lia).
    pose proof (byte_fill_head (memset_seed s0) (s V_MEM32) (cdecl_arg s0) (memset_char s0)
      (memset_count s0) (d+4*k) 4 4 (memset_char s0*16843009) NB
      (fill_repeat_next_bound _ _ _ DLE LT) (memset_repeat32_lanes _ (memset_byte_bound s0)) FILLED) as STEP.
    replace (d+4*k+4) with (d+4*(k+1)) in STEP by (clear - d k;lia).
    replace (cdecl_arg s0+(d+4*k)) with (cdecl_arg s0+d+4*k) in STEP by
      (set (p:=cdecl_arg s0);clearbody p;clear - p d k;lia).
    split;[repeat split;first [reflexivity|assumption]|].
    split;[reflexivity|]. split;[exact LONG|]. exists d,(k+1).
    split;[exact D|]. split.
    + set (n:=memset_count s0) in *;clearbody n;clear - LT;lia.
    + split.
      * f_equal. set (p:=cdecl_arg s0);clearbody p;clear - p d k;lia.
      * split;[apply remaining_decrement;[exact QB|exact LT]|exact STEP].
Qed.

Lemma memset_restore_segment:forall s0 s (PRE0:memset_pre s0) t1,
  memset_restore s0 s ->
  nextinv memset_i386 (memset_invs s0) memset_exit false ((Addr 0x75eb4,s)::t1).
Proof.
  intros s0 s PRE0 t1 PRE. unfold memset_restore,memset_frame in PRE.
  destruct PRE as ((SP & BX & SI & BP & RD & WR & DF) & LONG & RESULT).
  pose proof (memset_stack_word_frame s0 (s V_MEM32) 4 PRE0 ltac:(apply N.leb_le;reflexivity) (proj2 RESULT)) as READ4.
  rewrite (memset_seed_stack_word s0 4 ltac:(apply N.leb_le;reflexivity)) in READ4.
  change (getmem 32 LittleE 4 (s V_MEM32) (4+s0 R_ESP)=cdecl_arg s0) in READ4.
  pose proof (memset_stack_word_frame s0 (s V_MEM32) 12 PRE0 (N.le_refl _) (proj2 RESULT)) as READ12.
  rewrite (memset_seed_saved_edi s0 PRE0 LONG) in READ12.
  repeat x86_step.
  unfold memset_post,cdecl_leaf_post,cdecl_leaf_frame;psimpl.
  split;[repeat split;first [reflexivity|assumption]|exact RESULT].
Qed.

Lemma memset_unaligned_segment:forall s0 s (PRE0:memset_pre s0) t1,
  memset_long_start s0 s ->
  nextinv memset_i386 (memset_invs s0) memset_exit false ((Addr 0x75ebd,s)::t1).
Proof.
  intros s0 s PRE0 t1 PRE. unfold memset_long_start,memset_frame in PRE.
  destruct PRE as ((SP & BX & SI & BP & RD & WR & DF) & CX & DI & AX & LONG & FILLED).
  pose proof (memset_byte_bound s0) as C.
  assert (NB:memset_count s0<=2^32) by (apply N.lt_le_incl,memset_count_bound).
  assert (WB:memset_char s0*16843009<2^32).
  { set (c:=memset_char s0) in *;clearbody c;clear - C;nia. }
  assert (HEAD:byte_fill_state (memset_seed s0)
    (fill_block4 (s V_MEM32) (cdecl_arg s0) (memset_char s0*16843009))
    (cdecl_arg s0) (memset_char s0) (memset_count s0) 16 4).
  { rewrite fill_block4_merge by exact WB.
    pose proof (byte_fill_head (memset_seed s0) (s V_MEM32) (cdecl_arg s0) (memset_char s0)
      (memset_count s0) 0 4 16 (fill_word4 (memset_char s0*16843009)) NB
      ltac:(set (n:=memset_count s0) in *;clearbody n;clear - LONG;lia)
      (fill_word4_lanes _ _ WB (memset_repeat32_lanes _ C)) FILLED) as H.
    rewrite N.add_0_r in H. exact H. }
  unfold fill_block4,fill_block2 in HEAD.
  replace (cdecl_arg s0+8+4) with (12+cdecl_arg s0) in HEAD by (set (p:=cdecl_arg s0);clearbody p;clear - p;lia).
  rewrite (N.add_comm (cdecl_arg s0) 4),(N.add_comm (cdecl_arg s0) 8) in HEAD.
  pose proof (msub_lt 4 0 (cdecl_arg s0)) as D.
  repeat x86_step.
  unfold memset_align,memset_frame;psimpl;elimstore;psimpl.
  repeat rewrite setmem_mod_l.
  split;[repeat split;first [reflexivity|assumption]|].
  split;[reflexivity|]. split;[exact LONG|]. exists (msub 4 0 (cdecl_arg s0)).
  split;[exact D|]. split;[reflexivity|]. split.
  - apply fill_msub_small;[apply memset_count_bound|].
    set (d:=msub 4 0 (cdecl_arg s0)) in *;set (n:=memset_count s0) in *;clearbody d n;clear - D LONG;lia.
  - exact (byte_fill_weaken _ _ _ _ _ 16 4 _ 4 (N.lt_le_incl _ _ D) (N.le_refl _) HEAD).
Qed.

