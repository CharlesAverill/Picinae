(* All eight strncmp path segments, including full-word bounds and stack restoration. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import
  i386_common i386_bits i386_strings i386_compare i386_stringcmp
  i386_memory i386_deep_stack i386_stack4 i386_call_pair i386_byte_fill.
From Stdlib Require Import NArith ZArith Lia.
Import X86Notations.
Open Scope N.
From Picinae.coqettu.codex.x86 Require Import i386_bounded_stringcmp strncmp_i386 strncmp_support.

Lemma strncmp_entry_segment:forall s0 (PRE0:strncmp_pre s0) t1,
  nextinv strncmp_i386 (strncmp_invs s0) strncmp_exit false ((Addr 0x76285,s0)::t1).
Proof.
  intros s0 PRE0 t1. repeat x86_step.
  unfold strncmp_frame,strncmp_memory,save4_memory,save4_registers,strncmp_window;psimpl.
  repeat split;reflexivity.
Qed.

Lemma strncmp_setup_segment:forall s0 s (PRE0:strncmp_pre s0) t1,
  strncmp_frame s0 None s /\s R_EAX=0 ->
  nextinv strncmp_i386 (strncmp_invs s0) strncmp_exit false ((Addr 0x7628e,s)::t1).
Proof.
  intros s0 s PRE0 t1 PRE. unfold strncmp_frame in PRE.
  destruct PRE as [(MEM & SP & RD & WR) AX].
  pose proof (strncmp_outer_word s0 None 4 ltac:(apply N.leb_le;reflexivity) ltac:(left;apply N.leb_le;reflexivity)) as ARG.
  change (getmem 32 LittleE 4 (strncmp_memory s0 None) (4+s0 R_ESP)=cdecl_arg s0) in ARG.
  pose proof (strncmp_outer_word s0 None 12 (N.le_refl _) ltac:(right;apply N.le_refl)) as COUNT.
  change (getmem 32 LittleE 4 (strncmp_memory s0 None) (12+s0 R_ESP)=strncmp_count s0) in COUNT.
  unfold strncmp_window in *.
  repeat x86_step.
  all: unfold strncmp_cursor,strncmp_at,strncmp_restore,strncmp_frame,strncmp_window;psimpl.
  all: rewrite ?ARG,?COUNT in *;csimpl.
  - exists None. split;[repeat split;first [reflexivity|assumption]|].
    change (strncmp_count s0=0 /\s R_EAX=0). split;[exact BC|exact AX].
  - assert (POS:0<strncmp_count s0) by (set (n:=strncmp_count s0) in *;clearbody n;clear - BC;lia).
    exists 0. split.
    + split;[apply strncmp_initial_memory|]. repeat split;first [reflexivity|assumption].
    + split;[unfold strncmp_end;apply strncmp_endpoint;exact POS|].
      split;[exact POS|]. unfold strncmp_prefix,string_equal_prefix.
      split;intros i I;exfalso;exact (N.nlt_0_r i I).
Qed.

Lemma strncmp_advance_segment:forall s0 s (PRE0:strncmp_pre s0) t1,
  strncmp_advance s0 s ->
  nextinv strncmp_i386 (strncmp_invs s0) strncmp_exit false ((Addr 0x762a3,s)::t1).
Proof.
  intros s0 s PRE0 t1 PRE. unfold strncmp_advance,strncmp_frame in PRE.
  destruct PRE as (k & (MEM & SP & RD & WR) & BP & K & PREFIX).
  pose proof (strncmp_local_load s0 k) as LOCAL.
  pose proof (strncmp_arg2_load s0 k) as QARG.
  assert (QSTABLE:forall value,getmem 32 LittleE 4
    (setmem 32 LittleE 4 (strncmp_memory s0 (Some k)) (strncmp_window s0) value) (8+s0 R_ESP)=
    (strncmp_arg2 s0+k) mod 2^32).
  { intro value. rewrite strncmp_local_store_arg2. exact QARG. }
  unfold strncmp_window in *.
  repeat x86_step.
  unfold strncmp_cursor,strncmp_at,strncmp_frame,strncmp_window;psimpl.
  rewrite LOCAL,QARG.
  exists (k+1). split.
  - split;[apply strncmp_advance_memory|]. repeat split;first [reflexivity|assumption].
  - split;[exact BP|]. split;[exact K|exact PREFIX].
Qed.

Lemma strncmp_load_segment:forall s0 s (PRE0:strncmp_pre s0) t1,
  strncmp_cursor s0 s ->
  nextinv strncmp_i386 (strncmp_invs s0) strncmp_exit false ((Addr 0x762ac,s)::t1).
Proof.
  intros s0 s PRE0 t1 PRE. unfold strncmp_cursor,strncmp_at,strncmp_frame in PRE.
  destruct PRE as (k & (MEM & SP & RD & WR) & BP & K & PREFIX).
  destruct PRE0 as (MDL & AVOIDP & AVOIDQ).
  pose proof (strncmp_local_load s0 k) as LOCAL.
  pose proof (strncmp_arg2_load s0 k) as QARG.
  pose proof (strncmp_original_byte s0 (Some k) (cdecl_arg s0) k AVOIDP K (proj2 PREFIX)) as READA.
  change (getmem 32 LittleE 1 (strncmp_memory s0 (Some k)) (cdecl_arg s0+k)=strncmp_a s0 k) in READA.
  pose proof (strncmp_original_byte s0 (Some k) (strncmp_arg2 s0) k AVOIDQ K
    (string_equal_prefix_right _ _ _ _ PREFIX)) as READB.
  change (getmem 32 LittleE 1 (strncmp_memory s0 (Some k)) (strncmp_arg2 s0+k)=strncmp_b s0 k) in READB.
  unfold strncmp_window in *.
  repeat x86_step.
  unfold strncmp_loaded,strncmp_at,strncmp_frame,strncmp_window;psimpl.
  rewrite LOCAL,QARG,!getmem_mod_l,READA,READB.
  exists k. split.
  - split;[repeat split;first [reflexivity|assumption]|]. split;[exact BP|]. split;[exact K|exact PREFIX].
  - split;reflexivity.
Qed.

Lemma strncmp_branch_segment:forall s0 s (PRE0:strncmp_pre s0) t1,
  strncmp_loaded s0 s ->
  nextinv strncmp_i386 (strncmp_invs s0) strncmp_exit false ((Addr 0x762b9,s)::t1).
Proof.
  intros s0 s PRE0 t1 PRE. unfold strncmp_loaded,strncmp_at,strncmp_frame in PRE.
  destruct PRE as (k & ((MEM & SP & RD & WR) & BP & K & PREFIX) & AX & CX).
  pose proof (strncmp_a_bound s0 k) as A. pose proof (strncmp_b_bound s0 k) as B.
  unfold strncmp_window in *. repeat x86_step.
  all: unfold strncmp_last,strncmp_join,strncmp_at,strncmp_frame,strncmp_window;psimpl;csimpl.
  all: exists k;split;
    [split;[repeat split;first [reflexivity|assumption]|];
      split;[exact BP|];split;[exact K|exact PREFIX]|].
  - split;[unfold strncmp_stop;right;left;exact BC|]. split;[symmetry;exact BC|exact CX].
  - split;[unfold strncmp_stop;right;right|split;reflexivity].
    intro EQ. assert (NZ:(strncmp_b s0 k =? 0)=false).
    { apply N.eqb_neq. intro ZERO. apply BC. rewrite EQ;exact ZERO. }
    rewrite EQ,N.eqb_refl,NZ in BC0. discriminate.
  - split;[reflexivity|]. split;[reflexivity|]. split;[|exact BC].
    destruct (strncmp_a s0 k =? strncmp_b s0 k) eqn:EQ in BC0;
      [apply N.eqb_eq;exact EQ|contradiction].
Qed.

Lemma strncmp_last_segment:forall s0 s (PRE0:strncmp_pre s0) t1,
  strncmp_last s0 s ->
  nextinv strncmp_i386 (strncmp_invs s0) strncmp_exit false ((Addr 0x762d1,s)::t1).
Proof.
  intros s0 s PRE0 t1 PRE. unfold strncmp_last,strncmp_at,strncmp_frame in PRE.
  destruct PRE as (k & ((MEM & SP & RD & WR) & BP & K & PREFIX) & AX & CX & SAME & NONZERO).
  pose proof (strncmp_local_load s0 k) as LOCAL.
  pose proof (strncmp_count_bound s0) as NB.
  assert (KB:k<2^32) by (set (n:=strncmp_count s0) in *;clearbody n;clear - K NB;lia).
  assert (LB:strncmp_count s0-1<2^32) by (set (n:=strncmp_count s0) in *;clearbody n;clear - NB;lia).
  unfold strncmp_window,strncmp_end in *. repeat x86_step.
  all: unfold strncmp_advance,strncmp_join,strncmp_at,strncmp_frame,strncmp_window;psimpl.
  all: rewrite LOCAL in *;csimpl.
  all: rewrite !msub_mod_l,!add_msub_l in BC by reflexivity.
  all: try rewrite (N.mod_small k (2^32) KB) in BC.
  all: try rewrite (N.mod_small (strncmp_count s0-1) (2^32) LB) in BC.
  - exists k. split.
    + split;[repeat split;first [reflexivity|assumption]|]. split;[reflexivity|]. split;[exact K|exact PREFIX].
    + split;[unfold strncmp_stop;left;set (n:=strncmp_count s0) in *;clearbody n;clear - K BC;lia|].
      split;[exact AX|exact CX].
  - exists k. split;[repeat split;first [reflexivity|assumption]|]. split;[reflexivity|]. split.
    + set (n:=strncmp_count s0) in *;clearbody n;clear - K BC;lia.
    + apply string_equal_prefix_advance;[exact PREFIX|exact SAME|exact NONZERO].
Qed.

Lemma strncmp_join_segment:forall s0 s (PRE0:strncmp_pre s0) t1,
  strncmp_join s0 s ->
  nextinv strncmp_i386 (strncmp_invs s0) strncmp_exit false ((Addr 0x762d6,s)::t1).
Proof.
  intros s0 s PRE0 t1 PRE. unfold strncmp_join,strncmp_at,strncmp_frame in PRE.
  destruct PRE as (k & ((MEM & SP & RD & WR) & BP & K & PREFIX) & STOP & AX & CX).
  unfold strncmp_window in *. repeat x86_step.
  unfold strncmp_restore,strncmp_frame,strncmp_window;psimpl.
  exists (Some k). split;[repeat split;first [reflexivity|assumption]|].
  change (k<strncmp_count s0 /\strncmp_prefix s0 k /\strncmp_stop s0 k /\
    msub 32 (strncmp_a s0 k) (strncmp_b s0 k)=msub 32 (strncmp_a s0 k) (strncmp_b s0 k)).
  split;[exact K|]. split;[exact PREFIX|]. split;[exact STOP|reflexivity].
Qed.

Lemma strncmp_restore_segment:forall s0 s (PRE0:strncmp_pre s0) t1,
  strncmp_restore s0 s ->
  nextinv strncmp_i386 (strncmp_invs s0) strncmp_exit false ((Addr 0x762d8,s)::t1).
Proof.
  intros s0 s PRE0 t1 PRE. unfold strncmp_restore,strncmp_frame in PRE.
  destruct PRE as (stop & (MEM & SP & RD & WR) & OUT).
  pose proof (proj1 PRE0) as MDL.
  assert (READBX:getmem 32 LittleE 4 (strncmp_memory s0 stop) (msub 32 (s0 R_ESP) 16)=s0 R_EBX).
  { rewrite strncmp_saved_word by (apply N.leb_le;reflexivity). apply save4_load_bx;exact (MDL R_EBX 32 eq_refl). }
  assert (READSI:getmem 32 LittleE 4 (strncmp_memory s0 stop) (msub 32 (s0 R_ESP) 12)=s0 R_ESI).
  { rewrite strncmp_saved_word by (apply N.leb_le;reflexivity). apply save4_load_si;exact (MDL R_ESI 32 eq_refl). }
  assert (READDI:getmem 32 LittleE 4 (strncmp_memory s0 stop) (msub 32 (s0 R_ESP) 8)=s0 R_EDI).
  { rewrite strncmp_saved_word by (apply N.leb_le;reflexivity). apply save4_load_di;exact (MDL R_EDI 32 eq_refl). }
  assert (READBP:getmem 32 LittleE 4 (strncmp_memory s0 stop) (msub 32 (s0 R_ESP) 4)=s0 R_EBP).
  { rewrite strncmp_saved_word by (apply N.leb_le;reflexivity). apply save4_load_bp;exact (MDL R_EBP 32 eq_refl). }
  unfold strncmp_window in *.
  repeat x86_step.
  unfold strncmp_post,cdecl_leaf_frame;psimpl.
  exists stop. psimpl. split;[|exact OUT].
  rewrite READBX,READSI,READDI,READBP. repeat split;first [reflexivity|assumption].
Qed.

