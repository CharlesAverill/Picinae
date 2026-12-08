(* Exact short-buffer path segments, covering every count from zero through62. *)
Require Import Picinae_i386.
From Stdlib Require Import NArith Lia.
From Picinae.coqettu.codex.x86 Require Import
  i386_common i386_bits i386_memory i386_byte_search i386_strings.
Import X86Notations.
Open Scope N.
From Picinae.coqettu.codex.x86 Require Import i386_byte_fill memset_i386 memset_support.

Lemma memset_dispatch_segment:forall s0 (PRE0:memset_pre s0) t1,
  nextinv memset_i386 (memset_invs s0) memset_exit false ((Addr 0x75e19,s0)::t1).
Proof.
  intros s0 PRE0 t1.
  repeat x86_step.
      all: unfold memset_dispatch,memset_frame;psimpl.
      all: rewrite lt_eq_word in BC;csimpl.
      all: fold (memset_count s0) in *.
      all: repeat split;try reflexivity;try exact (proj1 (proj2 PRE0)).
      all: clear - BC;destruct (memset_count s0<=?62) eqn:SIZE;cbn in BC;csimpl;try discriminate;lia.
Qed.
Lemma memset_short_load_segment:forall s0 s (PRE0:memset_pre s0) t1,
  memset_dispatch s0 s /\memset_count s0<=62 ->
  nextinv memset_i386 (memset_invs s0) memset_exit false ((Addr 0x75e22,s)::t1).
Proof.
  intros s0 s PRE0 t1 PRE.
  unfold memset_dispatch,memset_frame in PRE.
      destruct PRE as [((SP & BX & SI & BP & RD & WR & DF) & DI & MEM & CX) SHORT].
      repeat x86_step.
      all: unfold memset_short,memset_post,memset_frame,cdecl_leaf_post,cdecl_leaf_frame;psimpl.
      * split.
        -- repeat split;first [reflexivity|assumption].
        -- assert (ZERO:memset_count s0=0) by (clear - BC;csimpl;assumption).
           unfold memset_result,memset_seed. rewrite ZERO. cbn.
           split;[intros i I;lia|intros a len NO;reflexivity].
      * split;[repeat split;first [reflexivity|assumption]|].
        split;[exact DI|]. split;[reflexivity|]. split;[reflexivity|].
        split;[split;[clear - BC;csimpl;lia|exact SHORT]|]. split.
        -- fold (memset_char s0). change (cbits (memset_char s0) 8 (memset_char s0)=memset_char s0*257).
           rewrite cbits_add by apply memset_byte_bound.
           set (c:=memset_char s0). clearbody c. nia.
        -- apply byte_fill_initial.
Qed.

Lemma memset_short0_segment:forall s0 s (PRE0:memset_pre s0) t1,
  memset_short s0 s 0 0 false ->
  nextinv memset_i386 (memset_invs s0) memset_exit false ((Addr 0x75e30,s)::t1).
Proof.
  intros s0 s PRE0 t1 PRE.
  unfold memset_short,memset_frame in PRE.
      destruct PRE as ((SP & BX & SI & BP & RD & WR & DF) & DI & AX & CX & RANGE & DX & FILLED).
      cbn in DX.
      assert (BYTE:s R_EDX mod 256=memset_char s0) by (apply fill_low16_byte;[apply memset_byte_bound|exact DX]).
      assert (NB:memset_count s0<=2^32) by (apply N.lt_le_incl,memset_count_bound).
      pose proof (byte_fill_pair (s0 V_MEM32) (s V_MEM32) (cdecl_arg s0) (memset_char s0)
        (memset_count s0) 0 1 (s R_EDX) NB ltac:(clear - RANGE;lia) (fill_single_lane _ _ BYTE) FILLED) as STEP.
      rewrite N.add_0_r,N.sub_0_r in STEP.
      repeat x86_step.
      all: unfold memset_short,memset_post,memset_frame,cdecl_leaf_post,cdecl_leaf_frame;psimpl.
      all: repeat rewrite setmem_mod_l;csimpl.
      all: rewrite (N.mod_small (memset_count s0) (2^32) (memset_count_bound s0)) in BC.
      all: rewrite lt_eq_word in BC;csimpl.
      all: destruct (memset_count s0<=?2) eqn:SIZE;cbn in BC;try contradiction;try discriminate;clear BC;rename SIZE into BC;csimpl.
      all: rewrite fill_tail_address by (clear - RANGE;lia).
      * split;[repeat split;first [reflexivity|assumption]|].
        split;[exact DI|]. split;[reflexivity|]. split;[reflexivity|].
        split;[clear - RANGE BC;lia|]. split;[exact DX|exact STEP].
      * split;[repeat split;first [reflexivity|assumption]|].
        apply (memset_short_result s0 _ 1 1);[exact (proj2 RANGE)|clear - BC;lia|exact STEP].
Qed.

Lemma memset_short1_segment:forall s0 s (PRE0:memset_pre s0) t1,
  memset_short s0 s 1 2 false ->
  nextinv memset_i386 (memset_invs s0) memset_exit false ((Addr 0x75e3b,s)::t1).
Proof.
  intros s0 s PRE0 t1 PRE.
  unfold memset_short,memset_frame in PRE.
      destruct PRE as ((SP & BX & SI & BP & RD & WR & DF) & DI & AX & CX & RANGE & DX & FILLED).
      cbn in DX.
      assert (LANES:word_byte_lanes (s R_EDX) (memset_char s0) 2).
      { apply (fill_mod_lanes _ (memset_char s0*257));[exact DX|]. apply memset_repeat16_lanes,memset_byte_bound. }
      assert (NB:memset_count s0<=2^32) by (apply N.lt_le_incl,memset_count_bound).
      pose proof (byte_fill_pair (s0 V_MEM32) (s V_MEM32) (cdecl_arg s0) (memset_char s0)
        (memset_count s0) 1 2 (s R_EDX) NB ltac:(clear - RANGE;lia) LANES FILLED) as STEP.
      replace (memset_count s0-1-2) with (memset_count s0-3) in STEP by (set (n:=memset_count s0);clearbody n;clear - n;lia).
      rewrite (N.add_comm (cdecl_arg s0) 1) in STEP.
      repeat x86_step.
      all: unfold memset_short,memset_post,memset_frame,cdecl_leaf_post,cdecl_leaf_frame;psimpl.
      all: repeat rewrite setmem_mod_l;csimpl.
      all: rewrite (N.mod_small (memset_count s0) (2^32) (memset_count_bound s0)) in BC.
      all: rewrite lt_eq_word in BC;csimpl.
      all: destruct (memset_count s0<=?6) eqn:SIZE;cbn in BC;try contradiction;try discriminate;clear BC;rename SIZE into BC;csimpl.
      all: rewrite fill_tail_address by (clear - RANGE;lia).
      * split;[repeat split;first [reflexivity|assumption]|].
        split;[exact DI|]. split;[reflexivity|]. split;[reflexivity|].
        split;[clear - RANGE BC;lia|]. split;[exact DX|exact STEP].
      * split;[repeat split;first [reflexivity|assumption]|].
        apply (memset_short_result s0 _ 3 3);[exact (proj2 RANGE)|clear - BC;lia|exact STEP].
Qed.

Lemma memset_builder_segment:forall s0 s (PRE0:memset_pre s0) t1,
  memset_short s0 s 3 6 false ->
  nextinv memset_i386 (memset_invs s0) memset_exit false ((Addr 0x75e49,s)::t1).
Proof.
  intros s0 s PRE0 t1 PRE. unfold memset_short,memset_frame in PRE.
  destruct PRE as ((SP & BX & SI & BP & RD & WR & DF) & DI & AX & CX & RANGE & DX & FILLED).
  cbn in DX.
  pose proof (memset_short_char s0 (s V_MEM32) 3 3 PRE0 FILLED) as CHAR.
  repeat x86_step.
  unfold memset_short,memset_frame;psimpl.
  split;[repeat split;first [reflexivity|assumption]|].
  split;[exact DI|]. split;[exact AX|]. split;[exact CX|].
  split;[exact RANGE|]. split.
  - rewrite CHAR.
    pose proof (fill_expand_word (s R_EDX) (memset_char s0) (memset_byte_bound s0) DX) as EXP.
    unfold fill_move_dh,fill_move_dl in EXP.
    rewrite N_land_mod_pow2_move in EXP.
    change (4294967040 mod 2^32) with 4294967040 in EXP.
    exact EXP.
  - exact FILLED.
Qed.

Lemma memset_short3_segment:forall s0 s (PRE0:memset_pre s0) t1,
  memset_short s0 s 3 6 true ->
  nextinv memset_i386 (memset_invs s0) memset_exit false ((Addr 0x75e54,s)::t1).
Proof.
  intros s0 s PRE0 t1 PRE.
  unfold memset_short,memset_frame in PRE.
      destruct PRE as ((SP & BX & SI & BP & RD & WR & DF) & DI & AX & CX & RANGE & DX & FILLED).
      cbn in DX.
      assert (LANES:word_byte_lanes (s R_EDX) (memset_char s0) 4).
      { rewrite DX. apply memset_repeat32_lanes,memset_byte_bound. }
      assert (NB:memset_count s0<=2^32) by (apply N.lt_le_incl,memset_count_bound).
      pose proof (byte_fill_pair (s0 V_MEM32) (s V_MEM32) (cdecl_arg s0) (memset_char s0)
        (memset_count s0) 3 4 (s R_EDX) NB ltac:(clear - RANGE;lia) LANES FILLED) as STEP.
      replace (memset_count s0-3-4) with (memset_count s0-7) in STEP by (set (n:=memset_count s0);clearbody n;clear - n;lia).
      rewrite DX in STEP.
      rewrite (N.add_comm (cdecl_arg s0) 3) in STEP.
      repeat x86_step.
      all: unfold memset_short,memset_post,memset_frame,cdecl_leaf_post,cdecl_leaf_frame;psimpl.
      all: repeat rewrite setmem_mod_l;csimpl.
      all: rewrite (N.mod_small (memset_count s0) (2^32) (memset_count_bound s0)) in BC.
      all: rewrite lt_eq_word in BC;csimpl.
      all: destruct (memset_count s0<=?14) eqn:SIZE;cbn in BC;try contradiction;try discriminate;clear BC;rename SIZE into BC;csimpl.
      all: rewrite fill_tail_address by (clear - RANGE;lia).
      * split;[repeat split;first [reflexivity|assumption]|].
        split;[exact DI|]. split;[reflexivity|]. split;[reflexivity|].
        split;[clear - RANGE BC;lia|]. split;[first [reflexivity|exact DX]|exact STEP].
      * split;[repeat split;first [reflexivity|assumption]|].
        apply (memset_short_result s0 _ 7 7);[exact (proj2 RANGE)|clear - BC;lia|exact STEP].
Qed.

Lemma memset_short7_segment:forall s0 s (PRE0:memset_pre s0) t1,
  memset_short s0 s 7 14 true ->
  nextinv memset_i386 (memset_invs s0) memset_exit false ((Addr 0x75e60,s)::t1).
Proof.
  intros s0 s PRE0 t1 PRE.
  unfold memset_short,memset_frame in PRE.
      destruct PRE as ((SP & BX & SI & BP & RD & WR & DF) & DI & AX & CX & RANGE & DX & FILLED).
      cbn in DX.
      assert (LANES:word_byte_lanes (s R_EDX) (memset_char s0) 4).
      { rewrite DX. apply memset_repeat32_lanes,memset_byte_bound. }
      assert (NB:memset_count s0<=2^32) by (apply N.lt_le_incl,memset_count_bound).
      assert (WB:s R_EDX<2^32).
      { rewrite DX. pose proof (memset_byte_bound s0) as C.
        set (c:=memset_char s0) in *;clearbody c;clear - C;nia. }
      pose proof (fill_block2_pair (s0 V_MEM32) (s V_MEM32) (cdecl_arg s0) (memset_char s0)
        (memset_count s0) 7 (s R_EDX) NB ltac:(clear - RANGE;lia) WB LANES FILLED) as STEP.
      unfold fill_block2 in STEP.
      replace (memset_count s0-7-8) with (memset_count s0-15) in STEP by (set (n:=memset_count s0);clearbody n;clear - n;lia).
      replace (cdecl_arg s0+7+4) with (11+cdecl_arg s0) in STEP by (set (p:=cdecl_arg s0);clearbody p;clear - p;lia).
      replace (cdecl_arg s0+(memset_count s0-15)+4) with (cdecl_arg s0+(memset_count s0-11)) in STEP by
        (set (p:=cdecl_arg s0) in *;set (n:=memset_count s0) in *;clearbody p n;clear - RANGE;lia).
      rewrite DX,(N.add_comm (cdecl_arg s0) 7) in STEP.
      repeat x86_step.
      all: unfold memset_short,memset_post,memset_frame,cdecl_leaf_post,cdecl_leaf_frame;psimpl.
      all: repeat rewrite setmem_mod_l;csimpl.
      all: rewrite (N.mod_small (memset_count s0) (2^32) (memset_count_bound s0)) in BC.
      all: rewrite lt_eq_word in BC;csimpl.
      all: destruct (memset_count s0<=?30) eqn:SIZE;cbn in BC;try contradiction;try discriminate;clear BC;rename SIZE into BC;csimpl.
      all: repeat rewrite fill_tail_address by (clear - RANGE;lia).
      * split;[repeat split;first [reflexivity|assumption]|].
        split;[exact DI|]. split;[reflexivity|]. split;[reflexivity|].
        split;[clear - RANGE BC;lia|]. split;[first [reflexivity|exact DX]|exact STEP].
      * split;[repeat split;first [reflexivity|assumption]|].
        apply (memset_short_result s0 _ 15 15);[exact (proj2 RANGE)|clear - BC;lia|exact STEP].
Qed.

Lemma memset_short15_segment:forall s0 s (PRE0:memset_pre s0) t1,
  memset_short s0 s 15 30 true ->
  nextinv memset_i386 (memset_invs s0) memset_exit false ((Addr 0x75e73,s)::t1).
Proof.
  intros s0 s PRE0 t1 PRE.
  unfold memset_short,memset_frame in PRE.
      destruct PRE as ((SP & BX & SI & BP & RD & WR & DF) & DI & AX & CX & RANGE & DX & FILLED).
      cbn in DX.
      assert (LANES:word_byte_lanes (s R_EDX) (memset_char s0) 4).
      { rewrite DX. apply memset_repeat32_lanes,memset_byte_bound. }
      assert (NB:memset_count s0<=2^32) by (apply N.lt_le_incl,memset_count_bound).
      assert (WB:s R_EDX<2^32).
      { rewrite DX. pose proof (memset_byte_bound s0) as C.
        set (c:=memset_char s0) in *;clearbody c;clear - C;nia. }
      pose proof (fill_block4_pair (s0 V_MEM32) (s V_MEM32) (cdecl_arg s0) (memset_char s0)
        (memset_count s0) 15 (s R_EDX) NB ltac:(clear - RANGE;lia) WB LANES FILLED) as STEP.
      unfold fill_block4,fill_block2 in STEP.
      replace (memset_count s0-15-16) with (memset_count s0-31) in STEP by (set (n:=memset_count s0);clearbody n;clear - n;lia).
      replace (cdecl_arg s0+15+8+4) with (27+cdecl_arg s0) in STEP by (set (p:=cdecl_arg s0);clearbody p;clear - p;lia).
      replace (cdecl_arg s0+15+8) with (23+cdecl_arg s0) in STEP by (set (p:=cdecl_arg s0);clearbody p;clear - p;lia).
      replace (cdecl_arg s0+15+4) with (19+cdecl_arg s0) in STEP by (set (p:=cdecl_arg s0);clearbody p;clear - p;lia).
      replace (cdecl_arg s0+(memset_count s0-31)+8+4) with (cdecl_arg s0+(memset_count s0-19)) in STEP by
        (set (p:=cdecl_arg s0) in *;set (n:=memset_count s0) in *;clearbody p n;clear - RANGE;lia).
      replace (cdecl_arg s0+(memset_count s0-31)+8) with (cdecl_arg s0+(memset_count s0-23)) in STEP by
        (set (p:=cdecl_arg s0) in *;set (n:=memset_count s0) in *;clearbody p n;clear - RANGE;lia).
      replace (cdecl_arg s0+(memset_count s0-31)+4) with (cdecl_arg s0+(memset_count s0-27)) in STEP by
        (set (p:=cdecl_arg s0) in *;set (n:=memset_count s0) in *;clearbody p n;clear - RANGE;lia).
      rewrite DX,(N.add_comm (cdecl_arg s0) 15) in STEP.
      repeat x86_step.
      all: unfold memset_short,memset_post,memset_frame,cdecl_leaf_post,cdecl_leaf_frame;psimpl.
      all: repeat rewrite setmem_mod_l;csimpl.
      repeat rewrite fill_tail_address by (clear - RANGE;lia).
      split;[repeat split;first [reflexivity|assumption]|].
      apply (memset_short_result s0 _ 31 31);[exact (proj2 RANGE)|exact (proj2 RANGE)|exact STEP].
Qed.

