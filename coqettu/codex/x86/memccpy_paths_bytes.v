Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_strings i386_binary_call i386_byte_search.
From Picinae.coqettu.codex.x86 Require Import i386_conditional_copy memccpy_i386 memccpy_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma memccpy_tail_segment:forall s0 s (PRE0:conditional_copy_pre s0) t1,memccpy_tail s0 s ->
 nextinv memccpy_i386 (memccpy_invs s0) memccpy_exit false ((Addr 0x30ec9,s)::t1).
Proof.
 intros s0 s PRE0 t1 (h & k & H & K & (MEM & SP & RD & WR & DF) & (AX & DX & BX) & SI & PREFIX).
 pose proof (conditional_copy_count_bound s0) as NB.
 pose proof (conditional_copy_char_bound s0) as CB.
 repeat x86_step.
 all: psimpl;csimpl.
 - assert (END:k=conditional_copy_count s0) by (generalize dependent (conditional_copy_count s0);clear;intros;lia).
   unfold memccpy_absent,conditional_copy_frame;exists h;rewrite <-END;split;[exact H|]. split;[repeat split;first[assumption|reflexivity]|exact PREFIX].
 - assert (LT:k<conditional_copy_count s0) by (set (n:=conditional_copy_count s0) in *;clearbody n;clear - K BC;lia).
   pose proof (conditional_copy_source_read s0 h k 1 PRE0 ltac:(clear - LT;lia)) as READ.
   rewrite READ in BC0 |- *;rewrite conditional_copy_step1.
   unfold memccpy_hit,conditional_copy_frame;exists h,k;repeat split;first[assumption|reflexivity].
 - assert (LT:k<conditional_copy_count s0) by (set (n:=conditional_copy_count s0) in *;clearbody n;clear - K BC;lia).
   pose proof (conditional_copy_source_read s0 h k 1 PRE0 ltac:(clear - LT;lia)) as READ.
   rewrite READ in BC0 |- *;rewrite conditional_copy_step1.
   unfold memccpy_tail,memccpy_bytes,conditional_copy_frame,memccpy_cursors;psimpl.
   exists h,(k+1);split;[exact (conditional_copy_history_advance h k (k+1) ltac:(clear;lia) H)|].
   split;[clear - LT;lia|]. split;[repeat split;first[assumption|reflexivity]|].
   split.
   + repeat split;try reflexivity;generalize (cdecl_arg s0),(binary_arg2 s0);clear;intros;f_equal;lia.
   + split;[apply remaining_decrement;assumption|]. apply nonmatching_prefix_advance1;[exact PREFIX|rewrite getmem_mod_l;exact BC0].
Qed.
