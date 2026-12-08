Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_strings i386_binary_call i386_byte_search.
From Picinae.coqettu.codex.x86 Require Import i386_conditional_copy memccpy_i386 memccpy_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma memccpy_prefix_segment:forall s0 s (PRE0:conditional_copy_pre s0) t1,memccpy_align s0 s ->
 nextinv memccpy_i386 (memccpy_invs s0) memccpy_exit false ((Addr 0x30e2f,s)::t1).
Proof.
 intros s0 s PRE0 t1 (k & K & (MEM & SP & RD & WR & DF) & (AX & DX & BX) & SI & PREFIX).
 pose proof (conditional_copy_count_bound s0) as NB.
 pose proof (conditional_copy_char_bound s0) as CB.
 repeat x86_step.
 all: psimpl;csimpl.
 - unfold memccpy_align,memccpy_bytes,conditional_copy_frame,memccpy_cursors;psimpl.
   exists k;repeat split;first[assumption|reflexivity].
 - assert (END:k=conditional_copy_count s0) by (generalize dependent (conditional_copy_count s0);clear;intros;lia).
   unfold memccpy_absent,conditional_copy_frame;exists None;rewrite <-END;split;[exact I|]. split;[repeat split;first[assumption|reflexivity]|exact PREFIX].
 - assert (LT:k<conditional_copy_count s0) by (set (n:=conditional_copy_count s0) in *;clearbody n;clear - K BC0;lia).
   pose proof (conditional_copy_source_read s0 None k 1 PRE0 ltac:(clear - LT;lia)) as READ.
   rewrite READ in BC1 |- *;rewrite conditional_copy_step1.
   unfold memccpy_hit,conditional_copy_frame;exists None,k;repeat split;first[assumption|reflexivity|exact I].
 - assert (LT:k<conditional_copy_count s0) by (set (n:=conditional_copy_count s0) in *;clearbody n;clear - K BC0;lia).
   pose proof (conditional_copy_source_read s0 None k 1 PRE0 ltac:(clear - LT;lia)) as READ.
   rewrite READ in BC1 |- *;rewrite conditional_copy_step1.
   unfold memccpy_align,memccpy_bytes,conditional_copy_frame,memccpy_cursors;psimpl.
   exists (k+1).
   split;[clear - LT;lia|]. split;[repeat split;first[assumption|reflexivity]|].
   split.
   + repeat split;try reflexivity;generalize (cdecl_arg s0),(binary_arg2 s0);clear;intros;f_equal;lia.
   + split;[apply remaining_decrement;assumption|]. apply nonmatching_prefix_advance1;[exact PREFIX|rewrite getmem_mod_l;exact BC1].
Qed.
