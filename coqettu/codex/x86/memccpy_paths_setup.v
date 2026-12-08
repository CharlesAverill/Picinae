Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_binary_call i386_byte_search i386_search_arith.
From Picinae.coqettu.codex.x86 Require Import i386_conditional_copy memccpy_i386 memccpy_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma memccpy_word_setup_segment:forall s0 s (PRE0:conditional_copy_pre s0) t1,memccpy_align s0 s ->
 nextinv memccpy_i386 (memccpy_invs s0) memccpy_exit false ((Addr 0x30e4a,s)::t1).
Proof.
 intros s0 s PRE0 t1 (k & K & (MEM & SP & RD & WR & DF) & (AX & DX & BX) & SI & PREFIX).
 pose proof (conditional_copy_count_bound s0) as NB.
 pose proof (conditional_copy_char_bound s0) as CB.
 pose proof (search_word_endpoint (conditional_copy_count s0) k NB K) as (LOW & HIGH & MULT).
 repeat x86_step;unfold memccpy_words,memccpy_word_state,conditional_copy_frame,memccpy_cursors;psimpl.
 rewrite conditional_copy_repeated_product by exact CB.
 replace (binary_arg2 s0+k+(conditional_copy_count s0-k)) with (binary_arg2 s0+conditional_copy_count s0) by (set (n:=conditional_copy_count s0) in *;clearbody n;generalize (binary_arg2 s0);clear - K;intros;lia).
 rewrite conditional_copy_setup_memory by assumption.
 exists k,(k+N.land (conditional_copy_count s0-k) 4294967292).
 repeat split;try assumption;try reflexivity;apply search_word_address.
Qed.
Lemma memccpy_word_head_segment:forall s0 s t1,memccpy_words s0 s ->
 nextinv memccpy_i386 (memccpy_invs s0) memccpy_exit false ((Addr 0x30e91,s)::t1).
Proof.
 intros s0 s t1 (k & e & (K & E & MULT & (MEM & SP & RD & WR & DF) & (AX & DX & BX) & BP & PREFIX) & DI).
 pose proof (conditional_copy_count_bound s0) as NB.
 assert (KN:k<=conditional_copy_count s0) by (clear - K E;lia).
 assert (KB:k<2^32) by (clear - KN NB;lia).
 assert (EB:e<2^32) by (clear - E NB;lia).
 repeat x86_step;psimpl;csimpl.
 - unfold memccpy_tail,memccpy_bytes,conditional_copy_frame,memccpy_cursors.
   exists (Some k),k;split;[simpl;clear;lia|]. repeat split;first[assumption|reflexivity].
 - unfold memccpy_word_read,memccpy_word_state,conditional_copy_frame,memccpy_cursors.
   exists k,e;split;[repeat split;first[assumption|reflexivity]|]. apply search_word_room;try assumption.
Qed.
