Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_binary_call i386_byte_search i386_search_arith.
From Picinae.coqettu.codex.x86 Require Import i386_conditional_copy memccpy_i386 memccpy_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma memccpy_word_read_segment:forall s0 s (PRE0:conditional_copy_pre s0) t1,memccpy_word_read s0 s ->
 nextinv memccpy_i386 (memccpy_invs s0) memccpy_exit false ((Addr 0x30e95,s)::t1).
Proof.
 intros s0 s PRE0 t1 (k & e & (K & E & MULT & (MEM & SP & RD & WR & DF) & (AX & DX & BX) & BP & PREFIX) & ROOM).
 assert (KN:k<=conditional_copy_count s0) by (clear - K E;lia).
 assert (FIT:k+4<=conditional_copy_count s0) by (clear - ROOM E;lia).
 pose proof (conditional_copy_source_read s0 (Some k) k 4 PRE0 FIT) as READ.
 pose proof (conditional_copy_local_char s0 k k PRE0 KN) as CHAR.
 pose proof (conditional_copy_local_remaining s0 k k PRE0 KN KN) as REMAIN.
 pose proof (conditional_copy_char_bound s0) as CB.
 repeat x86_step;psimpl.
 all: rewrite ?CHAR,?READ,?REMAIN in *;csimpl.
 - unfold memccpy_word_store,memccpy_word_state,conditional_copy_frame,memccpy_cursors;psimpl.
   exists k,e;split;[repeat split;first[assumption|reflexivity]|]. split;[exact ROOM|]. split;[reflexivity|].
   apply nonmatching_prefix_advance4;[exact CB|exact PREFIX|rewrite getmem_mod_l;rewrite <-zero_mask32_machine;rewrite N.lxor_comm;exact BC].
 - unfold memccpy_tail,memccpy_bytes,conditional_copy_frame,memccpy_cursors;psimpl.
   exists (Some k),k;split;[simpl;clear;lia|]. repeat split;first[assumption|reflexivity].
Qed.
Lemma memccpy_word_store_segment:forall s0 s (PRE0:conditional_copy_pre s0) t1,memccpy_word_store s0 s ->
 nextinv memccpy_i386 (memccpy_invs s0) memccpy_exit false ((Addr 0x30e80,s)::t1).
Proof.
 intros s0 s PRE0 t1 (k & e & (K & E & MULT & (MEM & SP & RD & WR & DF) & (AX & DX & BX) & BP & PREFIX) & ROOM & DI & NEXT).
 assert (FIT:k+4<=conditional_copy_count s0) by (clear - ROOM E;lia).
 pose proof (conditional_copy_local_end s0 k (k+4) PRE0 FIT) as END.
 pose proof (conditional_copy_count_bound s0) as NB.
 do 3 x86_step;psimpl;rewrite conditional_copy_step4.
 replace (4+binary_arg2 s0+k) with (binary_arg2 s0+(k+4)) by (generalize (binary_arg2 s0);clear;intros;lia).
 replace (4+cdecl_arg s0+k) with (cdecl_arg s0+(k+4)) by (generalize (cdecl_arg s0);clear;intros;lia).
 repeat x86_step;psimpl.
 rewrite END;psimpl.
 unfold memccpy_words,memccpy_word_state,conditional_copy_frame,memccpy_cursors;psimpl.
 rewrite (msub_sub 32 (conditional_copy_count s0) 4) by (clear - FIT;lia).
 rewrite (N.mod_small (conditional_copy_count s0-4) (2^32)) by (clear - FIT NB;lia).
 rewrite (msub_sub 32 (conditional_copy_count s0-4) k) by (clear - FIT;lia).
 rewrite (N.mod_small (conditional_copy_count s0-4-k) (2^32)) by (clear - FIT NB;lia).
 replace (conditional_copy_count s0-4-k) with (conditional_copy_count s0-(k+4)) by (generalize (conditional_copy_count s0);clear;intro n;lia).
 rewrite conditional_copy_save_remaining by assumption.
 exists (k+4),e;repeat split;try assumption;try reflexivity.
 apply search_word_multiple_next;assumption.
 all: generalize (cdecl_arg s0),(binary_arg2 s0);clear;intros;f_equal;lia.
Qed.
