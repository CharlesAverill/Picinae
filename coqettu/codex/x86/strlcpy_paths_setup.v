Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_strings i386_binary_call i386_memory_copy i386_byte_search i386_search_arith.
From Picinae.coqettu.codex.x86 Require Import i386_truncating_memory i386_truncating_words strlcpy_i386 strlcpy_linked strlcpy_support.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma strlcpy_word_setup_segment:forall s0 s (PRE0:truncating_copy_pre s0) t1,strlcpy_word_setup s0 s ->
 nextinv strlcpy_linked (strlcpy_invs s0) strlcpy_exit false ((Addr 0x31523,s)::t1).
Proof.
 intros s0 s PRE0 t1 (k & K & POS & (MEM & SP & DI & RD & WR & DF) & [AX DX] & SI & PREFIX & NZ).
 pose proof (strlcpy_limit_bound s0) as LB.
 assert (KL:k<=strlcpy_limit s0) by (clear - K;lia).
 assert (KN:k<=memory_copy_count s0) by (unfold strlcpy_limit in K;set (n:=memory_copy_count s0) in *;clearbody n;clear - K;lia).
 pose proof (search_word_endpoint (strlcpy_limit s0) k LB KL) as (LOW & HIGH & MULT).
 repeat x86_step;unfold strlcpy_words,strlcpy_word_state,strlcpy_frame,strlcpy_cursors;psimpl.
 replace (binary_arg2 s0+k+(strlcpy_limit s0-k)) with (binary_arg2 s0+strlcpy_limit s0)
 by (set (q:=binary_arg2 s0) in *;set (lim:=strlcpy_limit s0) in *;clearbody q lim;clear - KL q;lia).
 rewrite truncating_word_setup_memory by assumption.
 exists k,(k+N.land (strlcpy_limit s0-k) 4294967292);repeat split;try assumption;try reflexivity.
 all: generalize (binary_arg2 s0),(strlcpy_limit s0);clear;intros;f_equal;lia.
Qed.
Lemma strlcpy_word_head_segment:forall s0 s t1,strlcpy_words s0 s ->
 nextinv strlcpy_linked (strlcpy_invs s0) strlcpy_exit false ((Addr 0x31552,s)::t1).
Proof.
 intros s0 s t1 (k & e & (K & E & MULT & POS & (MEM & SP & DI & RD & WR & DF) & [AX DX] & BP & PREFIX) & BX).
 pose proof (strlcpy_limit_bound s0) as LB.
 assert (KL:k<=strlcpy_limit s0) by (clear - K E;lia).
 assert (KB:k<2^32) by (clear - KL LB;lia).
 assert (EB:e<2^32) by (clear - E LB;lia).
 repeat x86_step;psimpl;csimpl.
 - unfold strlcpy_byte_setup,strlcpy_frame,strlcpy_cursors;psimpl.
   exists (Some k),k,false;split;[exact KL|]. split;[exact POS|]. split;[simpl;clear;lia|].
   split;[repeat split;first[assumption|reflexivity]|]. split;[split;first[assumption|reflexivity]|].
   split;[reflexivity|]. split;[exact PREFIX|intro EQ;discriminate].
 - unfold strlcpy_word_read,strlcpy_word_state,strlcpy_frame,strlcpy_cursors;psimpl.
   exists k,e;split;[repeat split;first[assumption|reflexivity]|]. apply search_word_room;assumption.
Qed.
