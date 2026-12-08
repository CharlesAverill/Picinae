Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_strings i386_binary_call i386_memory_copy i386_byte_search i386_search_arith.
From Picinae.coqettu.codex.x86 Require Import i386_truncating_memory i386_truncating_words strlcpy_i386 strlcpy_linked strlcpy_support.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma strlcpy_word_read_segment:forall s0 s (PRE0:truncating_copy_pre s0) t1,strlcpy_word_read s0 s ->
 nextinv strlcpy_linked (strlcpy_invs s0) strlcpy_exit false ((Addr 0x31556,s)::t1).
Proof.
 intros s0 s PRE0 t1 (k & e & (K & E & MULT & POS & (MEM & SP & DI & RD & WR & DF) & [AX DX] & BP & PREFIX) & ROOM).
 assert (KL:k<=strlcpy_limit s0) by (clear - K E;lia).
 assert (KN:k<=memory_copy_count s0) by (unfold strlcpy_limit in KL;set (n:=memory_copy_count s0) in *;clearbody n;clear - KL;lia).
 pose proof (truncating_copy_source_word s0 (Some k) k false PRE0 (strlcpy_written_fits s0 k false POS KL) PREFIX) as READ.
 pose proof (truncating_word_remaining s0 k k PRE0 KN) as REMAIN.
 repeat x86_step;psimpl.
 all: rewrite ?READ,?REMAIN in *;csimpl.
 - unfold strlcpy_word_store,strlcpy_word_state,strlcpy_frame,strlcpy_cursors;psimpl.
   exists k,e;split;[repeat split;first[assumption|reflexivity]|]. split;[exact ROOM|]. split;[reflexivity|].
   apply prefix_advance4;[exact PREFIX|rewrite getmem_mod_l;rewrite <-zero_mask32_machine;exact BC].
 - unfold strlcpy_byte_setup,strlcpy_frame,strlcpy_cursors;psimpl.
   exists (Some k),k,false;split;[exact KL|]. split;[exact POS|]. split;[simpl;clear;lia|].
   split;[repeat split;first[assumption|reflexivity]|]. split;[split;first[assumption|reflexivity]|].
   split;[reflexivity|]. split;[exact PREFIX|intro EQ;discriminate].
Qed.
Lemma strlcpy_word_store_segment:forall s0 s (PRE0:truncating_copy_pre s0) t1,strlcpy_word_store s0 s ->
 nextinv strlcpy_linked (strlcpy_invs s0) strlcpy_exit false ((Addr 0x31540,s)::t1).
Proof.
 intros s0 s PRE0 t1 (k & e & (K & E & MULT & POS & (MEM & SP & DI & RD & WR & DF) & [AX DX] & BP & PREFIX) & ROOM & BX & NEXT).
 assert (FIT:k+4<=strlcpy_limit s0) by (clear - ROOM E;lia).
 assert (KN:k+4<=memory_copy_count s0) by (unfold strlcpy_limit in FIT;set (n:=memory_copy_count s0) in *;clearbody n;clear - FIT;lia).
 pose proof (truncating_word_endpoint s0 k (k+4) PRE0 KN) as END.
 fold (strlcpy_limit s0) in END.
 pose proof (strlcpy_limit_bound s0) as LB.
 do 3 x86_step;psimpl;rewrite truncating_copy_step4.
 replace (4+binary_arg2 s0+k) with (binary_arg2 s0+(k+4)) by (generalize (binary_arg2 s0);clear;intros;lia).
 replace (4+cdecl_arg s0+k) with (cdecl_arg s0+(k+4)) by (generalize (cdecl_arg s0);clear;intros;lia).
 repeat x86_step;psimpl;rewrite END;psimpl.
 unfold strlcpy_words,strlcpy_word_state,strlcpy_frame,strlcpy_cursors;psimpl.
 rewrite (msub_sub 32 (strlcpy_limit s0) 4) by (clear - FIT;lia).
 rewrite (N.mod_small (strlcpy_limit s0-4) (2^32)) by (clear - FIT LB;lia).
 rewrite (msub_sub 32 (strlcpy_limit s0-4) k) by (clear - FIT;lia).
 rewrite (N.mod_small (strlcpy_limit s0-4-k) (2^32)) by (clear - FIT LB;lia).
 replace (strlcpy_limit s0-4-k) with (strlcpy_limit s0-(k+4)) by (generalize (strlcpy_limit s0);clear;intros;lia).
 rewrite truncating_word_save_remaining by assumption.
 exists (k+4),e;repeat split;try assumption;try reflexivity.
 apply search_word_multiple_next;assumption.
 all: generalize (cdecl_arg s0),(binary_arg2 s0);clear;intros;f_equal;lia.
Qed.
