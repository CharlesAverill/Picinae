Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_strings i386_binary_call i386_memory_copy.
From Picinae.coqettu.codex.x86 Require Import i386_truncating_memory strlcpy_i386 strlcpy_linked strlcpy_support.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma strlcpy_aligned_segment:forall s0 s t1,strlcpy_prefix_state s0 s ->
 nextinv strlcpy_linked (strlcpy_invs s0) strlcpy_exit false ((Addr 0x31534,s)::t1).
Proof.
 intros s0 s t1 (k & K & POS & (MEM & SP & DI & RD & WR & DF) & [AX DX] & SI & PREFIX).
 repeat x86_step;psimpl;csimpl.
 - unfold strlcpy_byte_setup,strlcpy_frame,strlcpy_cursors;psimpl;exists None,k,false.
   split;[exact K|]. split;[exact POS|]. split;[exact I|]. split;[repeat split;first[assumption|reflexivity]|].
   split;[split;first[assumption|reflexivity]|]. split;[first[assumption|reflexivity]|]. split;[exact PREFIX|intro EQ;discriminate].
 - unfold strlcpy_check_state,strlcpy_frame,strlcpy_cursors;psimpl;exists k,false.
   split;[set (lim:=strlcpy_limit s0) in *;clearbody lim;clear - K BC;lia|].
   split;[repeat split;first[assumption|reflexivity]|]. split;[split;first[assumption|reflexivity]|].
   split;[first[assumption|reflexivity]|]. split;[exact PREFIX|intro EQ;discriminate].
Qed.
Lemma strlcpy_check_segment:forall s0 s (PRE0:truncating_copy_pre s0) t1,strlcpy_check_state s0 s ->
 nextinv strlcpy_linked (strlcpy_invs s0) strlcpy_exit false ((Addr 0x3151e,s)::t1).
Proof.
 intros s0 s PRE0 t1 (k & z & K & (MEM & SP & DI & RD & WR & DF) & [AX DX] & SI & PREFIX & ZP).
 assert (POS:0<memory_copy_count s0) by (unfold strlcpy_limit in K;set (n:=memory_copy_count s0) in *;clearbody n;clear - K;lia).
 assert (KL:k<=strlcpy_limit s0) by (clear - K;lia).
 pose proof (truncating_copy_source_byte s0 None k z PRE0 (strlcpy_written_fits s0 k z POS KL) PREFIX) as READ.
 repeat x86_step;psimpl;rewrite ?getmem_mod_l in *;rewrite ?READ in *;csimpl.
 - unfold strlcpy_byte_setup,strlcpy_frame,strlcpy_cursors;psimpl;exists None,k,z.
   split;[exact KL|]. split;[exact POS|]. split;[exact I|]. split;[repeat split;first[assumption|reflexivity]|].
   split;[split;first[assumption|reflexivity]|]. split;[first[assumption|reflexivity]|exact (conj PREFIX ZP)].
 - destruct z;[exfalso;apply BC;apply ZP;reflexivity|].
   unfold strlcpy_word_setup,strlcpy_frame,strlcpy_cursors;psimpl;exists k.
   split;[exact K|]. split;[exact POS|]. split;[repeat split;first[assumption|reflexivity]|].
   split;[split;first[assumption|reflexivity]|]. split;[first[assumption|reflexivity]|exact (conj PREFIX BC)].
Qed.
Lemma strlcpy_prefix_segment:forall s0 s (PRE0:truncating_copy_pre s0) t1,strlcpy_prefix_state s0 s ->
 nextinv strlcpy_linked (strlcpy_invs s0) strlcpy_exit false ((Addr 0x3150c,s)::t1).
Proof.
 intros s0 s PRE0 t1 (k & K & POS & (MEM & SP & DI & RD & WR & DF) & [AX DX] & SI & PREFIX).
 pose proof (strlcpy_limit_bound s0) as LB.
 pose proof (truncating_copy_source_byte s0 None k false PRE0 (strlcpy_written_fits s0 k false POS K) PREFIX) as READ.
 repeat x86_step;psimpl;rewrite ?getmem_mod_l in *;csimpl.
 - unfold strlcpy_prefix_state,strlcpy_frame,strlcpy_cursors;psimpl;exists k.
   split;[exact K|]. split;[exact POS|]. split;[repeat split;first[assumption|reflexivity]|].
   split;[split;first[assumption|reflexivity]|]. split;first[assumption|reflexivity].
 - unfold strlcpy_byte_setup,strlcpy_frame,strlcpy_cursors;psimpl;exists None,k,false.
   split;[exact K|]. split;[exact POS|]. split;[exact I|]. split;[repeat split;first[assumption|reflexivity]|].
   split;[split;first[assumption|reflexivity]|]. split;[first[assumption|reflexivity]|]. split;[exact PREFIX|intro EQ;discriminate].
 - rewrite READ in BC1 |- *;rewrite BC1,truncating_copy_write_zero.
   assert (LT:k<strlcpy_limit s0) by (set (lim:=strlcpy_limit s0) in *;clearbody lim;clear - K BC0;lia).
   unfold strlcpy_check_state,strlcpy_frame,strlcpy_cursors;psimpl;exists k,true.
   split;[exact LT|]. split;[repeat split;first[assumption|reflexivity]|]. split;[split;first[assumption|reflexivity]|].
   split;[first[assumption|reflexivity]|]. split;[exact PREFIX|intro EQ;exact BC1].
 - rewrite READ in BC1 |- *;rewrite truncating_copy_step1.
   assert (LT:k<strlcpy_limit s0) by (set (lim:=strlcpy_limit s0) in *;clearbody lim;clear - K BC0;lia).
   rewrite (remaining_decrement (strlcpy_limit s0) k LB LT).
   unfold strlcpy_prefix_state,strlcpy_frame,strlcpy_cursors;psimpl;exists (k+1).
   split;[clear - LT;lia|]. split;[exact POS|]. split;[repeat split;first[assumption|reflexivity]|]. split.
   + split;generalize (cdecl_arg s0),(binary_arg2 s0);clear;intros;f_equal;lia.
   + split;[generalize (strlcpy_limit s0);clear;intros;lia|]. apply prefix_advance1;[exact PREFIX|rewrite getmem_mod_l;exact BC1].
Qed.
