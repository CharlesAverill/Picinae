Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_strings i386_binary_call i386_memory_copy i386_search_arith.
From Picinae.coqettu.codex.x86 Require Import i386_truncating_memory strlcpy_i386 strlcpy_linked strlcpy_support.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma strlcpy_history_advance:forall h k j,k<=j ->strlcpy_history k h ->strlcpy_history j h.
Proof. intros [i|] k j K H;simpl in *;[clear - K H;lia|exact I]. Qed.
Lemma strlcpy_byte_setup_segment:forall s0 s t1,strlcpy_byte_setup s0 s ->
 nextinv strlcpy_linked (strlcpy_invs s0) strlcpy_exit false ((Addr 0x314e8,s)::t1).
Proof.
 intros s0 s t1 (h & k & z & K & POS & H & (MEM & SP & DI & RD & WR & DF) & [AX DX] & SI & PREFIX & ZP).
 repeat x86_step;unfold strlcpy_frame,strlcpy_cursors;psimpl.
 rewrite search_endpoint_write by exact K.
 exists h,k,z;split;[exact K|]. split;[exact POS|]. split;[exact H|]. split;[repeat split;first[assumption|reflexivity]|].
 split;[split;first[assumption|reflexivity]|]. split;[reflexivity|exact (conj PREFIX ZP)].
Qed.
Lemma strlcpy_byte_loop_segment:forall s0 s (PRE0:truncating_copy_pre s0) t1,strlcpy_bytes s0 s ->
 nextinv strlcpy_linked (strlcpy_invs s0) strlcpy_exit false ((Addr 0x314ea,s)::t1).
Proof.
 intros s0 s PRE0 t1 (h & k & z & K & POS & H & (MEM & SP & DI & RD & WR & DF) & [AX DX] & SI & PREFIX & ZP).
 pose proof (strlcpy_limit_bound s0) as LB.
 assert (KB:k<2^32) by (clear - K LB;lia).
 pose proof (truncating_copy_source_byte s0 h k z PRE0 (strlcpy_written_fits s0 k z POS K) PREFIX) as READ.
 repeat x86_step;psimpl;csimpl.
 - unfold strlcpy_terminate,strlcpy_stop,strlcpy_frame,strlcpy_cursors;psimpl.
   exists h,k,z;split;[exact POS|]. split;[exact (conj K (conj PREFIX (or_introl (eq_sym BC))))|].
   split;[exact H|]. split;[repeat split;first[assumption|reflexivity]|]. split;first[assumption|reflexivity].
 - rewrite READ in BC0 |- *;rewrite BC0,truncating_copy_write_zero.
   unfold strlcpy_terminate,strlcpy_stop,strlcpy_frame,strlcpy_cursors;psimpl.
   exists h,k,true;split;[exact POS|]. split;[exact (conj K (conj PREFIX (or_intror BC0)))|].
   split;[exact H|]. split;[repeat split;first[assumption|reflexivity]|]. split;first[assumption|reflexivity].
 - rewrite READ in BC0 |- *.
   assert (LT:k<strlcpy_limit s0) by (clear - K BC;lia).
   destruct z;[exfalso;apply BC0;apply ZP;reflexivity|]. rewrite truncating_copy_step1.
   unfold strlcpy_bytes,strlcpy_frame,strlcpy_cursors;psimpl.
   exists h,(k+1),false;split;[clear - LT;lia|]. split;[exact POS|].
   split;[exact (strlcpy_history_advance h k (k+1) ltac:(clear;lia) H)|].
   split;[repeat split;first[assumption|reflexivity]|]. split.
   + split;generalize (cdecl_arg s0),(binary_arg2 s0);clear;intros;f_equal;lia.
   + split;[reflexivity|]. split.
     * apply prefix_advance1;[exact PREFIX|rewrite getmem_mod_l;exact BC0].
     * intro EQ;discriminate.
Qed.
