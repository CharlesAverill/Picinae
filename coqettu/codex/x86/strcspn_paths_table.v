Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_strings i386_binary_call i386_memory.
From Picinae.coqettu.codex.x86 Require Import i386_byte_set i386_string_span i386_span_stack strcspn_i386 strcspn_support.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma strcspn_filled_segment:forall s0 s t1,strcspn_filled s0 s ->
 nextinv strcspn_linked (strcspn_invs s0) strcspn_exit false ((Addr 0x3f48c,s)::t1).
Proof.
 intros s0 s t1 ((MF & SAVED & SP & DI & BP & RD & WR & DF) & SI & EMPTY);destruct SAVED as [SSI SBX].
 repeat x86_step;unfold strcspn_build,span_frame;psimpl;exists 0.
 split;[repeat split;first[assumption|reflexivity]|]. split.
 - rewrite N.add_0_r,N.mod_small by (unfold binary_arg2;apply getmem_bound);reflexivity.
 - split;[intros i I;clear - I;lia|]. intros c C;rewrite (EMPTY c C);split;[intro F;contradiction|intro MEMBER;exact (reject_prefix_empty (s0 V_MEM32) (binary_arg2 s0) c MEMBER)].
Qed.
Lemma strcspn_build_segment:forall s0 s (PRE0:span_pre s0) t1,strcspn_build s0 s ->
 nextinv strcspn_linked (strcspn_invs s0) strcspn_exit false ((Addr 0x3f4a0,s)::t1).
Proof.
 intros s0 s PRE0 t1 (r & (MF & SAVED & SP & DI & BP & RD & WR & DF) & SI & PREFIX & REP);destruct SAVED as [SSI SBX].
 pose proof (span_reject_read s0 (s V_MEM32) r PRE0 MF PREFIX) as READ.
 repeat x86_step.
 all: psimpl;rewrite ?getmem_mod_l in *;rewrite ?READ in *;csimpl.
 - unfold span_frame;psimpl;split;[repeat split;first[assumption|reflexivity]|].
   apply (byte_set_complete_membership (s0 V_MEM32) (binary_arg2 s0) r (span_table s0) (s V_MEM32));assumption.
 - set (c:=getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+r)) in *.
   assert (CB:c<256) by (unfold c;apply getmem_bound).
   assert (INDEX:N.shiftr c 5=byte_set_index c) by (unfold byte_set_index;rewrite N.shiftr_div_pow2;reflexivity).
   assert (BIT:N.shiftl 1 (c mod 32)=2^byte_set_bit c) by (rewrite N.shiftl_mul_pow2,N.mul_1_l;reflexivity).
   unfold span_frame;psimpl;rewrite INDEX,BIT.
   replace (byte_set_index c*4) with (4*byte_set_index c) by (clear;lia).
   fold (span_table s0);fold (byte_set_insert (s V_MEM32) (span_table s0) c).
   exists (r+1);split.
   + split;[apply span_table_insert_frame;assumption|].
     split;[apply span_table_insert_saved;[exact CB|split;assumption]|].
     repeat split;first[assumption|reflexivity].
   + split.
     * generalize (binary_arg2 s0);clear;intro q;f_equal;lia.
     * split.
       -- apply prefix_advance1;[exact PREFIX|rewrite getmem_mod_l;exact BC].
       -- apply reject_prefix_table_advance;exact REP.
Qed.
