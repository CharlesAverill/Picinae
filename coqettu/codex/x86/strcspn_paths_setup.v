Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_strings i386_binary_call i386_memory i386_deep_stack.
From Picinae.coqettu.codex.x86 Require Import i386_byte_set i386_string_span i386_span_stack strcspn_i386 strcspn_support.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma strcspn_fill_setup_segment:forall s0 s t1,strcspn_ready s0 s ->
 nextinv strcspn_linked (strcspn_invs s0) strcspn_exit false ((Addr 0x3f47b,s)::t1).
Proof.
 intros s0 s t1 [(MF & SAVED & SP & DI & BP & RD & WR & DF) SI].
 repeat x86_step;unfold strcspn_fill_call,span_frame;psimpl;fold (span_table s0).
 split.
 - split.
   + repeat (apply span_stack_store_frame;[clear;lia|clear;lia|]);exact MF.
   + split.
     * repeat (apply span_store_saved;[clear;lia|clear;lia|]);exact SAVED.
     * repeat split;first[assumption|reflexivity].
 - split;[exact SI|]. rewrite ?span_saved_word_frame by (clear;lia).
   rewrite ?getmem_setmem by (clear;lia).
   split;[reflexivity|]. split;reflexivity.
Qed.
Lemma strcspn_short_setup_segment:forall s0 s t1,models x86typctx s ->strcspn_short_ready s0 s ->
 nextinv strcspn_linked (strcspn_invs s0) strcspn_exit false ((Addr 0x3f461,s)::t1).
Proof.
 intros s0 s t1 MDL [[(MF & SAVED & SP & DI & BP & RD & WR & DF) SI] [AX SHORT]].
 pose proof (span_above_read s0 (s V_MEM32) 4 MF ltac:(clear;lia)) as INPUT.
 assert (CB:scast 8 32 (strcspn_char s0)<2^32) by (rewrite <-AX;exact (MDL R_EAX 32 eq_refl)).
 assert (PB:cdecl_arg s0<2^32) by (unfold cdecl_arg;apply getmem_bound).
 repeat x86_step;unfold strcspn_short_call,span_frame;psimpl;rewrite INPUT;fold (cdecl_arg s0).
 split.
 - split.
   + repeat (apply span_stack_store_frame;[clear;lia|clear;lia|]);exact MF.
   + split.
     * repeat (apply span_store_saved;[clear;lia|clear;lia|]);exact SAVED.
     * repeat split;first[assumption|reflexivity].
 - split;[exact SHORT|]. rewrite ?span_saved_word_frame by (clear;lia).
   rewrite ?getmem_setmem by (clear;lia);try rewrite (N.mod_small _ _ PB);try rewrite (N.mod_small _ _ CB);split;reflexivity.
Qed.
