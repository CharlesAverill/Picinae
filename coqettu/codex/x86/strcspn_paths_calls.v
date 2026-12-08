Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_decimal i386_strings i386_binary_call i386_memory i386_deep_stack i386_calls memset_support strchrnul_support.
From Picinae.coqettu.codex.x86 Require Import i386_byte_set i386_string_span i386_span_stack strcspn_i386 strcspn_support strcspn_fill_memory strcspn_fill_call strcspn_short_memory strcspn_search_call.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma strcspn_actual_fill_segment:forall s0 s t1,models x86typctx s ->strcspn_fill_call s0 s ->
 nextinv strcspn_linked (strcspn_invs s0) strcspn_exit false ((Addr 0x3f487,s)::t1).
Proof.
 intros s0 s t1 MDL ((MF & SAVED & SP & DI & BP & RD & WR & DF) & SI & P & C & N).
 pose proof (f_equal (fun x=>x mod 2^(1*8)) C) as CBYTE;cbn beta in CBYTE;rewrite getmem_mod in CBYTE;change (getmem 32 LittleE 1 (s V_MEM32) (msub 32 (s0 R_ESP) 56)=0) in CBYTE.
 ISA_invseek;eapply models_after_steps with (t1:=nil);[exact MDL|apply strcspn_linked_welltyped|].
 intro CMDL;apply strcspn_memset_call;[exact CMDL|].
 unfold strcspn_fill_entry,span_frame,cdecl_arg,memset_char,memset_count;psimpl;try rewrite SP;psimpl.
 split.
 - split;[apply span_stack_store_frame;[clear;lia|clear;lia|exact MF]|].
   split;[apply span_store_saved;[clear;lia|clear;lia|exact SAVED]|]. repeat split;first[assumption|reflexivity].
 - split;[exact SI|].
   rewrite ?span_saved_word_frame by (clear;lia);rewrite ?getmem_setmem by (clear;lia).
   repeat split;first[assumption|reflexivity].
Qed.
Lemma strcspn_actual_search_segment:forall s0 s (PRE0:span_pre s0) t1,models x86typctx s ->strcspn_short_call s0 s ->
 nextinv strcspn_linked (strcspn_invs s0) strcspn_exit false ((Addr 0x3f469,s)::t1).
Proof.
 intros s0 s PRE0 t1 MDL ((MF & SAVED & SP & DI & BP & RD & WR & DF) & SHORT & P & C).
 pose proof (f_equal (fun x=>x mod 2^(1*8)) C) as CBYTE;cbn beta in CBYTE;rewrite getmem_mod,decimal_sign_low_byte in CBYTE by (unfold strcspn_char;apply getmem_bound).
 ISA_invseek;eapply models_after_steps with (t1:=nil);[exact MDL|apply strcspn_linked_welltyped|].
 intro CMDL;apply strcspn_strchrnul_call;[exact PRE0|exact CMDL|].
 unfold strcspn_search_entry,span_frame,cdecl_arg,strchrnul_char;psimpl;try rewrite SP;psimpl.
 split.
 - split;[apply span_stack_store_frame;[clear;lia|clear;lia|exact MF]|].
   split;[apply span_store_saved;[clear;lia|clear;lia|exact SAVED]|]. repeat split;first[assumption|reflexivity].
 - split;[exact SHORT|].
   rewrite ?span_saved_word_frame by (clear;lia);rewrite ?getmem_setmem by (clear;lia).
   repeat split;first[assumption|reflexivity].
Qed.
