(* Execute copied comparator arguments; original key is the first argument. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import lfind_i386 i386_array_segments i386_linear_search lsearch_memory lfind_memory lfind_world lfind_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma lfind_arguments_segment:forall s0 order s,lfind_ready s0 order s ->forall t,
 nextinv' lfind_i386 (lfind_invs s0 order) lfind_exit false ((Addr 0x6e16f,s)::t).
Proof.
 intros s0 order s (k & SCAN & LT & WORLD & (SP & BP & DI & BX & RD & WR & DF)) t.
 pose proof WORLD as (SAVED & (RA & KEY & BASE & NP & WIDTH & CMP) & COUNT & DATA).
 assert (KEYREAD:getmem 32 LittleE 4 (lfind_push1 s0 k (s V_MEM32)) (4+s0 R_ESP)=cdecl_arg s0).
 { unfold lfind_push1;rewrite lfind_stack_above by (clear;lia);exact KEY. }
 repeat array_segment_step;unfold lfind_callsite;exists k,(s V_MEM32);split;[exact SCAN|];split;[exact LT|];split;[exact WORLD|].
 unfold lfind_registers,lfind_push2,lfind_push1;psimpl;elimstore;psimpl.
 unfold lfind_push1 in KEYREAD;rewrite ?KEYREAD,?KEY;repeat split;first[reflexivity|assumption].
Qed.
