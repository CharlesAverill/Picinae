(* Execute copied comparator arguments; original key is the first argument. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import lsearch_i386 i386_array_segments i386_linear_search lsearch_memory lsearch_world lsearch_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma lsearch_arguments_segment:forall s0 order s,lsearch_ready s0 order s ->forall t,
 nextinv' lsearch_i386 (lsearch_invs s0 order) lsearch_exit false ((Addr 0x6e0fe,s)::t).
Proof.
 intros s0 order s (k & SCAN & LT & WORLD & (SP & BP & DI & BX & RD & WR & DF)) t.
 pose proof WORLD as (SAVED & (RA & KEY & BASE & NP & WIDTH & CMP) & COUNT & DATA).
 assert (KEYREAD:getmem 32 LittleE 4 (lsearch_push1 s0 k (s V_MEM32)) (4+s0 R_ESP)=cdecl_arg s0).
 { unfold lsearch_push1;rewrite lsearch_stack_above by (clear;lia);exact KEY. }
 repeat array_segment_step;unfold lsearch_callsite;exists k,(s V_MEM32);split;[exact SCAN|];split;[exact LT|];split;[exact WORLD|].
 unfold lsearch_registers,lsearch_push2,lsearch_push1;psimpl;elimstore;psimpl.
 unfold lsearch_push1 in KEYREAD;rewrite ?KEYREAD,?KEY;repeat split;first[reflexivity|assumption].
Qed.
