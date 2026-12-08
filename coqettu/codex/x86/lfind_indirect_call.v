(* Execute the actual indirect CALL and enter the proof-carrying comparator. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import lfind_i386 i386_array_search i386_linear_search lsearch_memory lfind_memory lfind_world lfind_support lfind_program lfind_call_memory lfind_callback_call.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma lfind_indirect_call:forall s0 order (body:lfind_body s0 order) s,
 lfind_pre s0 ->models x86typctx s ->lfind_callsite s0 order s ->forall t,
 nextinv (lfind_linked s0 order body) (lfind_invs s0 order) lfind_exit false ((Addr 0x6e179,s)::t).
Proof.
 intros s0 order body s PRE MDL (k & seed & SCAN & LT & WORLD & MEM & (SP & BP & DI & BX & RD & WR & DF) & SI) t.
 assert (PUSHWORLD:lfind_world s0 (lfind_push2 s0 k seed)).
 { unfold lfind_push2,lfind_push1;do 2 (apply lfind_stack_store_world;[exact PRE|clear;lia|clear;lia|]);exact WORLD. }
 pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj1 (proj2 PUSHWORLD))))))) as CMP.
 unfold lfind_arguments in *.
 change (getmem 32 LittleE 4 (lfind_push2 s0 k seed) (20+s0 R_ESP)=linear_comparator s0) in CMP.
 assert (LOOK:=lfind_linked_caller s0 order body s 0x6e179 _ eq_refl).
 eapply NIStep;[|exact LOOK|].
 - unfold effinv,effexit;rewrite LOOK;reflexivity.
 - ISA_symbolic_interp.
   eapply models_after_steps with (t1:=nil);[exact MDL|apply lfind_linked_welltyped|].
   intro CMDL.
   psimpl_goal;rewrite ?MEM,?CMP.
   apply lfind_actual_compare with (k:=k) (seed:=seed);try assumption.
   unfold lfind_call_frame,lfind_call_memory,lfind_registers;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
Qed.
