(* Execute the actual indirect CALL and enter the proof-carrying comparator. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import lsearch_i386 i386_array_search i386_linear_search lsearch_memory lsearch_world lsearch_support lsearch_program lsearch_call_memory lsearch_callback_call.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma lsearch_indirect_call:forall s0 order (body:lsearch_body s0 order) s,
 lsearch_pre s0 ->models x86typctx s ->lsearch_callsite s0 order s ->forall t,
 nextinv (lsearch_linked s0 order body) (lsearch_invs s0 order) lsearch_exit false ((Addr 0x6e108,s)::t).
Proof.
 intros s0 order body s PRE MDL (k & seed & SCAN & LT & WORLD & MEM & (SP & BP & DI & BX & RD & WR & DF) & SI) t.
 assert (PUSHWORLD:lsearch_world s0 (lsearch_push2 s0 k seed)).
 { unfold lsearch_push2,lsearch_push1;do 2 (apply lsearch_stack_store_world;[exact PRE|clear;lia|clear;lia|]);exact WORLD. }
 pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj1 (proj2 PUSHWORLD))))))) as CMP.
 unfold lsearch_arguments in *.
 change (getmem 32 LittleE 4 (lsearch_push2 s0 k seed) (20+s0 R_ESP)=linear_comparator s0) in CMP.
 assert (LOOK:=lsearch_linked_static s0 order body s 0x6e108 _ (lsearch_static_linked_caller s 0x6e108 _ eq_refl)).
 eapply NIStep;[|exact LOOK|].
 - unfold effinv,effexit;rewrite LOOK;reflexivity.
 - ISA_symbolic_interp.
   eapply models_after_steps with (t1:=nil);[exact MDL|apply lsearch_linked_welltyped|].
   intro CMDL.
   psimpl_goal;rewrite ?MEM,?CMP.
   apply lsearch_actual_compare with (k:=k) (seed:=seed);try assumption.
   unfold lsearch_call_frame,lsearch_call_memory,lsearch_registers;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
Qed.
