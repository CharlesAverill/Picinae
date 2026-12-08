(* Execute the actual indirect CALL and enter the proof-carrying comparator. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import bsearch_i386 i386_array_search bsearch_memory bsearch_world bsearch_support bsearch_call_memory bsearch_callback_call.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma bsearch_indirect_call:forall s0 order (body:bsearch_body s0 order) s,
 bsearch_pre s0 ->models x86typctx s ->bsearch_callsite s0 order s ->forall t,
 nextinv (bsearch_linked s0 order body) (bsearch_invs s0 order) bsearch_exit false ((Addr 0x750a1,s)::t).
Proof.
 intros s0 order body s PRE MDL (lo & count & seed & RANGE & POS & WORLD & MEM & (SP & BX & DI & RD & WR & DF) & SI & BP) t.
 assert (PUSHWORLD:bsearch_world s0 lo (bsearch_push2 s0 (lo+count/2) seed)).
 { unfold bsearch_push2,bsearch_push1;do 2 (apply bsearch_stack_store_world;[exact PRE|clear;lia|clear;lia|]);exact WORLD. }
 pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj1 (proj2 PUSHWORLD))))))) as CMP.
 unfold bsearch_arguments in *.
 change (getmem 32 LittleE 4 (bsearch_push2 s0 (lo+count/2) seed) (20+s0 R_ESP)=search_comparator s0) in CMP.
 assert (LOOK:=bsearch_linked_caller s0 order body s 0x750a1 _ eq_refl).
 eapply NIStep;[|exact LOOK|].
 - unfold effinv,effexit;rewrite LOOK;reflexivity.
 - ISA_symbolic_interp.
   eapply models_after_steps with (t1:=nil);[exact MDL|apply bsearch_linked_welltyped|].
   intro CMDL.
   psimpl_goal;rewrite ?MEM,?CMP.
   apply bsearch_actual_compare with (lo:=lo) (count:=count) (seed:=seed);try assumption.
   unfold bsearch_call_frame,bsearch_call_memory,bsearch_registers;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
Qed.
