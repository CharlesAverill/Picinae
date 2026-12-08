(* Execute the actual append memcpy CALL instruction before closed composition. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls.
From Picinae.coqettu.codex.x86 Require Import lsearch_i386 i386_array_search lsearch_memory lsearch_world lsearch_support lsearch_program lsearch_memcpy_call.
From Stdlib Require Import NArith.
Import X86Notations.
Open Scope N.
Lemma lsearch_copy_callsite:forall s0 order(body:lsearch_body s0 order)s,
 lsearch_pre s0 ->lsearch_insert_pre s0 ->models x86typctx s ->lsearch_copy_site s0 order s ->forall t,
 nextinv(lsearch_linked s0 order body)(lsearch_invs s0 order)lsearch_exit false((Addr 0x6e13b,s)::t).
Proof.
 intros s0 order body s PRE INSERT MDL [PREFIX (seed & WORLD & MEM & SP & BP & DI & BX & RD & WR & DF)]t.
 assert(LOOK:=lsearch_linked_static s0 order body s 0x6e13b _ (lsearch_static_linked_caller s 0x6e13b _ eq_refl)).
 eapply NIStep;[|exact LOOK|].
 - unfold effinv,effexit;rewrite LOOK;reflexivity.
 - ISA_symbolic_interp;eapply models_after_steps with(t1:=nil);[exact MDL|apply lsearch_linked_welltyped|].
   intro CMDL;apply lsearch_actual_memcpy with(seed:=seed);try assumption.
   unfold lsearch_copy_frame,lsearch_copy_memory;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
Qed.
