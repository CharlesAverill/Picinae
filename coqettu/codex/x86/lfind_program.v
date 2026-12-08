(* Binary-search intervals and actual caller/callback cut states. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import lfind_i386 i386_array_search i386_array_callback lsearch_memory lfind_memory lfind_world.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition lfind_body s0 order:=array_comparator lfind_i386 (linear_comparator s0) (cdecl_arg s0)
 (linear_element s0) (linear_count s0) (linear_original_data s0) (lfind_callback_protected s0) order.
Definition lfind_callback_code s0 order (body:lfind_body s0 order):=comparator_code _ _ _ _ _ _ _ _ body.
Definition lfind_linked s0 order body:=updateall2 lfind_i386 (lfind_callback_code s0 order body).
Lemma lfind_linked_caller:forall s0 order body,prog_subset lfind_i386 (lfind_linked s0 order body).
Proof.
 intros s0 order body s a insn H;unfold lfind_linked,updateall2,updateall.
 destruct (lfind_callback_code s0 order body s a) as [[n q]|] eqn:C;[|exact H].
 pose proof (comparator_disjoint _ _ _ _ _ _ _ _ body a s ltac:(unfold lfind_callback_code in C;rewrite C;discriminate)) as NO.
 rewrite H in NO;discriminate.
Qed.
Lemma lfind_linked_callback:forall s0 order body,prog_subset (lfind_callback_code s0 order body) (lfind_linked s0 order body).
Proof. intros s0 order body s a insn H;unfold lfind_linked,updateall2,updateall;rewrite H;reflexivity. Qed.
Lemma lfind_linked_welltyped:forall s0 order body,welltyped_prog x86typctx (lfind_linked s0 order body).
Proof.
 intros s0 order body s a;unfold lfind_linked,updateall2,updateall.
 destruct (lfind_callback_code s0 order body s a) as [[n q]|] eqn:C.
 - pose proof (comparator_welltyped _ _ _ _ _ _ _ _ body s a) as WT;unfold lfind_callback_code in C;rewrite C in WT;exact WT.
 - apply lfind_i386.welltyped.
Qed.
