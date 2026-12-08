(* Fixed lsearch/PIC/memcpy code and comparator code ownership. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_binary_call pc_thunk_ax_i386 memcpy_i386.
From Picinae.coqettu.codex.x86 Require Import lsearch_i386 i386_array_callback lsearch_memory lsearch_world.
From Stdlib Require Import NArith Lia.
Open Scope N.
Definition lsearch_static_linked : program := updateall2 lsearch_i386 (updateall2 pc_thunk_ax_i386 memcpy_i386).
Lemma lsearch_static_linked_caller : prog_subset lsearch_i386 lsearch_static_linked.
Proof.
  intros s a insn H. unfold lsearch_static_linked,updateall2,updateall,lsearch_i386,pc_thunk_ax_i386,memcpy_i386 in *.
  destruct a as [|a]; [discriminate|].
  repeat (destruct a as [a|a|]; cbn in *; try reflexivity; try congruence).
Qed.
Lemma lsearch_static_linked_memcpy : prog_subset memcpy_i386 lsearch_static_linked.
Proof. intros s a insn H. unfold lsearch_static_linked,updateall2,updateall. rewrite H. reflexivity. Qed.
Lemma lsearch_static_linked_thunk : prog_subset pc_thunk_ax_i386 lsearch_static_linked.
Proof.
  intros s a insn H. unfold lsearch_static_linked,updateall2,updateall,pc_thunk_ax_i386,memcpy_i386 in *.
  destruct a as [|a]; [discriminate|].
  repeat (destruct a as [a|a|]; cbn in *; try reflexivity; try congruence).
Qed.
Theorem lsearch_static_linked_welltyped : welltyped_prog x86typctx lsearch_static_linked.
Proof.
  intros s a. unfold lsearch_static_linked,updateall2,updateall.
  destruct (memcpy_i386 s a) as [[sz q]|] eqn:M.
  - pose proof (memcpy_i386.welltyped s a) as WT. rewrite M in WT. exact WT.
  - destruct (pc_thunk_ax_i386 s a) as [[sz q]|] eqn:T.
    + pose proof (pc_thunk_ax_i386.welltyped s a) as WT. rewrite T in WT. exact WT.
    + apply lsearch_i386.welltyped.
Qed.



Definition lsearch_body s0 order:=array_comparator lsearch_static_linked (linear_comparator s0) (cdecl_arg s0)
 (linear_element s0) (linear_count s0) (linear_original_data s0) (lsearch_callback_protected s0) order.
Definition lsearch_callback_code s0 order (body:lsearch_body s0 order):=comparator_code _ _ _ _ _ _ _ _ body.
Definition lsearch_linked s0 order body:=updateall2 lsearch_static_linked (lsearch_callback_code s0 order body).
Lemma lsearch_linked_static:forall s0 order body,prog_subset lsearch_static_linked (lsearch_linked s0 order body).
Proof.
 intros s0 order body s a insn H;unfold lsearch_linked,updateall2,updateall.
 destruct (lsearch_callback_code s0 order body s a) as [[n q]|] eqn:C;[|exact H].
 pose proof (comparator_disjoint _ _ _ _ _ _ _ _ body a s ltac:(unfold lsearch_callback_code in C;rewrite C;discriminate)) as NO.
 rewrite H in NO;discriminate.
Qed.
Lemma lsearch_linked_callback:forall s0 order body,prog_subset (lsearch_callback_code s0 order body) (lsearch_linked s0 order body).
Proof. intros s0 order body s a insn H;unfold lsearch_linked,updateall2,updateall;rewrite H;reflexivity. Qed.
Lemma lsearch_linked_welltyped:forall s0 order body,welltyped_prog x86typctx (lsearch_linked s0 order body).
Proof.
 intros s0 order body s a;unfold lsearch_linked,updateall2,updateall.
 destruct (lsearch_callback_code s0 order body s a) as [[n q]|] eqn:C.
 - pose proof (comparator_welltyped _ _ _ _ _ _ _ _ body s a) as WT;unfold lsearch_callback_code in C;rewrite C in WT;exact WT.
 - apply lsearch_static_linked_welltyped.
Qed.
