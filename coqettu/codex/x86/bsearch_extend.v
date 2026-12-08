(* Caller-only machine segments remain valid in the linked callback program. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls.
From Picinae.coqettu.codex.x86 Require Import bsearch_i386 i386_array_callback bsearch_support.
From Stdlib Require Import NArith.
Open Scope N.
Lemma bsearch_cuts_supported:forall s0 order,code_supported bsearch_i386 (bsearch_invs s0 order) bsearch_exit.
Proof.
 intros s0 order t NO;destruct t as [|[[a|i] s] tl];try (split;reflexivity).
 unfold bsearch_invs,bsearch_exit,at_address,bsearch_i386 in *;destruct a as [|a];[split;reflexivity|].
 repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try discriminate).
Qed.
Lemma bsearch_segment_extend:forall prog (EXT:prog_subset bsearch_i386 prog) s0 order b t,
 nextinv' bsearch_i386 (bsearch_invs s0 order) bsearch_exit b t ->
 nextinv prog (bsearch_invs s0 order) bsearch_exit b t.
Proof.
 intros prog EXT s0 order b t SEG XP;eapply nextinv'_pmono;[exact EXT| |exact SEG].
 intros a s tl EX NO;exact (proj1 (bsearch_cuts_supported s0 order ((Addr a,s)::tl) NO)).
Qed.
Lemma bsearch_callback_disjoint_cuts:forall s0 order (body:bsearch_body s0 order) a s tl,
 bsearch_callback_code s0 order body s a<>None ->
 bsearch_invs s0 order ((Addr a,s)::tl)=None /\bsearch_exit ((Addr a,s)::tl)=false.
Proof.
 intros s0 order body a s tl CODE;apply bsearch_cuts_supported.
 exact (comparator_disjoint _ _ _ _ _ _ _ _ body a s CODE).
Qed.
Lemma bsearch_callback_may_call:forall s0 order (body:bsearch_body s0 order) i sc,
 may_call (bsearch_linked s0 order body) (bsearch_invs s0 order) bsearch_exit
  (closed_invs (bsearch_callback_code s0 order body) (comparator_invs _ _ _ _ _ _ _ _ body i sc))
  (comparator_exit _ _ _ _ _ _ _ _ body i sc).
Proof.
 intros s0 order body i sc;apply may_call_closed.
 - apply bsearch_linked_callback.
 - apply (comparator_supported _ _ _ _ _ _ _ _ body i sc).
 - apply bsearch_callback_disjoint_cuts.
 - apply (comparator_head _ _ _ _ _ _ _ _ body i sc).
 - apply (comparator_exit_head _ _ _ _ _ _ _ _ body i sc).
Qed.
