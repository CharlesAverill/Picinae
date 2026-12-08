(* Caller-only machine segments remain valid in the linked callback program. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls.
From Picinae.coqettu.codex.x86 Require Import lsearch_i386 i386_array_callback lsearch_support lsearch_program.
From Stdlib Require Import NArith.
Open Scope N.
Lemma lsearch_cuts_supported:forall s0 order,code_supported lsearch_i386 (lsearch_invs s0 order) lsearch_exit.
Proof.
 intros s0 order t NO;destruct t as [|[[a|i] s] tl];try (split;reflexivity).
 unfold lsearch_invs,lsearch_exit,at_address,lsearch_i386 in *;destruct a as [|a];[split;reflexivity|].
 repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try discriminate).
Qed.
Lemma lsearch_segment_extend:forall prog (EXT:prog_subset lsearch_i386 prog) s0 order b t,
 nextinv' lsearch_i386 (lsearch_invs s0 order) lsearch_exit b t ->
 nextinv prog (lsearch_invs s0 order) lsearch_exit b t.
Proof.
 intros prog EXT s0 order b t SEG XP;eapply nextinv'_pmono;[exact EXT| |exact SEG].
 intros a s tl EX NO;exact (proj1 (lsearch_cuts_supported s0 order ((Addr a,s)::tl) NO)).
Qed.
Lemma lsearch_callback_disjoint_cuts:forall s0 order (body:lsearch_body s0 order) a s tl,
 lsearch_callback_code s0 order body s a<>None ->
 lsearch_invs s0 order ((Addr a,s)::tl)=None /\lsearch_exit ((Addr a,s)::tl)=false.
Proof.
 intros s0 order body a s tl CODE;apply lsearch_cuts_supported.
 pose proof (comparator_disjoint _ _ _ _ _ _ _ _ body a s CODE) as NO.
 destruct (lsearch_i386 s a) as [q|] eqn:RAW;[|reflexivity].
 rewrite (lsearch_static_linked_caller s a q RAW) in NO;discriminate.
Qed.
Lemma lsearch_callback_may_call:forall s0 order (body:lsearch_body s0 order) i sc,
 may_call (lsearch_linked s0 order body) (lsearch_invs s0 order) lsearch_exit
  (closed_invs (lsearch_callback_code s0 order body) (comparator_invs _ _ _ _ _ _ _ _ body i sc))
  (comparator_exit _ _ _ _ _ _ _ _ body i sc).
Proof.
 intros s0 order body i sc;apply may_call_closed.
 - apply lsearch_linked_callback.
 - apply (comparator_supported _ _ _ _ _ _ _ _ body i sc).
 - apply lsearch_callback_disjoint_cuts.
 - apply (comparator_head _ _ _ _ _ _ _ _ body i sc).
 - apply (comparator_exit_head _ _ _ _ _ _ _ _ body i sc).
Qed.
