(* Caller-only machine segments remain valid in the linked callback program. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls.
From Picinae.coqettu.codex.x86 Require Import lfind_i386 i386_array_callback lfind_support lfind_program.
From Stdlib Require Import NArith.
Open Scope N.
Lemma lfind_cuts_supported:forall s0 order,code_supported lfind_i386 (lfind_invs s0 order) lfind_exit.
Proof.
 intros s0 order t NO;destruct t as [|[[a|i] s] tl];try (split;reflexivity).
 unfold lfind_invs,lfind_exit,at_address,lfind_i386 in *;destruct a as [|a];[split;reflexivity|].
 repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try discriminate).
Qed.
Lemma lfind_segment_extend:forall prog (EXT:prog_subset lfind_i386 prog) s0 order b t,
 nextinv' lfind_i386 (lfind_invs s0 order) lfind_exit b t ->
 nextinv prog (lfind_invs s0 order) lfind_exit b t.
Proof.
 intros prog EXT s0 order b t SEG XP;eapply nextinv'_pmono;[exact EXT| |exact SEG].
 intros a s tl EX NO;exact (proj1 (lfind_cuts_supported s0 order ((Addr a,s)::tl) NO)).
Qed.
Lemma lfind_callback_disjoint_cuts:forall s0 order (body:lfind_body s0 order) a s tl,
 lfind_callback_code s0 order body s a<>None ->
 lfind_invs s0 order ((Addr a,s)::tl)=None /\lfind_exit ((Addr a,s)::tl)=false.
Proof.
 intros s0 order body a s tl CODE;apply lfind_cuts_supported.
 exact(comparator_disjoint _ _ _ _ _ _ _ _ body a s CODE).
Qed.
Lemma lfind_callback_may_call:forall s0 order (body:lfind_body s0 order) i sc,
 may_call (lfind_linked s0 order body) (lfind_invs s0 order) lfind_exit
  (closed_invs (lfind_callback_code s0 order body) (comparator_invs _ _ _ _ _ _ _ _ body i sc))
  (comparator_exit _ _ _ _ _ _ _ _ body i sc).
Proof.
 intros s0 order body i sc;apply may_call_closed.
 - apply lfind_linked_callback.
 - apply (comparator_supported _ _ _ _ _ _ _ _ body i sc).
 - apply lfind_callback_disjoint_cuts.
 - apply (comparator_head _ _ _ _ _ _ _ _ body i sc).
 - apply (comparator_exit_head _ _ _ _ _ _ _ _ body i sc).
Qed.
