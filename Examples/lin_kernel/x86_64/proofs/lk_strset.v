(* Shared definitions and lemmas for strspn, strcspn and strpbrk (Linux 6.18.67).
   Model: written by Claude Opus 5.5 (claude-opus-5-5), an AI model by Anthropic,
   and machine-checked by Rocq.

   The kernel's strspn/strcspn/strpbrk inline strchr(set, c): scan set for the first
   byte equal to c, stopping at set's NUL, and then test the returned pointer against
   NULL.  A first occurrence at address 0 therefore counts as "not found".  nonull m r
   rules that out: no address the scan of r can reach is 0. *)

Require Import Picinae_amd64.
Import X64Notations.
From Stdlib Require Import NArith Lia.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common amd64_cstring.
Open Scope N.

Definition nonull (m:memory) (r:N) :=
  forall j, (forall k, k < j -> m Ⓑ[r ⊕ k] <> 0) -> r ⊕ j <> 0.

(* The scan of r for c (c <> 0) reached r's NUL at j without meeting c. *)
Lemma not_inset_end: forall m r c j,
  c <> 0 -> m Ⓑ[r ⊕ j] = 0 -> (forall k, k < j -> m Ⓑ[r ⊕ k] <> 0 /\ m Ⓑ[r ⊕ k] <> c) ->
  ~ inset m r c.
Proof.
  intros m r c j C0 Z NZ [j' [E B]].
  destruct (N.lt_trichotomy j' j) as [LT|[EQ|GT]].
    apply (proj2 (NZ j' LT)). assumption.
    subst j'. apply C0. rewrite <- E. assumption.
    apply (B j GT). assumption.
Qed.

(* The scan found c at j. *)
Lemma inset_found: forall m r c j,
  m Ⓑ[r ⊕ j] = c -> (forall k, k < j -> m Ⓑ[r ⊕ k] <> 0 /\ m Ⓑ[r ⊕ k] <> c) ->
  inset m r c.
Proof. intros m r c j E NZ. exists j. split. assumption. intros k K. apply NZ, K. Qed.

(* Extend a "scanned" property by one index. *)
Lemma scanned_succ {P: N -> Prop}: forall i, (forall k, k < i -> P k) -> P i ->
  forall k, k < i + 1 -> P k.
Proof.
  intros i H Pi k K. destruct (N.lt_ge_cases k i).
    apply H; assumption.
    replace k with i by lia. exact Pi.
Qed.

Lemma byte_plus: forall (m:memory) p k, m Ⓑ[p + k] = m Ⓑ[p ⊕ k].
Proof. intros. symmetry. apply getmem_mod_l. Qed.

Lemma byte_next: forall (m:memory) p k, m Ⓑ[1 + p + k] = m Ⓑ[p ⊕ (k+1)].
Proof. intros. rewrite <- (getmem_mod_l _ _ _ _ (1 + p + k)). f_equal. f_equal. lia. Qed.

Lemma byte_next2: forall (m:memory) p k, m Ⓑ[1 + p ⊕ k] = m Ⓑ[p ⊕ (k+1)].
Proof. intros. rewrite <- (getmem_mod_l _ _ _ _ (1 + p ⊕ k)), N.Div0.mod_mod. f_equal. f_equal. lia. Qed.

Lemma addr_next: forall p k, 1 + p ⊕ k = p ⊕ (k+1).
Proof. intros. f_equal. lia. Qed.

Lemma byte_zero: forall (m:memory) p, m Ⓑ[p] = m Ⓑ[p ⊕ 0].
Proof. intros. rewrite N.add_0_r. symmetry. apply getmem_mod_l. Qed.

Lemma byte_lt: forall (m:memory) a, m Ⓑ[a] < 2^8.
Proof. intros. apply getmem_bound. Qed.

(* A terminated string is shorter than the address space. *)
Lemma slen_lt: forall m p n, slen m p n -> n < 2^64.
Proof.
  intros m p n [NZ Z]. apply N.nle_gt. intro GE.
  apply (NZ (n - 2^64)). lia.
  rewrite <- Z. f_equal.
  replace (p + n) with (p + (n - 2^64) + 1 * 2^64) by lia.
  symmetry. apply N.Div0.mod_add.
Qed.

(* In a string of length n, a position whose predecessors are all nonzero and which
   is itself nonzero is before n. *)
Lemma slen_before: forall m p n i, slen m p n -> m Ⓑ[p ⊕ i] <> 0 ->
  (forall k, k < i -> m Ⓑ[p ⊕ k] <> 0) -> i < n.
Proof.
  intros m p n i [NZ Z] NI B. destruct (N.lt_trichotomy i n) as [LT|[EQ|GT]].
    assumption. subst. contradiction. exfalso. exact (B n GT Z).
Qed.

Ltac eqb_to_prop_lk :=
  repeat match goal with
  | H: (_ =? _) = true |- _ => apply N.eqb_eq in H
  | H: (_ =? _) = false |- _ => apply N.eqb_neq in H
  end.
