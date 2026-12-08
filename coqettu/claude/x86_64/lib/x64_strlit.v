(* Comparing a string with a literal through strcmp's contract (strcmp_proof.v).
   Written by Claude Opus 5.5 (claude-opus-5-5) and checked by Rocq. *)
Require Import Picinae_amd64.
Import X64Notations.
From Stdlib Require Import NArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi.
Require Import CoqEtTu.proofs.strlen_proof CoqEtTu.proofs.strcmp_proof.
Open Scope N.

(* the bytes of bs followed by a terminator lie at p *)
Definition lit (bs:list N) (i:N) : N := nth (N.to_nat i) bs 0.
Definition isstr (m:memory) (p:N) (bs:list N) := forall i, i <= N.of_nat (length bs) -> m Ⓑ[p ⊕ i] = lit bs i.

Lemma lit_end: forall bs, lit bs (N.of_nat (length bs)) = 0.
Proof. intros. unfold lit. rewrite Nat2N.id. apply nth_overflow, le_n. Qed.

Definition nonul (bs:list N) := forall i, i < N.of_nat (length bs) -> lit bs i <> 0.

Lemma nonul_check: forall bs, forallb (fun b => negb (b =? 0)) bs = true -> nonul bs.
Proof.
  intros bs H i I. rewrite forallb_forall in H. unfold lit. specialize (H (nth (N.to_nat i) bs 0)).
  intro E. rewrite E in H. cbn in H. discriminate H. rewrite <- E. apply nth_In. lia.
Qed.

Section Lit.
Variables (M m:memory) (p u:N) (bs:list N) (Lp:N).
Hypotheses (NZ: nonul bs) (U: isstr m u bs)
           (AP: forall i, i <= Lp -> M Ⓑ[p ⊕ i] = m Ⓑ[p ⊕ i]) (ZP: m Ⓑ[p ⊕ Lp] = 0)
           (AU: forall i, i <= N.of_nat (length bs) -> M Ⓑ[u ⊕ i] = m Ⓑ[u ⊕ i]).

Lemma stop_bound: forall K, strcmp_stop M p u K -> K <= Lp /\ K <= N.of_nat (length bs).
Proof.
  intros K [SP _]. split.
  - destruct (N.le_gt_cases K Lp) as [H|H]. exact H. exfalso. apply (proj2 (SP Lp H)). rewrite AP by lia. exact ZP.
  - destruct (N.le_gt_cases K (N.of_nat (length bs))) as [H|H]. exact H. exfalso.
    destruct (SP _ H) as [E N0]. apply N0. rewrite E, AU, U by lia. apply lit_end.
Qed.

Lemma stop_lit: forall K, strcmp_stop M p u K -> (M Ⓑ[p ⊕ K] = M Ⓑ[u ⊕ K] <-> isstr m p bs).
Proof.
  intros K ST. destruct (stop_bound K ST) as [KP KU]. destruct ST as [SP EN]. split.
  - intro E. assert (Z: M Ⓑ[p ⊕ K] = 0) by (destruct EN as [NE|Z]; [contradiction | exact Z]).
    assert (KE: K = N.of_nat (length bs)).
    { destruct (N.lt_ge_cases K (N.of_nat (length bs))) as [H|H]; [|lia]. exfalso.
      apply (NZ K H). rewrite <- U, <- AU, <- E by lia. exact Z. }
    intros i I. destruct (N.eq_dec i K) as [->|NE].
    + rewrite <- AP, E, AU, U by lia. reflexivity.
    + assert (IK: i < K) by lia. rewrite <- AP, (proj1 (SP i IK)), AU, U by lia. reflexivity.
  - intro IS. rewrite AP, AU, IS, U by lia. reflexivity.
Qed.
End Lit.

Lemma msub32_byte: forall a b, a < 256 -> b < 256 -> (msub 32 a b = 0 <-> a = b).
Proof. intros a b A B. unfold msub. change (2^32) with 4294967296. split; intro H; lia. Qed.
