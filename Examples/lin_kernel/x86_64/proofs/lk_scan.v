(* Shared definitions and lemmas for the byte-scanning functions of lib/string.c
   (strchr, strchrnul, strnchr, strrchr, memchr, memscan, ...), Linux 6.18.67 x86_64.
   Model: written by Claude Opus 5.5 (claude-opus-5-5), an AI model by Anthropic,
   and machine-checked by Rocq.

   Addresses are p ⊕ i (mod 2^64), so the specifications need no bound on the length of
   a string: they are partial-correctness statements about the bytes actually scanned. *)
Require Import Picinae_amd64.
From Stdlib Require Import NArith Lia.
Import X64Notations.
Open Scope N.

(* every byte of p[0, k) satisfies P *)
(* Byte reads take their address mod 2^64 (getmem_mod_l), so p + i below is the address p ⊕ i. *)
Definition all_before (m:memory) p k (P: N -> Prop) := forall i, i < k -> P (m Ⓑ[p + i]).

Lemma all_before_0: forall m p P, all_before m p 0 P.
Proof. intros m p P i I. lia. Qed.

Lemma all_before_S: forall m p k (P: N -> Prop),
  all_before m p k P -> P (m Ⓑ[p + k]) -> all_before m p (k+1) P.
Proof.
  intros m p k P A H i I. destruct (N.lt_ge_cases i k). apply A; assumption.
  replace i with k by lia. assumption.
Qed.

Lemma scan_byte0: forall (m:memory) p, m Ⓑ[p] = m Ⓑ[p ⊕ 0].
Proof. intros. rewrite N.add_0_r. symmetry. apply getmem_mod_l. Qed.

Lemma scan_byte_plus: forall (m:memory) p k, m Ⓑ[p + k] = m Ⓑ[p ⊕ k].
Proof. intros. symmetry. apply getmem_mod_l. Qed.

Lemma scan_addr_succ: forall p k, (p ⊕ k) ⊕ 1 = p ⊕ (k+1).
Proof. intros. rewrite N.add_mod_idemp_l by discriminate. f_equal. lia. Qed.

(* s ⊕ i = s ⊕ n with i, n below 2^64 means i = n *)
Lemma scan_addr_inj: forall s i n, i < 2^64 -> n < 2^64 -> s ⊕ i = s ⊕ n -> i = n.
Proof.
  intros s i n I N E.
  pose proof (N.div_mod (s+i) (2^64) ltac:(discriminate)) as D1.
  pose proof (N.div_mod (s+n) (2^64) ltac:(discriminate)) as D2.
  change ((s + i) mod 2^64 = (s + n) mod 2^64) in E. rewrite E in D1.
  change (2^64) with 18446744073709551616 in *. lia.
Qed.

Lemma scan_addr1: forall s k, 1 + s ⊕ k = s ⊕ (k+1).
Proof. intros. rewrite ?N.add_mod_idemp_r, ?N.add_mod_idemp_l by discriminate. f_equal. lia. Qed.

Lemma scan_b1: forall (m:memory) s k, m Ⓑ[1 + s + k] = m Ⓑ[s + (k+1)].
Proof. intros. f_equal. lia. Qed.

Lemma scan_xor: forall (m:memory) s k, m Ⓑ[s ⊕ k] = m Ⓑ[s + k].
Proof. intros. apply getmem_mod_l. Qed.

Lemma scan_add0: forall s, s < 2^64 -> s = s ⊕ 0.
Proof. intros. rewrite N.add_0_r, N.mod_small; trivial. Qed.

(* decode branch-condition hypotheses *)
Ltac scan_bc := repeat match goal with
  | H: (_ =? _) = true |- _ => apply N.eqb_eq in H
  | H: (_ =? _) = false |- _ => apply N.eqb_neq in H
  | H: (_ <? _) = true |- _ => apply N.ltb_lt in H
  | H: (_ <? _) = false |- _ => apply N.ltb_ge in H
  end; rewrite ?scan_b1, ?scan_xor, ?N.add_0_r in *.

Lemma scan_inc: forall s k, 1 ⊕ (s ⊕ k) = s ⊕ (k+1).
Proof. intros. rewrite N.add_mod_idemp_r by discriminate. f_equal. lia. Qed.

Lemma scan_sub1: forall s n, 0 < n -> msub 64 (s ⊕ n) 1 = s ⊕ (n-1).
Proof.
  intros. rewrite msub_mod_l by reflexivity. replace (s+n) with (s+(n-1)+1) by lia.
  apply add_msub_r.
Qed.

Lemma scan_mod32_8: forall x, x mod 2^32 mod 2^8 = x mod 2^8.
Proof.
  intros. change (2^32) with (2^8*2^24). rewrite N.mod_mul_r by discriminate.
  rewrite N.mul_comm, N.Div0.mod_add. apply N.Div0.mod_mod.
Qed.

Lemma scan_lt_ne: forall k n, k <= n -> k <> n -> k < n.
Proof. lia. Qed.

(* rewrite every register/memory equation of the current store everywhere, then drop it *)
Ltac scan_subst := repeat match goal with
  | H: ?st _ = _ |- _ => match type of st with store => try rewrite H in *; clear H end
  end.

Ltac scan_refl := repeat (split; [solve [reflexivity|assumption]|]).

Lemma scan_msub1: forall n, 0 < n -> n < 2^64 -> msub 64 n 1 = n - 1.
Proof. intros. replace n with ((n-1)+1) at 1 by lia. rewrite add_msub_r. apply N.mod_small. lia. Qed.

Ltac scan_next := first [apply scan_inc | apply scan_addr1].
