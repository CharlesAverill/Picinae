(* basename zero-fill lemmas: reads below the zeroed tail, and reads disjoint
   from the string, see through zf.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith Lia.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokCommon GrokFrame GrokDisj.
From Grok.proofs Require Import dirname_defs dirname_lib basename_defs.
Import ARM8Notations.
Open Scope N.

Lemma zf_byte: ∀ m p top c j, j + N.of_nat c < top + 1 -> p + top < 2^64 ->
  zf m p top c Ⓑ[p + j] = m Ⓑ[p + j].
Proof.
  intros m p top c. induction c as [|c IH]; intros j H PT; [reflexivity|].
  simpl zf. rewrite getmem_setmem_disj by (rewrite ?Nat2N.inj_succ in H; dnl).
  apply IH; [rewrite Nat2N.inj_succ in H; lia | exact PT].
Qed.

Lemma zf_qword: ∀ m p top c a, (a + 8 <= p \/ p + top + 1 <= a) -> a + 8 <= 2^64 -> p + top < 2^64 ->
  zf m p top c Ⓠ[a] = m Ⓠ[a].
Proof.
  intros m p top c. induction c as [|c IH]; intros a H A8 PT; [reflexivity|].
  simpl zf. rewrite getmem_setmem_disj by dnl. apply IH; assumption.
Qed.

Lemma zf_succ: ∀ m p top c i, N.of_nat c + i = top ->
  (zf m p top c) [Ⓑ p + i := 0] = zf m p top (S c).
Proof. intros. simpl zf. replace (top - N.of_nat c) with i by lia. reflexivity. Qed.

Section L.
  Variables (sp mem raddr x29 p k : N).
  Hypotheses (S32: 32 <= sp) (SB: sp < 2^64) (RB: raddr < 2^64) (WB: x29 < 2^64) (PB: p < 2^64)
             (SEP: p + k + 1 <= sp - 32 \/ sp <= p) (PN: p + k < 2^64).
  Lemma bn_x30: ∀ c, bn_Z sp mem raddr x29 p k c Ⓠ[sp ⊖ 24] = raddr.
  Proof. intro c. unfold bn_Z. rewrite zf_qword by (rewrite ?(msub_small 64 _ 24) by dnl; dnl). apply dn_x30; assumption. Qed.
  Lemma bn_x29: ∀ c, bn_Z sp mem raddr x29 p k c Ⓠ[sp ⊖ 32] = x29.
  Proof. intro c. unfold bn_Z. rewrite zf_qword by (rewrite ?(msub_small 64 _ 32) by dnl; dnl). apply dn_x29; assumption. Qed.
  Lemma bn_byte: ∀ c j, j + N.of_nat c < k -> bn_Z sp mem raddr x29 p k c Ⓑ[p + j] = dn_M sp mem raddr x29 p Ⓑ[p + j].
  Proof. intros c j H. unfold bn_Z. apply zf_byte; dnl. Qed.
End L.
