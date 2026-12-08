From Stdlib Require Import NArith Lia.
Require Import Picinae_armv7.
Import ARM7Notations.
Open Scope N.

Definition waddr (s i : N) : N := s ⊕ 4*i.

Definition wprefix (m : memory) (s c k : N) : Prop :=
  forall i, i < k -> m Ⓓ[waddr s i] <> c.

Lemma wprefix_succ (m : memory) (s c k : N) :
  wprefix m s c k -> m Ⓓ[waddr s k] <> c -> wprefix m s c (k+1).
Proof.
  intros HP HC i HI. destruct (N.eq_dec i k) as [E|E].
  - subst i. exact HC.
  - apply HP. lia.
Qed.

Lemma waddr_msub (s k : N) (HS : s < 2^32) :
  waddr s k ⊖ s = (4*k) mod 2^32.
Proof.
  unfold waddr, msub. rewrite (N.mod_small s (2^32) HS).
  rewrite N.Div0.add_mod_idemp_l.
  replace (s+4*k+(2^32-s)) with (4*k+2^32) by lia.
  rewrite N.Div0.add_mod, N.Div0.mod_same, N.add_0_r, N.Div0.mod_mod.
  reflexivity.
Qed.

Lemma wcslen_ashiftr_bounded (s k : N)
  (HS : s < 2^32) (HK : 4*k < 2^31) :
  ashiftr 32 (waddr s k ⊖ s) 2 = k.
Proof.
  rewrite waddr_msub by exact HS.
  rewrite N.mod_small by lia.
  rewrite ashiftr_nonneg by (rewrite N.mod_small by lia; exact HK).
  rewrite N.mod_small by lia. rewrite N.shiftr_div_pow2.
  change (2^2) with 4. replace (4*k) with (k*4) by lia.
  apply N.div_mul. discriminate.
Qed.
