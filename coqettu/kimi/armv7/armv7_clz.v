From Stdlib Require Import NArith Lia.
Open Scope N.

Definition clz_lsr5 (x : N) : N := N.shiftr (32-N.size x) 5.

Lemma clz_lsr5_spec (x : N) (HX : x < 2^32) :
  clz_lsr5 x = if x =? 0 then 1 else 0.
Proof.
  destruct (x =? 0) eqn:HZ.
  - apply N.eqb_eq in HZ. subst x. reflexivity.
  - apply N.eqb_neq in HZ. assert (HX0 : 0 < x) by lia.
    assert (HS0 : 0 < N.size x).
    { rewrite N.size_log2 by lia. lia. }
    assert (HS : N.size x <= 32).
    { rewrite N.size_log2 by lia.
      assert (N.log2 x < 32) by (apply N.log2_lt_pow2; lia). lia. }
    unfold clz_lsr5. rewrite N.shiftr_div_pow2.
    change (2^5) with 32. rewrite N.div_small by lia. reflexivity.
Qed.
