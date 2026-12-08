(* twoway_strstr -- l | 63 >= l (memchr's look-ahead).  Written by Claude Opus 5.5
   (claude-opus-5-5) and checked by Rocq. *)
Require Import Picinae_amd64.
Import X64Notations.
From Stdlib Require Import NArith Lia.
Open Scope N.

Lemma le_lor63_both: forall d, d <= d .| 63 /\ 63 <= d .| 63.
Proof.
  intro d. change 63 with (N.ones 6).
  assert (E: d .| N.ones 6 = d >> 6 << 6 .| N.ones 6).
  { apply N.bits_inj. intro i. rewrite !N.lor_spec. destruct (N.ltb_spec i 6).
    - rewrite N.ones_spec_low by lia. rewrite !Bool.orb_true_r. reflexivity.
    - rewrite (N.ones_spec_high 6 i) by lia. rewrite N.shiftl_spec_high, N.shiftr_spec by lia.
      replace (i - 6 + 6) with i by lia. reflexivity. }
  rewrite E. rewrite lor_plus.
  - rewrite N.shiftl_mul_pow2, N.shiftr_div_pow2. change (2^6) with 64. change (N.ones 6) with 63.
    assert (D: d = 64 * (d / 64) + d mod 64) by (apply N.div_mod; discriminate).
    assert (M: d mod 64 < 64) by (apply N.mod_lt; discriminate).
    split; lia.
  - apply N.bits_inj. intro i. rewrite N.land_spec, N.bits_0. destruct (N.ltb_spec i 6).
    + rewrite N.shiftl_spec_low by lia. reflexivity.
    + rewrite N.ones_spec_high by lia. apply Bool.andb_false_r.
Qed.

Lemma le_lor63: forall d, d <= d .| 63.
Proof. intro d. apply le_lor63_both. Qed.

Lemma ge63_lor: forall d, 63 <= d .| 63.
Proof. intro d. apply le_lor63_both. Qed.
