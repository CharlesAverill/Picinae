(* GrokLanes: byte-lane view of wide bit-vectors (N), for NEON register values.
   lane8 v k is byte k of v.  Rewriting lemmas push lane8 through lor, land,
   constant byte-aligned shifts and byte-aligned truncation; lane8_ext proves
   equality of two values from equality of their bytes.
   Model:   Written by Grok Bot (agent coqettu) and machine-checked by Rocq. *)
From Stdlib Require Import Utf8 NArith Lia Bool.
Open Scope N.

Definition lane8 (v k:N) := N.land (N.shiftr v (8*k)) 255.

Lemma lane8_testbit: ∀ v k t, N.testbit (lane8 v k) t = (t <? 8) && N.testbit v (8*k + t).
Proof.
  intros. unfold lane8. rewrite N.land_spec, N.shiftr_spec'.
  change 255 with (N.ones 8). destruct (N.ltb_spec t 8).
  - rewrite N.ones_spec_low by lia. rewrite andb_true_r, N.add_comm. reflexivity.
  - rewrite N.ones_spec_high by lia. rewrite andb_false_r. reflexivity.
Qed.

Lemma lane8_lt: ∀ v k, lane8 v k < 256.
Proof. intros. unfold lane8. change 255 with (N.ones 8). rewrite N.land_ones.
  apply N.mod_lt. discriminate. Qed.

Lemma lane8_lor: ∀ x y k, lane8 (N.lor x y) k = N.lor (lane8 x k) (lane8 y k).
Proof. intros. apply N.bits_inj; intro t. rewrite N.lor_spec, !lane8_testbit, N.lor_spec.
  destruct (t <? 8); reflexivity. Qed.

Lemma lane8_land: ∀ x y k, lane8 (N.land x y) k = N.land (lane8 x k) (lane8 y k).
Proof. intros. apply N.bits_inj; intro t. rewrite N.land_spec, !lane8_testbit, N.land_spec.
  destruct (t <? 8); reflexivity. Qed.

Lemma lane8_shiftl: ∀ x s k, s mod 8 = 0 ->
  lane8 (N.shiftl x s) k = if s / 8 <=? k then lane8 x (k - s / 8) else 0.
Proof.
  intros x s k H. assert (S: s = 8 * (s / 8)) by (rewrite (N.div_mod s 8) at 1 by discriminate; lia).
  apply N.bits_inj; intro t. rewrite lane8_testbit.
  remember (s / 8) as q eqn:Q. clear Q. subst s.
  destruct (N.leb_spec q k).
  - rewrite lane8_testbit. destruct (N.ltb_spec t 8); [|reflexivity]. cbn [andb].
    rewrite N.shiftl_spec_high' by lia. f_equal. lia.
  - rewrite N.bits_0. destruct (N.ltb_spec t 8); [|reflexivity]. cbn [andb].
    apply N.shiftl_spec_low. lia.
Qed.

Lemma lane8_shiftr: ∀ x s k, s mod 8 = 0 -> lane8 (N.shiftr x s) k = lane8 x (k + s / 8).
Proof.
  intros x s k H. assert (S: s = 8 * (s / 8)) by (rewrite (N.div_mod s 8) at 1 by discriminate; lia).
  remember (s / 8) as q eqn:Q. clear Q. subst s.
  apply N.bits_inj; intro t. rewrite !lane8_testbit, N.shiftr_spec'. f_equal. f_equal. lia.
Qed.

Lemma lane8_mod: ∀ x w k, w mod 8 = 0 ->
  lane8 (x mod 2^w) k = if k <? w / 8 then lane8 x k else 0.
Proof.
  intros x w k H. assert (S: w = 8 * (w / 8)) by (rewrite (N.div_mod w 8) at 1 by discriminate; lia).
  remember (w / 8) as q eqn:Q. clear Q. subst w.
  apply N.bits_inj; intro t. rewrite lane8_testbit, <- N.land_ones, N.land_spec.
  destruct (N.ltb_spec k q).
  - rewrite lane8_testbit. destruct (N.ltb_spec t 8); [|reflexivity]. cbn [andb].
    rewrite N.ones_spec_low by lia. apply andb_true_r.
  - rewrite N.bits_0. destruct (N.ltb_spec t 8); [|reflexivity]. cbn [andb].
    rewrite N.ones_spec_high by lia. apply andb_false_r.
Qed.

Lemma lane8_small: ∀ x k, x < 256 -> lane8 x k = if k =? 0 then x else 0.
Proof.
  intros x k X. apply N.bits_inj; intro t. rewrite lane8_testbit.
  assert (XB: ∀ u, 8 <= u -> N.testbit x u = false).
  { intros u U. destruct (N.eq_dec x 0) as [->|NZ]. apply N.bits_0.
    apply N.bits_above_log2. apply N.lt_le_trans with 8; [|exact U].
    apply N.log2_lt_pow2; [lia | exact X]. }
  destruct (N.eqb_spec k 0) as [->|K].
  - rewrite N.mul_0_r, N.add_0_l. destruct (N.ltb_spec t 8). reflexivity. rewrite XB by lia. reflexivity.
  - rewrite N.bits_0. destruct (N.ltb_spec t 8); [|reflexivity]. cbn [andb]. apply XB. lia.
Qed.

Lemma lane8_ext: ∀ v w n, v < 2^(8*n) -> w < 2^(8*n) -> (∀ k, k < n -> lane8 v k = lane8 w k) -> v = w.
Proof.
  intros v w n V W E. apply N.bits_inj; intro t.
  destruct (N.ltb_spec t (8*n)).
  - specialize (E (t / 8) ltac:(apply N.div_lt_upper_bound; lia)).
    assert (B := f_equal (fun z => N.testbit z (t mod 8)) E). simpl in B.
    rewrite !lane8_testbit in B.
    assert (T: 8 * (t / 8) + t mod 8 = t) by (symmetry; apply N.div_mod; discriminate).
    rewrite T in B. assert (t mod 8 < 8) by (apply N.mod_lt; discriminate).
    destruct (N.ltb_spec (t mod 8) 8); [exact B|lia].
  - assert (HB: ∀ x, x < 2^(8*n) -> N.testbit x t = false).
    { intros x X. destruct (N.eq_dec x 0) as [->|NZ]. apply N.bits_0.
      apply N.bits_above_log2. apply N.lt_le_trans with (8*n); [|lia].
      apply N.log2_lt_pow2; lia. }
    rewrite !HB by assumption. reflexivity.
Qed.

