From Stdlib Require Import NArith Lia.
Open Scope N.

Definition lowbitn (n x : N) : N := N.land x (N.lnot (N.pred x) n).

Fixpoint revn (n : nat) (x : N) : N :=
  match n with
  | O => 0
  | S k => revn k (N.div2 x) + N.b2n (N.odd x) * 2 ^ N.of_nat k
  end.

Lemma pow2_pred (n : N) (HN : 0 < n) : 2^n = 2 * 2^(n-1).
Proof.
  replace n with (N.succ (n-1)) at 1 by lia.
  apply N.pow_succ_r. lia.
Qed.

Lemma lnot_even_rec (n y : N) (HN : 0 < n) (HY : 2*y < 2^n) :
  N.lnot (2*y) n = 2 * N.lnot y (n-1) + 1.
Proof.
  destruct y as [|y].
  - change (N.lnot 0 n = 2 * N.lnot 0 (n-1) + 1).
    rewrite !N.lnot_0_l, !N.ones_equiv, (pow2_pred n HN). lia.
  - assert (HY0 : 0 < N.pos y) by lia.
    assert (HYL : N.pos y < 2^(n-1)).
    { rewrite (pow2_pred n HN) in HY. lia. }
    assert (HL1 : N.log2 (2*N.pos y) < n).
    { apply N.log2_lt_pow2; lia. }
    assert (HL2 : N.log2 (N.pos y) < n-1).
    { apply N.log2_lt_pow2; lia. }
    rewrite !N.lnot_sub_low by assumption.
    rewrite !N.ones_equiv, (pow2_pred n HN). lia.
Qed.

Lemma lnot_odd_rec (n y : N) (HN : 0 < n) (HY : 2*y+1 < 2^n) :
  N.lnot (2*y+1) n = 2 * N.lnot y (n-1).
Proof.
  destruct y as [|y].
  - change (N.lnot 1 n = 2 * N.lnot 0 (n-1)).
    assert (HL : N.lnot 1 n = N.ones n - 1).
    { apply N.lnot_sub_low. rewrite N.log2_1. exact HN. }
    rewrite HL.
    change (N.ones n - 1 = 2 * N.ones (n-1)).
    rewrite !N.ones_equiv.
    rewrite (pow2_pred n HN). lia.
  - assert (HY0 : 0 < N.pos y) by lia.
    assert (HYL : N.pos y < 2^(n-1)).
    { rewrite (pow2_pred n HN) in HY. lia. }
    assert (HL1 : N.log2 (2*N.pos y+1) < n).
    { apply N.log2_lt_pow2; lia. }
    assert (HL2 : N.log2 (N.pos y) < n-1).
    { apply N.log2_lt_pow2; lia. }
    rewrite !N.lnot_sub_low by assumption.
    rewrite !N.ones_equiv, (pow2_pred n HN). lia.
Qed.

Lemma lowbitn_odd (n y : N) (HN : 0 < n) (HY : 2*y+1 < 2^n) :
  lowbitn n (2*y+1) = 1.
Proof.
  unfold lowbitn.
  replace (N.pred (2*y+1)) with (2*y) by lia.
  assert (HY' : 2*y < 2^n) by lia.
  rewrite (lnot_even_rec n y HN HY').
  rewrite N.land_odd_odd.
  assert (HZ : N.land y (N.lnot y (n-1)) = 0).
  { destruct y as [|y]. reflexivity.
    apply N.land_lnot_diag_low.
    apply N.log2_lt_pow2; [lia|].
    rewrite (pow2_pred n HN) in HY. lia. }
  rewrite HZ. reflexivity.
Qed.

Lemma lowbitn_even (n y : N) (HY0 : 0 < y) (HY : 2*y < 2^n) :
  lowbitn n (2*y) = 2 * lowbitn (n-1) y.
Proof.
  assert (HN : 0 < n).
  { destruct n as [|n]; [|lia]. rewrite N.pow_0_r in HY. lia. }
  unfold lowbitn.
  replace (N.pred (2*y)) with (2*N.pred y+1) by lia.
  assert (HY' : 2*N.pred y+1 < 2^n) by lia.
  rewrite (lnot_odd_rec n (N.pred y) HN HY').
  rewrite N.land_even_even. reflexivity.
Qed.

Lemma revn_bound (n : nat) (x : N) :
  x < 2 ^ N.of_nat n -> revn n x < 2 ^ N.of_nat n.
Proof.
  revert x. induction n as [|n IH]; intros x HX.
  - change (x < 1) in HX. cbn [revn]. change (0 < 1). lia.
  - rewrite Nat2N.inj_succ in HX |- *. cbn [revn].
    destruct (N.odd x); cbn [N.b2n];
      rewrite ?N.mul_1_l, ?N.mul_0_l, ?N.add_0_r.
    + assert (revn n (N.div2 x) < 2 ^ N.of_nat n).
      { apply IH. rewrite N.div2_div.
        apply N.div_lt_upper_bound; [discriminate|].
        rewrite N.pow_succ_r in HX by lia. exact HX. }
      rewrite N.pow_succ_r by lia. lia.
    + apply N.lt_le_trans with (2 ^ N.of_nat n).
      * apply IH. rewrite N.div2_div.
        apply N.div_lt_upper_bound; [discriminate|].
        rewrite N.pow_succ_r in HX by lia. exact HX.
      * rewrite N.pow_succ_r by lia. lia.
Qed.

Lemma lowbitn_pos (n : nat) (x : N) :
  0 < x -> x < 2 ^ N.of_nat n -> 0 < lowbitn (N.of_nat n) x.
Proof.
  revert x. induction n as [|n IH]; intros x HX0 HX.
  - change (x < 1) in HX. lia.
  - rewrite Nat2N.inj_succ in HX |- *.
    destruct (N.odd x) eqn:HO;
      pose proof (N.div2_odd x) as HD; rewrite HO in HD; cbn [N.b2n] in HD.
    + assert (HX' : 2*N.div2 x+1 < 2^N.succ(N.of_nat n)).
      { rewrite <- HD. exact HX. }
      rewrite HD. rewrite (lowbitn_odd (N.succ(N.of_nat n)) (N.div2 x) ltac:(lia) HX'). lia.
    + rewrite N.add_0_r in HD.
      assert (HY0 : 0 < N.div2 x) by lia.
      assert (HY : 2*N.div2 x < 2^N.succ(N.of_nat n)).
      { rewrite <- HD. exact HX. }
      rewrite HD. rewrite (lowbitn_even (N.succ(N.of_nat n)) (N.div2 x) HY0 HY).
      replace (N.succ(N.of_nat n)-1) with (N.of_nat n) by lia.
      assert (0 < lowbitn (N.of_nat n) (N.div2 x)).
      { apply IH; [exact HY0|]. rewrite N.pow_succ_r in HX by lia. lia. }
      lia.
Qed.

Lemma revn_lowbit_log2 (n : nat) (x : N) :
  0 < x -> x < 2 ^ N.of_nat n ->
  N.log2 (revn n x) + N.log2 (lowbitn (N.of_nat n) x) = N.of_nat n - 1.
Proof.
  revert x. induction n as [|n IH]; intros x HX0 HX.
  - change (x < 1) in HX. lia.
  - rewrite Nat2N.inj_succ in HX |- *. cbn [revn].
    destruct (N.odd x) eqn:HO;
      pose proof (N.div2_odd x) as HD; rewrite HO in HD; cbn [N.b2n] in HD.
    + assert (HX' : 2*N.div2 x+1 < 2^N.succ(N.of_nat n)).
      { rewrite <- HD. exact HX. }
      rewrite HD. rewrite N.div2_odd'.
      rewrite (lowbitn_odd (N.succ(N.of_nat n)) (N.div2 x) ltac:(lia) HX').
      rewrite N.log2_1, N.add_0_r, N.mul_1_l.
      replace (revn n (N.div2 x) + 2 ^ N.of_nat n)
        with (2 ^ N.of_nat n + revn n (N.div2 x)) by lia.
      replace (N.succ(N.of_nat n)-1) with (N.of_nat n) by lia.
      apply (N.log2_unique' _ _ (revn n (N.div2 x))).
      * lia.
      * split; [lia|]. apply revn_bound. rewrite N.pow_succ_r in HX by lia. lia.
      * reflexivity.
    + rewrite N.add_0_r in HD.
      assert (HY0 : 0 < N.div2 x) by lia.
      assert (HY : 2*N.div2 x < 2^N.succ(N.of_nat n)).
      { rewrite <- HD. exact HX. }
      rewrite HD. rewrite N.div2_even, N.mul_0_l, N.add_0_r.
      rewrite (lowbitn_even (N.succ(N.of_nat n)) (N.div2 x) HY0 HY).
      replace (N.succ(N.of_nat n)-1) with (N.of_nat n) by lia.
      assert (HL : 0 < lowbitn (N.of_nat n) (N.div2 x)).
      { apply lowbitn_pos; [exact HY0|]. rewrite N.pow_succ_r in HX by lia. lia. }
      rewrite N.log2_double by exact HL.
      assert (HI := IH (N.div2 x)).
      rewrite N.pow_succ_r in HX by lia.
      assert (HY' : N.div2 x < 2 ^ N.of_nat n).
      { rewrite N.div2_div. apply N.div_lt_upper_bound; [discriminate|exact HX]. }
      specialize (HI HY0 HY').
      assert (HN : 0 < N.of_nat n).
      { destruct n as [|n]. cbn in HX. lia. rewrite Nat2N.inj_succ. lia. }
      rewrite <- N.add_1_r. lia.
Qed.

Lemma lowbitn_neg (n x : N) (HX0 : 0 < x) (HX : x < 2^n) :
  lowbitn n x = N.land x (2^n-x).
Proof.
  unfold lowbitn.
  assert (HL : N.log2 (N.pred x) < n).
  { apply N.le_lt_trans with (N.log2 x).
    - apply N.log2_le_mono. lia.
    - apply N.log2_lt_pow2; assumption. }
  rewrite N.lnot_sub_low by exact HL.
  rewrite N.ones_equiv. f_equal. lia.
Qed.

Lemma revn_pos (n : nat) (x : N) :
  0 < x -> x < 2 ^ N.of_nat n -> 0 < revn n x.
Proof.
  revert x. induction n as [|n IH]; intros x HX0 HX.
  - change (x < 1) in HX. lia.
  - rewrite Nat2N.inj_succ in HX. cbn [revn].
    destruct (N.odd x) eqn:HO;
      pose proof (N.div2_odd x) as HD; rewrite HO in HD;
      cbn [N.b2n] in HD.
    + assert (HX' : 2*N.div2 x+1 < 2^N.succ(N.of_nat n)).
      { rewrite <- HD. exact HX. }
      rewrite HD, N.div2_odd'. cbn [N.b2n]. rewrite N.mul_1_l.
      assert (HP : 2^N.of_nat n <> 0) by (apply N.pow_nonzero; discriminate). lia.
    + rewrite N.add_0_r in HD.
      assert (HY0 : 0 < N.div2 x) by lia.
      rewrite HD, N.div2_even. cbn [N.b2n]. rewrite N.mul_0_l, N.add_0_r.
      apply IH; [exact HY0|]. rewrite N.pow_succ_r in HX by lia.
      rewrite N.div2_div. apply N.div_lt_upper_bound; [discriminate|exact HX].
Qed.

Lemma lor_even_one (a : N) : N.lor (2*a) 1 = 2*a+1.
Proof. destruct a as [|[a|a|]]; reflexivity. Qed.

Lemma lor_even_bit (a b : N) (HB : b < 2) : N.lor (2*a) b = 2*a+b.
Proof.
  destruct b as [|[b|b|]]; try lia.
  - rewrite N.lor_0_r, N.add_0_r. reflexivity.
  - apply lor_even_one.
Qed.

Fixpoint revloop (n : nat) (x acc : N) : N :=
  match n with
  | O => acc
  | S k => revloop k (N.div2 x) (N.lor (2*acc) (N.b2n (N.odd x)))
  end.

Lemma revloop_revn (n : nat) (x acc : N) :
  revloop n x acc = acc * 2^N.of_nat n + revn n x.
Proof.
  revert x acc. induction n as [|n IH]; intros x acc.
  - cbn [revloop revn]. rewrite N.mul_1_r, N.add_0_r. reflexivity.
  - rewrite Nat2N.inj_succ. cbn [revloop revn]. rewrite IH.
    assert (HB : N.b2n (N.odd x) < 2) by (destruct (N.odd x); cbn; lia).
    rewrite lor_even_bit by exact HB.
    rewrite N.pow_succ_r by lia. nia.
Qed.

Lemma revloop_zero (n : nat) (x : N) : revloop n x 0 = revn n x.
Proof. rewrite revloop_revn. cbn. reflexivity. Qed.

Definition lowbit32 (x : N) : N := N.land x (2^32-x).

Theorem ffs_revn_size (x : N) (HX0 : 0 < x) (HX : x < 2^32) :
  33 - N.size (revn 32 x) = N.size (lowbit32 x).
Proof.
  assert (HR : 0 < revn 32 x) by (apply revn_pos; assumption).
  assert (HL : 0 < lowbitn 32 x) by
    (pose proof (lowbitn_pos 32 x HX0 ltac:(exact HX)); exact H).
  pose proof (revn_lowbit_log2 32 x HX0 ltac:(exact HX)) as H.
  change (N.log2 (revn 32 x) + N.log2 (lowbitn 32 x) = 31) in H.
  rewrite N.size_log2 by lia.
  unfold lowbit32. rewrite <- lowbitn_neg by assumption.
  rewrite N.size_log2 by lia. lia.
Qed.

Lemma b2n_odd (x : N) : N.b2n (N.odd x) = x mod 2.
Proof. rewrite <- N.bit0_odd. apply N.bit0_mod. Qed.

Lemma shiftl_one (x : N) : N.shiftl x 1 = 2*x.
Proof. rewrite N.shiftl_mul_pow2. change (2^1) with 2. lia. Qed.

Lemma mod2_succ_div (n x : N) :
  (x mod 2^(N.succ n)) / 2 = (x / 2) mod 2^n.
Proof.
  rewrite N.pow_succ_r by lia. rewrite N.Div0.mod_mul_r.
  rewrite <- N.bit0_mod. apply N.add_b2n_double_div2.
Qed.

Lemma mod2_succ_odd (n x : N) :
  N.b2n (N.odd (x mod 2^(N.succ n))) = N.b2n (N.odd x).
Proof.
  rewrite <- !N.bit0_odd. f_equal.
  rewrite N.pow_succ_r by lia. rewrite N.Div0.mod_mul_r.
  rewrite <- N.bit0_mod. apply N.add_b2n_double_bit0.
Qed.

Lemma mod2_succ_div2 (n x : N) :
  N.div2 (x mod 2^(N.succ n)) = N.div2 x mod 2^n.
Proof. rewrite !N.div2_div. apply mod2_succ_div. Qed.

Lemma div2_shiftr (m : nat) (x : N) :
  N.shiftr (N.div2 x) (N.of_nat m) = N.shiftr x (N.of_nat (S m)).
Proof.
  rewrite N.div2_spec, N.shiftr_shiftr, Nat2N.inj_succ. f_equal. lia.
Qed.

Lemma revn_append (m n : nat) (x : N) :
  revn (m+n) x = revn n (N.shiftr x (N.of_nat m)) +
    N.shiftl (revn m (x mod 2^N.of_nat m)) (N.of_nat n).
Proof.
  revert n x. induction m as [|m IH]; intros n x.
  - cbn [revn]. rewrite N.shiftr_0_r, N.shiftl_0_l, N.add_0_r. reflexivity.
  - replace ((S m+n)%nat) with (S (m+n)) by lia.
    cbn [revn]. rewrite IH.
    rewrite div2_shiftr.
    rewrite (Nat2N.inj_succ m).
    rewrite mod2_succ_div2, mod2_succ_odd.
    rewrite !N.shiftl_mul_pow2, Nat2N.inj_add, N.pow_add_r. nia.
Qed.

Lemma lor_disjoint (a b : N) (H : N.land a b = 0) : N.lor a b = a+b.
Proof. rewrite <- N.lxor_lor by exact H. symmetry. apply N.add_nocarry_lxor. exact H. Qed.

Fixpoint revloopE (n : nat) (x acc : N) : N :=
  match n with
  | O => acc
  | S k => revloopE k (N.shiftr x 1)
      (N.lor (N.shiftl acc 1) (x mod 2))
  end.

Lemma revloopE_revloop (n : nat) (x acc : N) :
  revloopE n x acc = revloop n x acc.
Proof.
  revert x acc. induction n as [|n IH]; intros x acc.
  - reflexivity.
  - cbn [revloopE revloop]. rewrite IH, N.div2_spec, b2n_odd, shiftl_one.
    reflexivity.
Qed.

Definition rev8pre (x : N) : N :=
  revloopE 5 (N.shiftr x 2)
    (N.lor (N.shiftl x 1) (N.shiftr x 1 mod 2)).

Definition rev8e (x : N) : N :=
  N.lor (N.shiftl (rev8pre x) 1) (N.shiftr x 7 mod 2).

Definition rev8m (x : N) : N :=
  N.lor (N.shiftl (rev8pre x) 1 mod 2^8) (N.shiftr x 7 mod 2).

Lemma rev8e_expand (x : N) : rev8e x = x * 2^7 + revn 7 (N.shiftr x 1).
Proof.
  change (rev8e x) with (revloopE 7 (N.shiftr x 1) x).
  rewrite revloopE_revloop, revloop_revn. reflexivity.
Qed.

Lemma lor_mod_byte (a b : N) (HB : b < 2^8) :
  N.lor (a mod 2^8) b = N.lor a b mod 2^8.
Proof.
  symmetry. rewrite <- !N.land_ones.
  rewrite !N.land_lor_distr_l.
  rewrite !N.land_ones, (N.mod_small b (2^8) HB). reflexivity.
Qed.

Lemma rev8m_mod (x : N) : rev8m x = rev8e x mod 2^8.
Proof.
  unfold rev8m, rev8e. apply lor_mod_byte.
  assert (N.shiftr x 7 mod 2 < 2) by (apply N.mod_lt; lia). lia.
Qed.

Lemma revn_lt (n : nat) (x : N) : revn n x < 2^N.of_nat n.
Proof.
  revert x. induction n as [|n IH]; intros x.
  - cbn [revn]. change (0 < 1). lia.
  - change (revn n (N.div2 x) + N.b2n (N.odd x) * 2^N.of_nat n
      < 2^N.of_nat (S n)).
    rewrite Nat2N.inj_succ, N.pow_succ_r by lia. specialize (IH (N.div2 x)).
    destruct (N.odd x); cbn [N.b2n].
    + rewrite N.mul_1_l. lia.
    + rewrite N.mul_0_l, N.add_0_r. lia.
Qed.

Lemma rev8e_mod (x : N) : rev8e x mod 2^8 = revn 8 x.
Proof.
  assert (Hmul : x * 2^7 mod 2^8 = N.b2n (N.odd x) * 2^7 mod 2^8).
  { change (2^7) with 128. change (2^8) with (2*128).
    rewrite !N.Div0.mul_mod_distr_r.
    rewrite (N.mod_small (N.b2n (N.odd x)) 2)
      by (pose proof (N.b2n_le_1 (N.odd x)); lia).
    rewrite b2n_odd. reflexivity. }
  rewrite rev8e_expand.
  rewrite <- (N.mod_small (revn 8 x) (2^8) (revn_lt 8 x)).
  change (revn 8 x) with (revn 7 (N.div2 x) + N.b2n (N.odd x) * 2^7).
  rewrite N.div2_spec.
  rewrite (N.Div0.add_mod (x*2^7) (revn 7 (N.shiftr x 1)) (2^8)).
  rewrite (N.Div0.add_mod (revn 7 (N.shiftr x 1))
    (N.b2n (N.odd x) * 2^7) (2^8)).
  rewrite Hmul.
  rewrite (N.add_comm (revn 7 (N.shiftr x 1) mod 2^8)
    (N.b2n (N.odd x) * 2^7 mod 2^8)). reflexivity.
Qed.

Lemma rev8m_eq (x : N) : rev8m x = revn 8 x.
Proof. rewrite rev8m_mod. apply rev8e_mod. Qed.

Lemma revn_low (n : nat) (x : N) : revn n (x mod 2^N.of_nat n) = revn n x.
Proof.
  pose proof (revn_append n 0 x) as H. replace (n+0)%nat with n in H by lia.
  cbn [revn] in H. change (N.of_nat 0) with 0 in H.
  rewrite N.shiftl_0_r, N.add_0_l in H. symmetry. exact H.
Qed.

Lemma rev8e_shift (x : N) :
  (N.shiftl (rev8e x) 24) mod 2^32 = N.shiftl (revn 8 x) 24.
Proof.
  rewrite !N.shiftl_mul_pow2. change (2^32) with (2^8*2^24).
  rewrite N.Div0.mul_mod_distr_r, rev8e_mod. reflexivity.
Qed.

Definition rbit32e (x : N) : N :=
  N.lor (N.lor (N.lor
    (N.shiftl (rev8e x) 24 mod 2^32)
    (N.shiftl (rev8m (N.shiftr x 8)) 16))
    (N.shiftl (rev8m (N.shiftr x 16)) 8))
    (rev8m (N.shiftr x 24)).

Lemma revn32_sum (x : N) :
  revn 32 x = revn 8 (N.shiftr x 24) +
    (N.shiftl (revn 8 (N.shiftr x 16)) 8 +
    (N.shiftl (revn 8 (N.shiftr x 8)) 16 +
     N.shiftl (revn 8 x) 24)).
Proof.
  pose proof (revn_append 8 24 x) as H32.
  change (revn 32 x = revn 24 (N.shiftr x 8) +
    N.shiftl (revn 8 (x mod 2^8)) 24) in H32.
  rewrite H32.
  pose proof (revn_append 8 16 (N.shiftr x 8)) as H24.
  change (revn 24 (N.shiftr x 8) = revn 16 (N.shiftr (N.shiftr x 8) 8) +
    N.shiftl (revn 8 (N.shiftr x 8 mod 2^8)) 16) in H24.
  rewrite H24, N.shiftr_shiftr. change (8+8) with 16.
  pose proof (revn_append 8 8 (N.shiftr x 16)) as H16.
  change (revn 16 (N.shiftr x 16) = revn 8 (N.shiftr (N.shiftr x 16) 8) +
    N.shiftl (revn 8 (N.shiftr x 16 mod 2^8)) 8) in H16.
  rewrite H16, N.shiftr_shiftr. change (16+8) with 24.
  rewrite !revn_low. nia.
Qed.

Lemma testbit_high_small (x n k : N) (HX : x < 2^n) (HK : n <= k) :
  N.testbit x k = false.
Proof.
  assert (HXK : x < 2^k).
  { apply N.lt_le_trans with (2^n); [exact HX|].
    apply N.pow_le_mono_r; lia. }
  apply N.testbit_false. rewrite (N.div_small x (2^k) HXK).
  apply N.mod_0_l. lia.
Qed.

Lemma land_high_low (a b n : N) (HB : b < 2^n) :
  N.land (N.shiftl a n) b = 0.
Proof.
  apply N.bits_inj. intro k. rewrite N.land_spec, N.bits_0.
  destruct (N.lt_ge_cases k n) as [HK|HK].
  - rewrite N.shiftl_spec_low by exact HK. reflexivity.
  - rewrite (testbit_high_small b n k HB HK). apply Bool.andb_false_r.
Qed.

Lemma lor_high_low (a b n : N) (HB : b < 2^n) :
  N.lor (N.shiftl a n) b = N.shiftl a n + b.
Proof. apply lor_disjoint. apply land_high_low. exact HB. Qed.

Theorem rbit32e_eq (x : N) : rbit32e x = revn 32 x.
Proof.
  unfold rbit32e. rewrite rev8e_shift, !rev8m_eq.
  rewrite <- !N.lor_assoc.
  set (a := revn 8 x). set (b := revn 8 (N.shiftr x 8)).
  set (c := revn 8 (N.shiftr x 16)). set (d := revn 8 (N.shiftr x 24)).
  assert (HA : a < 2^8) by (unfold a; apply revn_lt).
  assert (HB : b < 2^8) by (unfold b; apply revn_lt).
  assert (HC : c < 2^8) by (unfold c; apply revn_lt).
  assert (HD : d < 2^8) by (unfold d; apply revn_lt).
  assert (HCD : N.shiftl c 8 + d < 2^16).
  { rewrite N.shiftl_mul_pow2. change (2^8) with 256.
    change (2^16) with 65536. nia. }
  assert (HBCD : N.shiftl b 16 + (N.shiftl c 8 + d) < 2^24).
  { rewrite N.shiftl_mul_pow2. change (2^16) with 65536.
    change (2^24) with 16777216. nia. }
  rewrite (lor_high_low c d 8 HD).
  rewrite (lor_high_low b (N.shiftl c 8 + d) 16 HCD).
  rewrite (lor_high_low a (N.shiftl b 16 + (N.shiftl c 8 + d)) 24 HBCD).
  rewrite revn32_sum. unfold a, b, c, d. nia.
Qed.

Opaque revn lowbitn lowbit32.
