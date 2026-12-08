(* GrokLaneW: w-bit lane view of wide bit-vectors (N), for NEON register values.
   lane w v k = (v >> w*k) mod 2^w.  Rewriting lemmas push lane through lor, land,
   lane-aligned shifts, lane-aligned truncation and if-then-else.
   Model:   Written by Grok Bot (agent coqettu) and machine-checked by Rocq. *)
From Stdlib Require Import Utf8 NArith Lia Bool.
Open Scope N.

Definition lane (w v k:N) := N.shiftr v (w*k) mod 2^w.

Lemma lane_testbit: ∀ w v k t, N.testbit (lane w v k) t = (t <? w) && N.testbit v (w*k + t).
Proof.
  intros. unfold lane. rewrite <- N.land_ones, N.land_spec, N.shiftr_spec'.
  destruct (N.ltb_spec t w).
  - rewrite N.ones_spec_low by lia. rewrite andb_true_r, N.add_comm. reflexivity.
  - rewrite N.ones_spec_high by lia. rewrite andb_false_r. reflexivity.
Qed.

Lemma lane_lt: ∀ w v k, lane w v k < 2^w.
Proof. intros. unfold lane. apply N.mod_lt, N.pow_nonzero. discriminate. Qed.

Lemma lane_lor: ∀ w x y k, lane w (N.lor x y) k = N.lor (lane w x k) (lane w y k).
Proof. intros. apply N.bits_inj; intro t. rewrite N.lor_spec, !lane_testbit, N.lor_spec.
  destruct (t <? w); reflexivity. Qed.

Lemma lane_land: ∀ w x y k, lane w (N.land x y) k = N.land (lane w x k) (lane w y k).
Proof. intros. apply N.bits_inj; intro t. rewrite N.land_spec, !lane_testbit, N.land_spec.
  destruct (t <? w); reflexivity. Qed.

Lemma lane_if: ∀ w (c:bool) x y k, lane w (if c then x else y) k = if c then lane w x k else lane w y k.
Proof. destruct c; reflexivity. Qed.

Lemma lane_0: ∀ w k, lane w 0 k = 0.
Proof. intros. unfold lane. rewrite N.shiftr_0_l. reflexivity. Qed.

Lemma lane_shiftl: ∀ w x s k, 0 < w -> s mod w = 0 ->
  lane w (N.shiftl x s) k = if s / w <=? k then lane w x (k - s / w) else 0.
Proof.
  intros w x s k W H. assert (S: s = w * (s / w)) by (rewrite (N.div_mod s w) at 1 by lia; lia).
  apply N.bits_inj; intro t. rewrite lane_testbit.
  remember (s / w) as q eqn:Q. clear Q. rewrite S.
  destruct (N.leb_spec q k).
  - rewrite lane_testbit. destruct (N.ltb_spec t w); [|reflexivity]. cbn [andb].
    rewrite N.shiftl_spec_high' by nia. f_equal. nia.
  - rewrite N.bits_0. destruct (N.ltb_spec t w); [|reflexivity]. cbn [andb].
    apply N.shiftl_spec_low. nia.
Qed.

Lemma lane_shiftr: ∀ w x s k, 0 < w -> s mod w = 0 -> lane w (N.shiftr x s) k = lane w x (k + s / w).
Proof.
  intros w x s k W H. assert (S: s = w * (s / w)) by (rewrite (N.div_mod s w) at 1 by lia; lia).
  remember (s / w) as q eqn:Q. clear Q. rewrite S.
  apply N.bits_inj; intro t. rewrite !lane_testbit, N.shiftr_spec'. f_equal. f_equal. nia.
Qed.

Lemma lane_mod: ∀ w x m k, 0 < w -> m mod w = 0 ->
  lane w (x mod 2^m) k = if k <? m / w then lane w x k else 0.
Proof.
  intros w x m k W H. assert (S: m = w * (m / w)) by (rewrite (N.div_mod m w) at 1 by lia; lia).
  remember (m / w) as q eqn:Q. clear Q. rewrite S.
  apply N.bits_inj; intro t. rewrite lane_testbit, <- N.land_ones, N.land_spec.
  destruct (N.ltb_spec k q).
  - rewrite lane_testbit. destruct (N.ltb_spec t w); [|reflexivity]. cbn [andb].
    rewrite N.ones_spec_low by nia. apply andb_true_r.
  - rewrite N.bits_0. destruct (N.ltb_spec t w); [|reflexivity]. cbn [andb].
    rewrite N.ones_spec_high by nia. apply andb_false_r.
Qed.

Lemma lane_small: ∀ w x k, x < 2^w -> lane w x k = if k =? 0 then x else 0.
Proof.
  intros w x k X. apply N.bits_inj; intro t. rewrite lane_testbit.
  assert (XB: ∀ u, w <= u -> N.testbit x u = false).
  { intros u U. destruct (N.eq_dec x 0) as [->|NZ]. apply N.bits_0.
    apply N.bits_above_log2. apply N.lt_le_trans with w; [|exact U].
    apply N.log2_lt_pow2; [lia | exact X]. }
  destruct (N.eqb_spec k 0) as [->|K].
  - rewrite N.mul_0_r, N.add_0_l. destruct (N.ltb_spec t w). reflexivity. rewrite XB by lia. reflexivity.
  - rewrite N.bits_0. destruct (N.ltb_spec t w); [|reflexivity]. cbn [andb]. apply XB. nia.
Qed.

Lemma lane_ext: ∀ w v u n, 0 < w -> v < 2^(w*n) -> u < 2^(w*n) -> (∀ k, k < n -> lane w v k = lane w u k) -> v = u.
Proof.
  intros w v u n W V U E. apply N.bits_inj; intro t.
  destruct (N.ltb_spec t (w*n)).
  - specialize (E (t / w) ltac:(apply N.div_lt_upper_bound; lia)).
    assert (B := f_equal (fun z => N.testbit z (t mod w)) E). simpl in B.
    rewrite !lane_testbit in B.
    assert (T: w * (t / w) + t mod w = t) by (symmetry; apply N.div_mod; lia).
    rewrite T in B. assert (t mod w < w) by (apply N.mod_lt; lia).
    destruct (N.ltb_spec (t mod w) w); [exact B|lia].
  - assert (HB: ∀ x, x < 2^(w*n) -> N.testbit x t = false).
    { intros x X. destruct (N.eq_dec x 0) as [->|NZ]. apply N.bits_0.
      apply N.bits_above_log2. apply N.lt_le_trans with (w*n); [|lia].
      apply N.log2_lt_pow2; lia. }
    rewrite !HB by assumption. reflexivity.
Qed.

(* a w-bit lane read as two w/2... : a 32-bit lane in terms of its four bytes *)
Lemma lane32_bytes: ∀ v i, lane 32 v i =
  N.lor (lane 8 v (4*i)) (N.lor (N.shiftl (lane 8 v (4*i+1)) 8)
    (N.lor (N.shiftl (lane 8 v (4*i+2)) 16) (N.shiftl (lane 8 v (4*i+3)) 24))).
Proof.
  intros. apply N.bits_inj; intro t. rewrite lane_testbit.
  rewrite !N.lor_spec.
  destruct (N.ltb_spec t 8); [|destruct (N.ltb_spec t 16); [|destruct (N.ltb_spec t 24); [|destruct (N.ltb_spec t 32)]]].
  - rewrite lane_testbit, !N.shiftl_spec_low by lia. destruct (N.ltb_spec t 8); [|lia].
    destruct (N.ltb_spec t 32); [|lia]. rewrite !orb_false_r. cbn [andb]. f_equal. lia.
  - rewrite (lane_testbit 8 v (4*i)), N.shiftl_spec_high' by lia. rewrite (lane_testbit 8 v (4*i+1)).
    rewrite !N.shiftl_spec_low by lia. destruct (N.ltb_spec t 8); [lia|]. destruct (N.ltb_spec (t-8) 8); [|lia].
    destruct (N.ltb_spec t 32); [|lia]. cbn [andb orb]. rewrite !orb_false_r. f_equal. lia.
  - rewrite (lane_testbit 8 v (4*i)), !N.shiftl_spec_high' by lia. rewrite (lane_testbit 8 v (4*i+1)), (lane_testbit 8 v (4*i+2)).
    rewrite N.shiftl_spec_low by lia. destruct (N.ltb_spec t 8); [lia|]. destruct (N.ltb_spec (t-8) 8); [lia|].
    destruct (N.ltb_spec (t-16) 8); [|lia]. destruct (N.ltb_spec t 32); [|lia]. cbn [andb orb]. rewrite !orb_false_r. f_equal. lia.
  - rewrite (lane_testbit 8 v (4*i)), !N.shiftl_spec_high' by lia.
    rewrite (lane_testbit 8 v (4*i+1)), (lane_testbit 8 v (4*i+2)), (lane_testbit 8 v (4*i+3)).
    destruct (N.ltb_spec t 8); [lia|]. destruct (N.ltb_spec (t-8) 8); [lia|].
    destruct (N.ltb_spec (t-16) 8); [lia|]. destruct (N.ltb_spec (t-24) 8); [|lia]. destruct (N.ltb_spec t 32); [|lia].
    cbn [andb orb]. f_equal. lia.
  - rewrite (lane_testbit 8 v (4*i)), !N.shiftl_spec_high' by lia.
    rewrite (lane_testbit 8 v (4*i+1)), (lane_testbit 8 v (4*i+2)), (lane_testbit 8 v (4*i+3)).
    destruct (N.ltb_spec t 8); [lia|]. destruct (N.ltb_spec (t-8) 8); [lia|].
    destruct (N.ltb_spec (t-16) 8); [lia|]. destruct (N.ltb_spec (t-24) 8); [lia|]. destruct (N.ltb_spec t 32); [lia|].
    reflexivity.
Qed.
