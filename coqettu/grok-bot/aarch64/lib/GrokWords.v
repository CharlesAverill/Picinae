(* GrokWords: rewriting lemmas that push shiftr / mod 2^w through lor, land, shiftl and
   if-then-else, used to read fixed-width lanes out of NEON register values.
   Model:   Written by Grok Bot (agent coqettu) and machine-checked by Rocq. *)
From Stdlib Require Import Utf8 NArith Lia Bool Btauto.
Open Scope N.

Lemma w_shiftr_lor: ∀ a b s, N.shiftr (N.lor a b) s = N.lor (N.shiftr a s) (N.shiftr b s).
Proof. intros. apply N.bits_inj; intro t. rewrite N.shiftr_spec', !N.lor_spec, !N.shiftr_spec'. reflexivity. Qed.

Lemma w_shiftr_land: ∀ a b s, N.shiftr (N.land a b) s = N.land (N.shiftr a s) (N.shiftr b s).
Proof. intros. apply N.bits_inj; intro t. rewrite N.shiftr_spec', !N.land_spec, !N.shiftr_spec'. reflexivity. Qed.

Lemma w_mod_lor: ∀ a b w, N.lor a b mod 2^w = N.lor (a mod 2^w) (b mod 2^w).
Proof. intros. rewrite <- !N.land_ones. apply N.bits_inj; intro t.
  rewrite !N.land_spec, !N.lor_spec, !N.land_spec. destruct (N.testbit (N.ones w) t); btauto. Qed.

Lemma w_mod_land: ∀ a b w, N.land a b mod 2^w = N.land (a mod 2^w) (b mod 2^w).
Proof. intros. rewrite <- !N.land_ones. apply N.bits_inj; intro t.
  rewrite !N.land_spec. destruct (N.testbit (N.ones w) t); btauto. Qed.

Lemma w_shiftr_if: ∀ (c:bool) x y s, N.shiftr (if c then x else y) s = if c then N.shiftr x s else N.shiftr y s.
Proof. destruct c; reflexivity. Qed.

Lemma w_mod_if: ∀ (c:bool) x y m, (if c then x else y) mod m = if c then x mod m else y mod m.
Proof. destruct c; reflexivity. Qed.

Lemma w_shiftr_shiftr: ∀ x a b, N.shiftr (N.shiftr x a) b = N.shiftr x (a + b).
Proof. intros. apply N.shiftr_shiftr. Qed.

(* (x << a) >> b *)
Lemma w_shiftr_shiftl_ge: ∀ x a b, b <= a -> N.shiftr (N.shiftl x a) b = N.shiftl x (a - b).
Proof. intros. apply N.shiftr_shiftl_l. assumption. Qed.
Lemma w_shiftr_shiftl_lt: ∀ x a b, a <= b -> N.shiftr (N.shiftl x a) b = N.shiftr x (b - a).
Proof. intros. apply N.shiftr_shiftl_r. assumption. Qed.

(* (x << a) mod 2^w with a >= w is 0 *)
Lemma w_shiftl_mod_hi: ∀ x a w, w <= a -> N.shiftl x a mod 2^w = 0.
Proof. intros. rewrite N.shiftl_mul_pow2. replace a with (w + (a - w)) by lia.
  rewrite N.pow_add_r, (N.mul_comm (2^w)), N.mul_assoc. apply N.mod_mul. apply N.pow_nonzero. discriminate. Qed.

(* x mod 2^v mod 2^w *)
Lemma w_mod_mod_le: ∀ x v w, w <= v -> x mod 2^v mod 2^w = x mod 2^w.
Proof. intros. rewrite <- !N.land_ones, <- N.land_assoc. f_equal.
  apply N.bits_inj; intro t. rewrite N.land_spec. destruct (N.ltb_spec t w).
  rewrite !N.ones_spec_low by lia. reflexivity.
  rewrite (N.ones_spec_high w) by lia. apply andb_false_r. Qed.
Lemma w_mod_mod_ge: ∀ x v w, v <= w -> x mod 2^v mod 2^w = x mod 2^v.
Proof. intros. apply N.mod_small. apply N.lt_le_trans with (2^v). apply N.mod_lt, N.pow_nonzero; discriminate.
  apply N.pow_le_mono_r; [discriminate|assumption]. Qed.

(* (x mod 2^v) >> s, for s >= v, is 0; for s < v it is (x >> s) mod 2^(v-s) *)
Lemma w_shiftr_mod_hi: ∀ x v s, v <= s -> N.shiftr (x mod 2^v) s = 0.
Proof. intros. rewrite N.shiftr_div_pow2. apply N.div_small. apply N.lt_le_trans with (2^v).
  apply N.mod_lt, N.pow_nonzero; discriminate. apply N.pow_le_mono_r; [discriminate|assumption]. Qed.
Lemma w_shiftr_mod_lo: ∀ x v s, s <= v -> N.shiftr (x mod 2^v) s = N.shiftr x s mod 2^(v - s).
Proof. intros. rewrite <- !N.land_ones. apply N.bits_inj; intro t.
  rewrite N.shiftr_spec', !N.land_spec, N.shiftr_spec'. destruct (N.ltb_spec t (v - s)).
  rewrite !N.ones_spec_low by lia. reflexivity. rewrite !N.ones_spec_high by lia. reflexivity. Qed.

(* land with a value below 2^w and ones *)
Lemma w_land_ones_small: ∀ x w, x < 2^w -> N.land x (N.ones w) = x.
Proof. intros. rewrite N.land_ones. apply N.mod_small. assumption. Qed.

Lemma w_mod_lt: ∀ x w, x mod 2^w < 2^w.
Proof. intros. apply N.mod_lt, N.pow_nonzero. discriminate. Qed.
