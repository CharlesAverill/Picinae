(* Byte-list reasoning for SWAR ("SIMD within a register") code.
   A word is written as W [b0; b1; ...] = b0 + 256*(b1 + 256*(...)) with each bi < 256.
   Each lemma says that one SWAR step on the word acts on every byte separately,
   given per-byte bounds that rule out carries and borrows between bytes. *)
Require Import Picinae_amd64.
Import X64Notations.
From Stdlib Require Import NArith Lia List.
Import ListNotations.
Open Scope N.

Fixpoint W (l:list N) : N := match l with [] => 0 | b::t => b + 256 * W t end.

Fixpoint zipw (f:N->N->N) (l1 l2:list N) : list N :=
  match l1, l2 with b::t, c::u => f b c :: zipw f t u | _, _ => [] end.

Definition bytes (l:list N) := Forall (fun b => b < 256) l.

Lemma W_div: forall b t, b < 256 -> (b + 256*t) / 256 = t.
Proof. intros. symmetry. apply (N.div_unique _ _ _ b); lia. Qed.

Lemma W_mod: forall b t, b < 256 -> (b + 256*t) mod 256 = b.
Proof. intros. symmetry. apply (N.mod_unique _ _ t); lia. Qed.

Lemma W_bound: forall l, bytes l -> W l < 256 ^ N.of_nat (length l).
Proof.
  induction l as [|b t IH]; intro B. simpl. lia.
  inversion B; subst. cbn [W]. simpl length. specialize (IH H2).
  rewrite Nat2N.inj_succ, N.pow_succ_r'. revert IH. generalize (256 ^ N.of_nat (length t)). intros P IH. lia.
Qed.

Lemma popcount_W: forall l, bytes l -> popcount (W l) = fold_right (fun b a => popcount b + a) 0 l.
Proof.
  induction l as [|b t IH]; intro B. reflexivity.
  inversion B; subst. cbn [W]. simpl fold_right.
  rewrite (popcount_shiftr' _ 8), N.shiftr_div_pow2. change (2^8) with 256.
  rewrite W_div, W_mod, IH by assumption. lia.
Qed.

Lemma tb_W: forall b t i, b < 256 ->
  N.testbit (b + 256*t) i = if i <? 8 then N.testbit b i else N.testbit t (i-8).
Proof.
  intros b t i B. replace (b + 256*t) with (cbits t 8 b) by (rewrite cbits_add by assumption; lia).
  rewrite cbits_spec. destruct (N.ltb_spec i 8).
    replace (8 <=? i) with false by (symmetry; apply N.leb_gt; assumption). reflexivity.
    replace (8 <=? i) with true by (symmetry; apply N.leb_le; assumption).
    rewrite (bound_hibits_zero 8 b i) by (assumption || lia). apply Bool.orb_false_r.
Qed.

Lemma land_lt256: forall b c, b < 256 -> N.land b c < 256.
Proof.
  intros b c B. rewrite <- (land_ones_low2 b 8) by assumption.
  rewrite <- N.land_assoc, (N.land_comm (N.ones 8)), N.land_assoc, N.land_ones.
  apply N.mod_lt. discriminate.
Qed.

Lemma land_W1: forall b t c u, b < 256 -> c < 256 ->
  N.land (b + 256*t) (c + 256*u) = N.land b c + 256 * N.land t u.
Proof.
  intros b t c u B C. apply N.bits_inj; intro i.
  rewrite N.land_spec, (tb_W b t), (tb_W c u), (tb_W (N.land b c) (N.land t u)) by (try apply land_lt256; assumption).
  destruct (i <? 8); apply eq_sym, N.land_spec.
Qed.

(* land with m < 2^j only sees the low j bits *)
Lemma land_low: forall x m j, m < 2^j -> N.land x m = N.land (x mod 2^j) m.
Proof.
  intros x m j M. rewrite <- N.land_ones, <- N.land_assoc, (N.land_comm (N.ones j) m).
  rewrite land_ones_low2 by assumption. reflexivity.
Qed.

Lemma W_land: forall l1 l2, bytes l1 -> bytes l2 -> length l1 = length l2 ->
  N.land (W l1) (W l2) = W (zipw N.land l1 l2).
Proof.
  induction l1 as [|b t IH]; intros [|c u] B1 B2 L; try discriminate. reflexivity.
  inversion B1; inversion B2; subst. cbn [W]. cbn [zipw]. cbn [W].
  rewrite land_W1 by assumption. f_equal. f_equal. apply IH; try assumption. simpl in L. lia.
Qed.

Lemma W_add: forall l1 l2, length l1 = length l2 -> W l1 + W l2 = W (zipw N.add l1 l2).
Proof.
  induction l1 as [|b t IH]; intros [|c u] L; try discriminate. reflexivity.
  cbn [W zipw]. rewrite <- IH by (simpl in L; lia). lia.
Qed.

Lemma W_le: forall l1 l2, length l1 = length l2 -> Forall2 N.le l2 l1 -> W l2 <= W l1.
Proof.
  induction l1 as [|b t IH]; intros [|c u] L F; try discriminate.
  inversion F; subst. cbn [W]. specialize (IH u ltac:(simpl in L; lia) H4). lia.
Qed.

Lemma W_sub: forall l1 l2, length l1 = length l2 -> Forall2 N.le l2 l1 ->
  W l1 - W l2 = W (zipw N.sub l1 l2).
Proof.
  induction l1 as [|b t IH]; intros [|c u] L F; try discriminate. reflexivity.
  inversion F; subst. cbn [W]. cbn [zipw]. cbn [W].
  pose proof (W_le t u ltac:(simpl in L; lia) H4).
  rewrite <- IH by (simpl in L; lia || assumption). lia.
Qed.

Lemma pow_split: forall k, k <= 8 -> 2^(8-k) * 2^k = 256.
Proof. intros. rewrite <- N.pow_add_r. replace (8-k+k) with 8 by lia. reflexivity. Qed.

(* shifting a byte-headed word right by k <= 8 *)
Lemma shiftr_split: forall b T k, k <= 8 ->
  N.shiftr (b + 256*T) k = (N.shiftr b k + 2^(8-k) * (T mod 2^k)) + 256 * N.shiftr T k.
Proof.
  intros b T k K. rewrite !N.shiftr_div_pow2.
  assert (NZ: 2^k <> 0) by (apply N.pow_nonzero; discriminate).
  rewrite <- (pow_split k K) at 1. rewrite <- N.mul_assoc, (N.mul_comm (2^k)), N.mul_assoc.
  rewrite N.div_add by exact NZ.
  rewrite (N.div_mod T (2^k)) at 1 by exact NZ.
  rewrite N.mul_add_distr_l, N.mul_assoc, pow_split by exact K.
  generalize (b / 2^k) (T / 2^k) (T mod 2^k). intros. lia.
Qed.

Lemma shiftr_split_lt: forall b T k, k <= 8 -> b < 256 ->
  N.shiftr b k + 2^(8-k) * (T mod 2^k) < 256.
Proof.
  intros b T k K B. rewrite N.shiftr_div_pow2.
  assert (NZ: 2^k <> 0) by (apply N.pow_nonzero; discriminate).
  assert (D: b / 2^k < 2^(8-k)).
    apply N.Div0.div_lt_upper_bound. rewrite N.mul_comm, pow_split; assumption.
  assert (M: T mod 2^k <= 2^k - 1) by (pose proof (N.mod_lt T _ NZ); lia).
  apply (N.mul_le_mono_l _ _ (2^(8-k))) in M.
  rewrite N.mul_sub_distr_l, pow_split, N.mul_1_r in M by exact K.
  assert (2^(8-k) <= 256) by (change 256 with (2^8); apply N.pow_le_mono_r; [discriminate|lia]).
  lia.
Qed.

(* (x >> k) land (m repeated), where m has its top k bits clear *)
Lemma W_shiftr_land: forall k m l, k <= 8 -> m < 2^(8-k) -> bytes l ->
  N.land (N.shiftr (W l) k) (W (repeat m (length l))) =
  W (map (fun b => N.land (N.shiftr b k) m) l).
Proof.
  intros k m l K M. induction l as [|b t IH]; intro B. simpl. apply N.land_0_r.
  inversion B; subst. simpl length. cbn [repeat W map].
  assert (MB: m < 256).
    apply (N.lt_le_trans _ _ _ M). change 256 with (2^8). apply N.pow_le_mono_r; [discriminate|lia].
  rewrite shiftr_split, land_W1 by (assumption || apply shiftr_split_lt; assumption).
  f_equal.
    rewrite (land_low _ m (8-k)) by assumption.
    rewrite (N.mul_comm (2^(8-k))), N.Div0.mod_add. rewrite <- land_low by assumption. reflexivity.
    f_equal. apply IH, H2.
Qed.

(* x + (x >> 4), then land with 0x0f in every byte, when every byte is < 80 with low nibble <= 4 *)
Definition nib_ok (b:N) := b < 80 /\ b mod 16 <= 4.

Lemma W_fold4: forall l, bytes l -> Forall nib_ok l ->
  N.land (W l + N.shiftr (W l) 4) (W (repeat 15 (length l))) =
  W (map (fun b => N.land (b + N.shiftr b 4) 15) l).
Proof.
  induction l as [|b t IH]; intros B NB. reflexivity.
  inversion B as [|? ? Bb Bt]; inversion NB as [|? ? Nb Nt]; subst. simpl length. cbn [repeat W map].
  destruct Nb as [B80 B4].
  assert (NX: W t mod 16 <= 4).
    destruct t as [|c u]. simpl. lia.
    inversion Nt as [|? ? Nc Nu]; subst. destruct Nc as [_ C4]. cbn [W].
    rewrite (N.mul_comm 256), <- N.Div0.add_mod_idemp_r, (N.mul_comm _ 256).
    change 256 with (16*16). rewrite <- N.mul_assoc, (N.mul_comm 16), N.Div0.mod_mul, N.add_0_r. exact C4.
  rewrite (shiftr_split b (W t) 4) by lia. change (2^(8-4)) with 16. change (2^4) with 16.
  assert (SB: N.shiftr b 4 < 5) by (rewrite N.shiftr_div_pow2; change (2^4) with 16; apply N.Div0.div_lt_upper_bound; lia).
  replace (b + 256 * W t + (N.shiftr b 4 + 16 * (W t mod 16) + 256 * N.shiftr (W t) 4))
    with ((b + N.shiftr b 4 + 16 * (W t mod 16)) + 256 * (W t + N.shiftr (W t) 4)) by lia.
  rewrite land_W1 by lia.
  f_equal.
    rewrite (land_low _ 15 4), (land_low (b + N.shiftr b 4) 15 4) by (change (2^4) with 16; lia).
    change (2^4) with 16. f_equal. rewrite (N.mul_comm 16), N.Div0.mod_add. reflexivity.
    f_equal. apply IH; assumption.
Qed.

(* checking a property of all 256 byte values by computation *)
Lemma by_check: forall f, forallb f (map N.of_nat (seq 0 256)) = true -> forall b, b < 256 -> f b = true.
Proof.
  intros f H b B. rewrite forallb_forall in H. apply H.
  apply in_map_iff. exists (N.to_nat b). split. apply N2Nat.id. apply in_seq. lia.
Qed.

Fixpoint bytes_of (n:nat) (x:N) : list N :=
  match n with O => [] | S n => x mod 256 :: bytes_of n (x/256) end.

Lemma bytes_of_bytes: forall n x, bytes (bytes_of n x).
Proof. induction n; intro x; constructor. apply N.mod_lt. discriminate. apply IHn. Qed.

Lemma length_bytes_of: forall n x, length (bytes_of n x) = n.
Proof. induction n; intro x. reflexivity. simpl. rewrite IHn. reflexivity. Qed.

Lemma W_bytes_of: forall n x, W (bytes_of n x) = x mod 256 ^ N.of_nat n.
Proof.
  induction n; intro x. simpl. symmetry. apply N.mod_1_r.
  cbn [bytes_of W]. rewrite IHn, Nat2N.inj_succ, N.pow_succ_r'.
  symmetry. apply N.Div0.mod_mul_r.
Qed.

Lemma W_map_le: forall (f:N->N) (l:list N), (forall b, b < 256 -> f b <= b) -> bytes l -> W (map f l) <= W l.
Proof.
  intros f l F. induction l as [|b t IH]; intro B. reflexivity.
  inversion B as [|? ? Bb Bt]; subst. cbn [map W]. specialize (IH Bt). specialize (F b Bb). lia.
Qed.

Lemma W_sub_map: forall (f:N->N) (l:list N), (forall b, b < 256 -> f b <= b) -> bytes l ->
  W l - W (map f l) = W (map (fun b => b - f b) l).
Proof.
  intros f l F. induction l as [|b t IH]; intro B. reflexivity.
  inversion B as [|? ? Bb Bt]; subst. cbn [map W].
  pose proof (W_map_le f t F Bt). specialize (IH Bt). specialize (F b Bb). lia.
Qed.

Lemma W_add_map: forall (f g:N->N) (l:list N), W (map f l) + W (map g l) = W (map (fun b => f b + g b) l).
Proof. induction l as [|b t IH]. reflexivity. cbn [map W]. lia. Qed.

Lemma W_land_map: forall (f:N->N) m (l:list N), m < 256 -> (forall b, b < 256 -> f b < 256) -> bytes l ->
  N.land (W (map f l)) (W (repeat m (length l))) = W (map (fun b => N.land (f b) m) l).
Proof.
  intros f m l M F. induction l as [|b t IH]; intro B. apply N.land_0_l.
  inversion B as [|? ? Bb Bt]; subst. cbn [map W length repeat].
  rewrite land_W1 by (apply F || idtac; assumption). f_equal. f_equal. apply IH, Bt.
Qed.

Lemma bytes_map: forall (f:N->N) (l:list N), (forall b, b < 256 -> f b < 256) -> bytes l -> bytes (map f l).
Proof.
  intros f l F B. induction B; constructor. apply F; assumption. assumption.
Qed.

Lemma Forall_map_bytes: forall (P:N->Prop) f l, (forall b, b < 256 -> P (f b)) -> bytes l -> Forall P (map f l).
Proof. intros P f l F B. induction B; constructor. apply F; assumption. assumption. Qed.

(* the per-byte stages of the SWAR popcount (lib/hweight.c, arch/x86/lib/hweight.S) *)
Definition swar1 (b:N) := b - N.land (N.shiftr b 1) 0x55.
Definition swar2 (c:N) := N.land c 0x33 + N.land (N.shiftr c 2) 0x33.
Definition swar3 (c:N) := N.land (c + N.shiftr c 4) 15.

Definition byte_facts (b:N) :=
  (N.land (N.shiftr b 1) 0x55 <=? b) && (swar1 b <? 256) && (swar2 (swar1 b) <? 80) &&
  (swar2 (swar1 b) mod 16 <=? 4) && (swar3 (swar2 (swar1 b)) =? popcount b) && (popcount b <=? 8).

Lemma byte_facts_ok: forall b, b < 256 -> byte_facts b = true.
Proof. apply by_check. vm_compute. reflexivity. Qed.

Lemma bf: forall b, b < 256 ->
  N.land (N.shiftr b 1) 0x55 <= b /\ swar1 b < 256 /\ nib_ok (swar2 (swar1 b)) /\
  swar3 (swar2 (swar1 b)) = popcount b /\ popcount b <= 8.
Proof.
  intros b B. pose proof (byte_facts_ok b B) as H. unfold byte_facts in H.
  repeat rewrite Bool.andb_true_iff in H.
  destruct H as [[[[[H1 H2] H3] H4] H5] H6].
  apply N.leb_le in H1. apply N.ltb_lt in H2. apply N.ltb_lt in H3. apply N.leb_le in H4.
  apply N.eqb_eq in H5. apply N.leb_le in H6. repeat split; assumption.
Qed.

(* the word-level SWAR stages, for an n-byte word X (masks as repeated bytes) *)
Theorem swar_popcount: forall n x,
  let X := x mod 256 ^ N.of_nat n in
  let c1 := X - N.land (N.shiftr X 1) (W (repeat 0x55 n)) in
  let c2 := N.land c1 (W (repeat 0x33 n)) + N.land (N.shiftr c1 2) (W (repeat 0x33 n)) in
  N.land (c2 + N.shiftr c2 4) (W (repeat 15 n)) = W (map popcount (bytes_of n x)).
Proof.
  intros n x X c1 c2.
  set (l := bytes_of n x).
  assert (B: bytes l) by apply bytes_of_bytes.
  assert (L: length l = n) by apply length_bytes_of.
  assert (XL: X = W l) by (symmetry; apply W_bytes_of).
  assert (S1: N.land (N.shiftr X 1) (W (repeat 0x55 n)) = W (map (fun b => N.land (N.shiftr b 1) 0x55) l)).
    rewrite XL, <- L. apply W_shiftr_land. lia. reflexivity. exact B.
  assert (C1: c1 = W (map swar1 l)).
    unfold c1. rewrite S1, XL. apply W_sub_map. intros b Bb. apply bf, Bb. exact B.
  assert (B1: bytes (map swar1 l)) by (apply bytes_map; [intros b Bb; apply bf, Bb | exact B]).
  assert (C2: c2 = W (map (fun b => swar2 (swar1 b)) l)).
    unfold c2. rewrite C1.
    rewrite <- L at 1. rewrite <- (length_map swar1 l) at 1.
    rewrite <- (map_id (map swar1 l)) at 1.
    rewrite W_land_map by (reflexivity || (intros; assumption) || exact B1).
    rewrite <- L at 1. rewrite <- (length_map swar1 l).
    rewrite W_shiftr_land by (lia || reflexivity || exact B1).
    rewrite W_add_map, map_map. reflexivity.
  assert (B2: bytes (map (fun b => swar2 (swar1 b)) l)).
    apply bytes_map. intros b Bb. destruct (bf b Bb) as [_ [_ [[N _] _]]]. lia. exact B.
  rewrite C2, <- L, <- (length_map (fun b => swar2 (swar1 b)) l).
  rewrite W_fold4 by (exact B2 || (apply Forall_map_bytes; [intros b Bb; apply bf, Bb | exact B])).
  rewrite map_map. f_equal. apply map_ext_in. intros b IN.
  apply bf. unfold bytes in B; rewrite Forall_forall in B. apply B, IN.
Qed.

Lemma popcount_bytes_of: forall n x, x < 256 ^ N.of_nat n ->
  popcount x = fold_right (fun b a => popcount b + a) 0 (bytes_of n x).
Proof.
  intros n x X. rewrite <- popcount_W by apply bytes_of_bytes.
  rewrite W_bytes_of, N.mod_small by exact X. reflexivity.
Qed.

(* ---- word-at-a-time zero-byte detection (include/asm-generic/word-at-a-time.h) ----
   Hn n w = (w - 0x01..01) & ~w & 0x80..80 on n bytes.  Its lowest set bit marks the
   first zero byte of w; it is 0 when w has no zero byte. *)
Definition bw (n:nat) := 8 * N.of_nat n.
Definition Hn (n:nat) (w:N) :=
  N.land (N.land (msub (bw n) w (W (repeat 1 n))) (N.lnot w (bw n))) (W (repeat 128 n)).
Definition byte (w k:N) := (w / 256^k) mod 256.

Lemma bw_S: forall n, 2^(bw (S n)) = 256 * 2^(bw n).
Proof. intro. unfold bw. rewrite Nat2N.inj_succ, N.mul_succ_r, N.add_comm, N.pow_add_r. reflexivity. Qed.

Lemma rep_lt: forall n v, v < 256 -> W (repeat v n) < 2^(bw n).
Proof.
  induction n; intros v V. unfold bw. simpl. lia.
  rewrite bw_S. cbn [repeat W]. specialize (IHn v V). lia.
Qed.

Lemma byte_0: forall b t, b < 256 -> byte (b + 256*t) 0 = b.
Proof. intros. unfold byte. rewrite N.pow_0_r, N.div_1_r. apply W_mod, H. Qed.

Lemma byte_S: forall b t k, b < 256 -> byte (b + 256*t) (N.succ k) = byte t k.
Proof.
  intros. unfold byte. rewrite N.pow_succ_r', <- N.Div0.div_div, W_div by assumption. reflexivity.
Qed.

Lemma lnot_split: forall n b t, b < 256 -> t < 2^(bw n) ->
  N.lnot (b + 256*t) (bw (S n)) = (255 - b) + 256 * N.lnot t (bw n).
Proof.
  intros n b t B T. rewrite !lnot_sub_low2, !N.ones_equiv by (rewrite ?bw_S; lia).
  rewrite bw_S. pose proof (N.pow_nonzero 2 (bw n) ltac:(discriminate)). lia.
Qed.

Lemma msub_split_nz: forall n b t, 1 <= b < 256 -> t < 2^(bw n) ->
  msub (bw (S n)) (b + 256*t) (W (repeat 1 (S n))) = (b - 1) + 256 * msub (bw n) t (W (repeat 1 n)).
Proof.
  intros n b t B T. pose proof (rep_lt n 1 ltac:(lia)) as RL. unfold msub. rewrite bw_S.
  cbn [repeat W]. rewrite (N.mod_small (1 + 256 * W (repeat 1 n))), (N.mod_small (W (repeat 1 n))) by lia.
  replace (b + 256*t + (256 * 2^(bw n) - (1 + 256 * W (repeat 1 n))))
    with ((b-1) + 256 * (t + (2^(bw n) - W (repeat 1 n)))) by lia.
  rewrite N.Div0.mod_mul_r, W_mod, W_div by lia. reflexivity.
Qed.

Lemma msub_split_z: forall n t, t < 2^(bw n) ->
  exists y, msub (bw (S n)) (0 + 256*t) (W (repeat 1 (S n))) = 255 + 256 * y.
Proof.
  intros n t T. pose proof (rep_lt n 1 ltac:(lia)) as RL. unfold msub. rewrite bw_S.
  cbn [repeat W]. rewrite (N.mod_small (1 + 256 * W (repeat 1 n))) by lia.
  replace (0 + 256*t + (256 * 2^(bw n) - (1 + 256 * W (repeat 1 n))))
    with (255 + 256 * (t + (2^(bw n) - W (repeat 1 n)) - 1)) by lia.
  rewrite N.Div0.mod_mul_r, W_mod, W_div by lia. eexists. reflexivity.
Qed.

Lemma land3_lt: forall a b c, a < 256 -> N.land (N.land a b) c < 256.
Proof. intros. apply land_lt256, land_lt256, H. Qed.

Lemma Hn_cons_nz: forall n b t, 1 <= b < 256 -> t < 2^(bw n) ->
  Hn (S n) (b + 256*t) = 256 * Hn n t.
Proof.
  intros n b t B T. unfold Hn. rewrite msub_split_nz, lnot_split by (lia || assumption).
  cbn [repeat W].
  rewrite land_W1, land_W1 by (lia || apply land_lt256; lia).
  replace (N.land (N.land (b-1) (255-b)) 128) with 0. reflexivity.
  revert B. pattern b. match goal with |- ?P b => enough (forall c, c < 256 -> P c) by (intro; apply H; lia) end.
  intros c C. destruct (N.eq_dec c 0) as [->|NZ]. intro; lia. intros _. revert NZ.
  pattern c. match goal with |- ?P c => assert (Q: forall c, c < 256 -> (if c =? 0 then true else N.land (N.land (c-1) (255-c)) 128 =? 0) = true) end.
    apply by_check. vm_compute. reflexivity.
  intro NZ. specialize (Q c C). apply N.eqb_neq in NZ. rewrite NZ in Q. symmetry. apply N.eqb_eq, Q.
Qed.

Lemma Hn_cons_z: forall n t, t < 2^(bw n) -> exists y, Hn (S n) (0 + 256*t) = 128 + 256 * y.
Proof.
  intros n t T. unfold Hn. destruct (msub_split_z n t T) as [y Y]. rewrite Y, lnot_split by (lia || assumption).
  cbn [repeat W]. rewrite land_W1, land_W1 by (lia || apply land_lt256; lia).
  eexists. reflexivity.
Qed.

Lemma split_byte: forall n w, w < 2^(bw (S n)) -> w = byte w 0 + 256 * (w / 256) /\ byte w 0 < 256 /\ w / 256 < 2^(bw n).
Proof.
  intros n w WL. rewrite bw_S in WL. unfold byte. rewrite N.pow_0_r, N.div_1_r.
  split. pose proof (N.div_mod w 256 ltac:(discriminate)). lia.
  split. apply N.mod_lt. discriminate. apply N.Div0.div_lt_upper_bound. lia.
Qed.

Theorem Hn_none: forall n w, w < 2^(bw n) -> (forall k, k < N.of_nat n -> byte w k <> 0) -> Hn n w = 0.
Proof.
  induction n; intros w WL NZ. apply N.land_0_r.
  destruct (split_byte n w WL) as [E [BL TL]]. rewrite E.
  rewrite Hn_cons_nz, IHn. reflexivity. exact TL.
    intros k K. rewrite <- (byte_S (byte w 0) (w/256)) by exact BL. rewrite <- E. apply NZ. lia.
    split; [|exact BL]. specialize (NZ 0 ltac:(lia)). lia. exact TL.
Qed.

Theorem Hn_first: forall j n w, j < N.of_nat n -> w < 2^(bw n) ->
  (forall k, k < j -> byte w k <> 0) -> byte w j = 0 ->
  exists y, Hn n w = 2^(8*j) * (128 + 256 * y).
Proof.
  induction j using N.peano_ind; intros n w J WL NZ Z;
    (destruct n as [|n]; [lia|]); destruct (split_byte n w WL) as [E [BL TL]].
    rewrite E. rewrite E, byte_0 in Z by exact BL. rewrite Z. destruct (Hn_cons_z n _ TL) as [y Y].
    exists y. rewrite Y. lia.
  assert (B0: byte w 0 <> 0) by (apply NZ; lia).
  destruct (IHj n (w/256)) as [y Y]; try assumption. lia.
    intros k K. rewrite <- (byte_S (byte w 0) (w/256)) by exact BL. rewrite <- E. apply NZ. lia.
    rewrite <- (byte_S (byte w 0) (w/256)) by exact BL. rewrite <- E. exact Z.
  exists y. rewrite E, Hn_cons_nz, Y by (lia || assumption).
  rewrite N.mul_succ_r, N.pow_add_r. change (2^8) with 256. lia.
Qed.

Lemma tb_split: forall a b k i, a < 2^k ->
  N.testbit (a + 2^k*b) i = if i <? k then N.testbit a i else N.testbit b (i-k).
Proof.
  intros a b k i A. replace (a + 2^k*b) with (cbits b k a) by (rewrite cbits_add by assumption; lia).
  rewrite cbits_spec. destruct (N.ltb_spec i k).
    replace (k <=? i) with false by (symmetry; apply N.leb_gt; assumption). reflexivity.
    replace (k <=? i) with true by (symmetry; apply N.leb_le; assumption).
    rewrite (bound_hibits_zero k a i) by (assumption || lia). apply Bool.orb_false_r.
Qed.

(* the lowest set bit of H is at p = 8j+7 *)
Lemma hz_bits: forall j y i, N.testbit (2^(8*j) * (128 + 256*y)) i =
  if i <? 8*j+7 then false else if i =? 8*j+7 then true else N.testbit y (i - (8*j+8)).
Proof.
  intros j y i. replace (2^(8*j) * (128 + 256*y)) with (0 + 2^(8*j+7) * (1 + 2*y))
    by (rewrite N.pow_add_r; change (2^7) with 128; lia).
  rewrite tb_split by (apply N.neq_0_lt_0, N.pow_nonzero; discriminate).
  destruct (N.ltb_spec i (8*j+7)). apply N.bits_0.
  replace (1 + 2*y) with (2*y+1) by lia.
  destruct (N.eqb_spec i (8*j+7)). subst i. rewrite N.sub_diag. apply N.testbit_odd_0.
  replace (i - (8*j+7)) with (N.succ (i - (8*j+8))) by lia.
  rewrite N.testbit_odd_succ by lia. reflexivity.
Qed.

Lemma hz_mask: forall j y, j < 8 -> 2^(8*j) * (128 + 256*y) < 2^64 ->
  let H := 2^(8*j) * (128 + 256*y) in
  N.shiftr (N.land (msub 64 H 1) (N.lnot H 64)) 7 = 2^(8*j) - 1.
Proof.
  intros j y J HL H.
  assert (P: 2^(8*j) <> 0) by (apply N.pow_nonzero; discriminate).
  assert (H1: msub 64 H 1 = N.ones (8*j+7) + 2^(8*j+7) * (2*y)).
    rewrite N.ones_equiv, <- N.sub_1_r. rewrite msub_sub by (unfold H; nia). rewrite N.mod_small by lia.
    unfold H. rewrite N.pow_add_r. change (2^7) with 128. nia.
  assert (L: N.land (msub 64 H 1) (N.lnot H 64) = N.ones (8*j+7)).
    apply N.bits_inj. intro i. rewrite N.land_spec, H1.
    rewrite tb_split by (rewrite N.ones_equiv, <- N.sub_1_r; pose proof (N.pow_nonzero 2 (8*j+7) ltac:(discriminate)); lia).
    destruct (N.lt_ge_cases i 64).
      rewrite N.lnot_spec_low by assumption. unfold H. rewrite hz_bits.
      destruct (N.ltb_spec i (8*j+7)).
        rewrite !N.ones_spec_low by assumption. reflexivity.
        rewrite N.ones_spec_high by assumption.
        destruct (N.eqb_spec i (8*j+7)). subst i. rewrite N.sub_diag. apply Bool.andb_false_r.
        replace (i - (8*j+7)) with (N.succ (i - (8*j+8))) by lia.
        rewrite N.testbit_even_succ by lia. destruct (N.testbit y (i - (8*j+8))); reflexivity.
      rewrite N.lnot_spec_high by assumption. rewrite (bound_hibits_zero 64 H i) by (exact HL || lia). rewrite N.ones_spec_high by lia. apply Bool.andb_false_r.
  rewrite L, N.ones_equiv, <- N.sub_1_r, N.shiftr_div_pow2, N.pow_add_r. change (2^7) with 128.
  symmetry. apply (N.div_unique _ _ _ 127); lia.
Qed.

(* ---- bytes of 8-byte loads and stores ---- *)
Lemma byte_pow: forall v k, byte v k = (N.shiftr v (k*8)) mod 2^8.
Proof. intros. unfold byte. rewrite N.shiftr_div_pow2, N.mul_comm, N.pow_mul_r. reflexivity. Qed.

Lemma load8_byte: forall (m:memory) a k, k < 8 -> byte (m Ⓠ[a]) k = m Ⓑ[a + k].
Proof.
  intros m a k K. rewrite byte_pow, getmem_shiftr8, (getmem_mod _ _ 1), N.add_comm.
  assert (E: N.min (N.iter k N.pred 8) 1 = 1)
    by (assert (k=0\/k=1\/k=2\/k=3\/k=4\/k=5\/k=6\/k=7) as KK by lia;
        repeat destruct KK as [->|KK]; try reflexivity; subst k; reflexivity).
  rewrite E. reflexivity.
Qed.

Lemma addr_msub: forall a b, (a + msub 64 b a) mod 2^64 = b mod 2^64.
Proof. intros. apply add_msub. Qed.

Lemma store8_byte: forall (m:memory) a v b,
  (m [Ⓠ a := v]) Ⓑ[b] = if msub 64 b a <? 8 then byte v (msub 64 b a) else m Ⓑ[b].
Proof.
  intros. rewrite !getmem_1. destruct (N.ltb_spec (msub 64 b a) 8).
    rewrite <- getbyte_mod_l, <- (addr_msub a b), getbyte_mod_l.
    rewrite setmem_byte by (assumption || discriminate). rewrite byte_pow. reflexivity.
    apply setmem_frame. assumption.
Qed.

Lemma store1_byte: forall (m:memory) a v b,
  (m [Ⓑ a := v]) Ⓑ[b] = if msub 64 b a =? 0 then v mod 256 else m Ⓑ[b].
Proof.
  intros. rewrite !getmem_1. destruct (N.eqb_spec (msub 64 b a) 0) as [E|E].
    rewrite <- getbyte_mod_l, <- (addr_msub a b), E, N.add_0_r, getbyte_mod_l.
    rewrite <- (N.add_0_r a) at 2. rewrite setmem_byte by (reflexivity || discriminate).
    rewrite N.mul_0_l, N.shiftr_0_r. reflexivity.
    apply setmem_frame. lia.
Qed.

(* an address s+j inside the source is outside the destination *)
Lemma src_far: forall d s n j, ~ overlap 64 d n s n -> j < n -> n <= msub 64 (s + j) d.
Proof.
  intros d s n j NO J. destruct (N.lt_ge_cases (msub 64 (s+j) d) n) as [L|]; [|assumption].
  exfalso. apply NO. exists (msub 64 (s+j) d), j. split. exact L. split. exact J.
  rewrite addr_msub. reflexivity.
Qed.
