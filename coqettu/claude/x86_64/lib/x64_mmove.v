(* Lemmas for memmove_proof.v: copying between overlapping areas.

   memmove copies forward when d < s and backward when s < d.  We track the
   destination offsets written so far as a set W (cpy, lib/x64_memcpy_sets.v):
   forward, W = [0,k); backward, W = [k,n).  A load from the source reads the
   original bytes when no written destination byte aliases a source byte of
   the load (cpy_load_gen).  When neither area wraps around the address
   space, that holds for every load the forward loop makes at offsets >= k
   (fwd_load) and every load the backward loop makes below k (bwd_load).
   Written by Claude Opus 5.5 (claude-opus-5-5) and checked by Rocq. *)

Require Import Picinae_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_memcpy_sets.
Open Scope N.

Lemma cpy_load_gen:
  forall m m' d s (W:N->Prop) o L a,
  cpy m m' d s W -> (forall i j, W i -> o <= j < o + L -> d ⊕ i <> s ⊕ j) ->
  a mod 2^64 = (s + o) mod 2^64 ->
  getmem 64 LittleE L m' a = getmem 64 LittleE L m a.
Proof.
  intros m m' d s W o L a [C F] NA A.
  apply getmem_frame_mem. intros b B.
  rewrite <- !(getmem_1 64 LittleE).
  apply F. intro Wb. apply (NA (msub 64 b d) (o + msub 64 b a) Wb). lia.
  rewrite addmsub. rewrite N.add_assoc, <- N.add_mod_idemp_l, <- A, N.add_mod_idemp_l by discriminate.
  rewrite addmsub. reflexivity.
Qed.

Lemma fwd_load:
  forall m m' d s k n o L a, cpy m m' d s (fun i => i < k) ->
  d < s -> s + n <= 2^64 -> k <= o -> o + L <= n ->
  a mod 2^64 = (s + o) mod 2^64 ->
  getmem 64 LittleE L m' a = getmem 64 LittleE L m a.
Proof.
  intros m m' d s k n o L a CP DS SN KO OL A.
  apply (cpy_load_gen m m' d s _ o L a CP); [|exact A].
  intros i j I J. rewrite !N.mod_small by lia. lia.
Qed.

Lemma bwd_load:
  forall m m' d s k n o L a, cpy m m' d s (fun i => k <= i < n) ->
  s < d -> d + n <= 2^64 -> o + L <= k ->
  a mod 2^64 = (s + o) mod 2^64 ->
  getmem 64 LittleE L m' a = getmem 64 LittleE L m a.
Proof.
  intros m m' d s k n o L a CP SD DN OL A.
  apply (cpy_load_gen m m' d s _ o L a CP); [|exact A].
  intros i j I J. rewrite !N.mod_small by lia. lia.
Qed.

(* one forward piece: [0,k) grows to [0,k+L) *)
Lemma fwd_store:
  forall m m' d s k L a sa, cpy m m' d s (fun i => i < k) -> 0 < L -> k + L <= 2^64 ->
  a mod 2^64 = (d + k) mod 2^64 -> sa mod 2^64 = (s + k) mod 2^64 ->
  cpy m (setmem 64 LittleE L m' a (getmem 64 LittleE L m sa)) d s (fun i => i < k + L).
Proof.
  intros m m' d s k L a sa CP L0 KL A SA.
  eapply cpy_equiv; [|apply (cpy_store m m' d s _ k L a sa CP); try assumption; try (intros; lia)].
  intro i. lia.
Qed.

(* one backward piece: [k,n) grows to [k-L,n) *)
Lemma bwd_store:
  forall m m' d s k n L a sa, cpy m m' d s (fun i => k <= i < n) -> 0 < L -> L <= k -> k <= n -> n <= 2^64 ->
  a mod 2^64 = (d + (k - L)) mod 2^64 -> sa mod 2^64 = (s + (k - L)) mod 2^64 ->
  cpy m (setmem 64 LittleE L m' a (getmem 64 LittleE L m sa)) d s (fun i => k - L <= i < n).
Proof.
  intros m m' d s k n L a sa CP L0 LK KN NB A SA.
  eapply cpy_equiv; [|apply (cpy_store m m' d s _ (k - L) L a sa CP); try assumption; try (intros; lia)].
  intro i. lia.
Qed.

Lemma cpy_done:
  forall m m' d s n (W:N->Prop), (forall i, W i <-> i < n) -> cpy m m' d s W ->
  (forall i, i < n -> m' Ⓑ[d ⊕ i] = m Ⓑ[s ⊕ i]) /\
  (forall b, ~ (msub 64 b d < n) -> m' Ⓑ[b] = m Ⓑ[b]).
Proof. intros. eapply cpy_copied; eassumption. Qed.

Lemma land_align8: forall x, x < 2^64 -> x .& 18446744073709551608 = x - x mod 8.
Proof.
  intros x X.
  assert (E: x - x mod 8 = x >> 3 << 3).
  { rewrite N.shiftl_mul_pow2, N.shiftr_div_pow2. change (2^3) with 8.
    rewrite (N.div_mod x 8) at 1 by discriminate. lia. }
  rewrite E. change 18446744073709551608 with (N.ldiff (N.ones 64) (N.ones 3)).
  apply N.bits_inj. intro i. rewrite N.land_spec, N.ldiff_spec.
  destruct (N.ltb_spec i 3).
  - rewrite (N.ones_spec_low 3 i), N.shiftl_spec_low by lia. cbn [negb].
    rewrite !Bool.andb_false_r. reflexivity.
  - rewrite (N.ones_spec_high 3 i) by lia. rewrite N.shiftl_spec_high, N.shiftr_spec by lia.
    replace (i - 3 + 3) with i by lia. cbn [negb]. rewrite Bool.andb_true_r.
    destruct (N.ltb_spec i 64).
    + rewrite N.ones_spec_low by lia. apply Bool.andb_true_r.
    + rewrite N.ones_spec_high by lia. rewrite Bool.andb_false_r. symmetry.
      destruct x as [|p]. apply N.bits_0.
      apply N.bits_above_log2. apply N.lt_le_trans with 64; [|lia].
      apply N.log2_lt_pow2; [reflexivity|exact X].
Qed.

Lemma land7: forall x, x .& 7 = x mod 8.
Proof. intro x. change 7 with (N.ones 3). apply N.land_ones. Qed.

Lemma land7_32: forall x, (x mod 2^32) .& 7 = x mod 8.
Proof.
  intro x. rewrite land7. change (2^32) with (8 * 536870912).
  rewrite N.mod_mul_r, N.mul_comm, N.mod_add by discriminate. apply N.mod_mod. discriminate.
Qed.
