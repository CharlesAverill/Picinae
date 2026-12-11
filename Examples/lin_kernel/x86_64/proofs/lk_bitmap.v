(* Word-wise bitmap loops (lib/bitmap.c): memory after writing the first cw result words of a
   bitmap operation whose word k is wv k (writtenf), and reading/writing words.
   Generalized from the __bitmap_and proof.
   Model: written by Claude Opus 5.5 (claude-opus-5-5), an AI model by Anthropic,
   and machine-checked by Rocq. *)
Require Import Picinae_amd64.
From Stdlib Require Import NArith ZArith Lia.
Import X64Notations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset lk_scan.
Open Scope N.

(* Word k of a bitmap at b. *)
Definition word (m:memory) (b k:N) := m Ⓠ[b ⊕ 8*k].

Definition writtenf (m:memory) (dst:N) (wv: N -> N) (cw a:N) :=
  let o := msub 64 a dst in
  if o <? 8*cw then xbits (wv (o/8)) (8*(o mod 8)) (8*(o mod 8)+8) else m Ⓑ[a].

Lemma writtenf_0: forall m dst wv a, writtenf m dst wv 0 a = m Ⓑ[a].
Proof. intros. unfold writtenf. destruct (N.ltb_spec (msub 64 a dst) (8*0)). lia. reflexivity. Qed.


(* BITS_TO_LONGS(n) for the 32-bit n, as compiled: (n + 63) >> 6 *)
Definition longs (n:N) := (n + 63) / 64.

(* A source bitmap is either the destination itself or disjoint from it. *)
Definition src_ok (dst b W:N) := b = dst \/ ~ overlap 64 dst (8*W) b (8*W).

Lemma noverlap_msub: forall a la b lb k, ~ overlap 64 a la b lb -> k < lb -> la <= msub 64 (b ⊕ k) a.
Proof.
  intros a la b lb k NO K. destruct (N.le_gt_cases la (msub 64 (b ⊕ k) a)) as [|LT]. assumption.
  exfalso. apply NO. exists (msub 64 (b ⊕ k) a), k. split. assumption. split. assumption.
  unfold msub. change (2^64) with 18446744073709551616. rewrite N.add_mod_idemp_l by discriminate.
  pose proof (N.mod_lt a 18446744073709551616 ltac:(discriminate)). lia.
Qed.

(* A source word not yet overwritten still holds its original value. *)
Lemma read_wordf: forall (mem m:memory) dst wv b cw k W,
  (forall a, mem Ⓑ[a] = writtenf m dst wv cw a) ->
  src_ok dst b W -> cw <= k -> k < W -> 8*W <= 2^64 ->
  mem Ⓠ[b + k*8] = word m b k.
Proof.
  intros mem m dst wv b cw k W MEMI SOK CK KW WL. unfold word.
  rewrite <- (getmem_mod_l _ _ _ mem).
  replace ((b + k*8) mod 2^64) with (b ⊕ 8*k) by (f_equal; lia).
  apply getmem_frame_mem. intros a' A. rewrite <- !(getmem_1 _ LittleE), MEMI. unfold writtenf.
  destruct (N.ltb_spec (msub 64 a' dst) (8*cw)) as [L|L]; [exfalso|reflexivity].
  assert (EA: a' mod 2^64 = b ⊕ (8*k + msub 64 a' (b ⊕ 8*k))) by mlia.
  destruct SOK as [E|NO].
    subst b. assert (msub 64 a' dst = 8*k + msub 64 a' (dst ⊕ 8*k)) by mlia. lia.
    assert (MA: msub 64 a' dst = msub 64 (b ⊕ (8*k + msub 64 a' (b ⊕ 8*k))) dst) by
      (rewrite <- EA; mlia).
    pose proof (noverlap_msub _ _ _ _ (8*k + msub 64 a' (b ⊕ 8*k)) NO ltac:(lia)). lia.
Qed.

(* Writing result word k extends the written prefix to k+1 words. *)
Lemma write_wordf: forall (mem m:memory) dst wv k v,
  8*k + 8 <= 2^64 -> (forall a, mem Ⓑ[a] = writtenf m dst wv k a) -> v = wv k ->
  forall a, (setmem 64 LittleE 8 mem (dst + k*8) v) Ⓑ[a] = writtenf m dst wv (k+1) a.
Proof.
  intros mem m dst wv k v KL MEMI V a.
  rewrite byte_setmem_cases by (try lia; reflexivity). rewrite MEMI. unfold writtenf.
  destruct (N.ltb_spec (msub 64 a (dst + k*8)) 8) as [P|P].
    assert (O: msub 64 a dst = 8*k + msub 64 a (dst + k*8)) by mlia.
    rewrite O, (proj2 (N.ltb_lt _ _)) by lia.
    replace ((8*k + msub 64 a (dst + k*8)) / 8) with k by
      (apply N.div_unique with (msub 64 a (dst + k*8)); lia).
    replace ((8*k + msub 64 a (dst + k*8)) mod 8) with (msub 64 a (dst + k*8)) by
      (apply N.mod_unique with k; lia).
    subst v. reflexivity.
  assert (NO: ~ (8*k <= msub 64 a dst < 8*k+8)).
    intros [L1 L2]. assert (msub 64 a (dst + k*8) = msub 64 a dst - 8*k) by mlia. lia.
  destruct (N.ltb_spec (msub 64 a dst) (8*k)), (N.ltb_spec (msub 64 a dst) (8*(k+1))); try reflexivity; lia.
Qed.


Lemma longs_shr: forall n, (63 + n) >> 6 = longs n.
Proof. intros. rewrite N.shiftr_div_pow2. unfold longs. f_equal. lia. Qed.

Lemma longs_bound: forall n, n < 2^32 -> 8 * longs n <= 2^64.
Proof.
  intros. unfold longs. assert ((n + 63) / 64 <= 2^27) by (apply N.Div0.div_le_upper_bound; lia). lia.
Qed.

Lemma word_m8: forall (m:memory) b k, m Ⓠ[msub 64 b 8 + (1+k)*8] = word m b k.
Proof.
  intros. unfold word. rewrite <- (getmem_mod_l _ _ _ _ (msub 64 b 8 + _)).
  rewrite N.add_comm, add_msub_assoc. replace ((1+k)*8 + b) with ((b + 8*k) + 8) by lia.
  rewrite add_msub_r. reflexivity.
Qed.

Lemma word_plus: forall (m:memory) b k, m Ⓠ[b + k*8] = word m b k.
Proof. intros. unfold word. rewrite <- getmem_mod_l. f_equal. f_equal. lia. Qed.

Lemma low8_or: forall x b, b < 2^8 -> (x << 8 .| b) mod 2^8 = b.
Proof.
  intros. rewrite lor_shiftl_low by assumption. rewrite N.shiftl_mul_pow2, N.add_comm, N.Div0.mod_add.
  apply N.mod_small. assumption.
Qed.

Lemma low8_if: forall x (c:bool), (x << 8 .| (if c then 1 else 0)) mod 2^8 = if c then 1 else 0.
Proof. intros. apply low8_or. destruct c; reflexivity. Qed.

Lemma r64_mod: forall r n, r mod 2^32 = n -> r mod 64 = n mod 64.
Proof. intros. subst n. change (2^32) with (64 * 2^26). rewrite N.mod_mul_r by discriminate. rewrite N.mul_comm, N.Div0.mod_add. symmetry. apply N.Div0.mod_mod. Qed.

Lemma tailmask: forall r n, r mod 2^32 = n -> n mod 64 <> 0 ->
  18446744073709551615 >> msub 6 0 r = N.ones (n mod 64).
Proof.
  intros r n R NZ. apply r64_mod in R.
  replace (msub 6 0 r) with (64 - n mod 64).
    change 18446744073709551615 with (N.ones 64). rewrite N.shiftr_div_pow2, N.ones_div_pow2 by lia.
    f_equal. lia.
  pose proof (N.mod_lt n 64 ltac:(discriminate)).
  unfold msub. change (2^6) with 64. rewrite R, N.add_0_l. rewrite (N.mod_small (64 - n mod 64)); lia.
Qed.

Lemma ones_0_land: forall x, x .& N.ones 0 = 0.
Proof. intros. apply N.land_0_r. Qed.

(* normalize a loop-exit test such as 1 ⊕ k = q mod 2^64 or q ⊖ 1 = k mod 2^64 (k, q small) *)
Ltac kfix H := repeat (rewrite N.mod_small in H by lia); try (rewrite scan_msub1 in H by lia).
Ltac kfixg := repeat (rewrite N.mod_small by lia); try (rewrite scan_msub1 by lia).
