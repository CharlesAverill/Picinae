(* wcpncpy: memory-read lemmas in a clean context (precondition of the wcsncpy call,
   source words after the call, wcsnlen's result, frame reads at the epilogue).
   Full header (SEMANTICS, man-page SPECIFICATION, PROVENANCE, I/O specification)
   is in wcpncpy_proof.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith Lia List.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokCommon GrokStep GrokFrame.
From Grok.proofs Require wcslen_proof wcscpy_proof wmemset_proof wcsncpy_proof wcsnlen_proof wcsncat_proof.
From Grok.proofs Require Import wcpncpy_defs.
Import ARM8Notations.
Open Scope N.

Ltac L64 := change (2^64) with 18446744073709551616 in *; lia.

Lemma wset_read_below: ∀ m e v k len a, a + len <= e -> e + 4 * N.of_nat k <= 2^64 ->
  getmem 64 LittleE len (wmemset_proof.wset m e v k) a = getmem 64 LittleE len m a.
Proof.
  induction k; intros len a H1 H2. reflexivity.
  cbn [wmemset_proof.wset]. rewrite N.shiftl_mul_pow2. change (2^2) with 4.
  change (2^64) with 18446744073709551616 in *.
  rewrite getmem_setmem_above by lia. apply IHk; change (2^64) with 18446744073709551616; lia.
Qed.

Lemma wp_ncpy_pre: ∀ sp mem raddr d q n x19 x20 x21 x29 K, wp_pre sp mem d q n K ->
  wcsncpy_proof.wcsncpy_pre (sp ⊖ 48) (wp_M sp mem raddr x19 x20 x21 x29) d q n K.
Proof.
  intros sp mem raddr d q n x19 x20 x21 x29 K (KN & NF & ZK & Q0 & SP80 & SPlt & BD & BQ & DJ).
  assert (MQ: ∀ a, a + 4 <= sp - 48 -> wp_M sp mem raddr x19 x20 x21 x29 Ⓓ[a] = mem Ⓓ[a]).
  { intros a A. unfold wp_M, wp_frame. rewrite !msub_small by L64. rewrite !getmem_setmem_above by L64. reflexivity. }
  unfold wcsncpy_proof.wcsncpy_pre. rewrite msub_small by L64. splits.
  - exact KN.
  - L64.
  - intros i I. rewrite MQ by lia. apply NF, I.
  - destruct ZK as [ZK|ZK]; [left; exact ZK | right; rewrite MQ by lia; exact ZK].
  - lia.
  - L64.
  - lia.
  - lia.
  - destruct DJ; [left; lia | right; lia].
Qed.

Ltac wp_unf := unfold wp_W2, wcsnlen_proof.frame_mem, wp_W1, wp_M, wp_frame, wcsncpy_proof.ncpy_frame.

Lemma wp_rdq: ∀ sp mem raddr d q n x19 x20 x21 x29 K, wp_pre sp mem d q n K ->
  ∀ i, i <= K -> wp_W2 sp mem raddr d q n x19 x20 x21 x29 K Ⓓ[q + 4*i] = mem Ⓓ[q + 4*i].
Proof.
  intros sp mem raddr d q n x19 x20 x21 x29 K (KN & NF & ZK & Q0 & SP80 & SPlt & BD & BQ & DJ) i I.
  wp_unf. rewrite (msub_small 64 sp 48) by L64. rewrite !msub_small by L64.
  rewrite !getmem_setmem_above by L64.
  destruct DJ as [DJ|DJ].
  - rewrite wset_read_below by (rewrite ?N2Nat.id; L64).
    rewrite wcsncat_proof.wcpy_read_below by (rewrite ?N2Nat.id; L64).
    rewrite !getmem_setmem_above by L64. reflexivity.
  - rewrite wcsncpy_proof.wset_read_above by (rewrite ?N2Nat.id; L64).
    rewrite wcsncat_proof.wcpy_read_above by (rewrite ?N2Nat.id; L64).
    rewrite !getmem_setmem_above by L64. reflexivity.
Qed.

Lemma wp_K: ∀ sp mem raddr d q n x19 x20 x21 x29 K r, wp_pre sp mem d q n K ->
  wcsnlen_proof.wcsnlen_post (wp_W2 sp mem raddr d q n x19 x20 x21 x29 K) q n r -> r = K.
Proof.
  intros sp mem raddr d q n x19 x20 x21 x29 K r PRE POST.
  pose proof (wp_rdq sp mem raddr d q n x19 x20 x21 x29 K PRE) as RQ.
  destruct PRE as (KN & NF & ZK & Q0 & SP80 & SPlt & BD & BQ & DJ).
  assert (K61: K < 2^61) by (destruct DJ; L64).
  destruct POST as [(-> & NM) | (k & KN' & NM & Z & R)].
  - destruct (N.lt_ge_cases K n) as [LT|GE]; [|lia].
    destruct ZK as [ZK|ZK]; [lia|].
    exfalso. apply (NM K LT). rewrite RQ by lia. exact ZK.
  - assert (k = K).
    { destruct (N.lt_trichotomy k K) as [LT|[EQ|GT]].
      - exfalso. rewrite RQ in Z by lia. exact (NF k LT Z).
      - exact EQ.
      - exfalso. destruct ZK as [ZK|ZK]; [lia|].
        apply (NM K GT). rewrite RQ by lia. exact ZK. }
    subst k. destruct R as [R | (QZ & _)].
    + rewrite R. apply wcsnlen_proof.wcsnlen_result_small. exact K61.
    + exfalso. rewrite N.mod_small in QZ by L64. lia.
Qed.

Lemma wp_rdf: ∀ sp mem raddr d q n x19 x20 x21 x29 K, wp_pre sp mem d q n K ->
  raddr < 2^64 -> x19 < 2^64 -> x20 < 2^64 -> x21 < 2^64 -> x29 < 2^64 ->
  let W := wp_W2 sp mem raddr d q n x19 x20 x21 x29 K in
  W Ⓠ[sp ⊖ 48] = x29 /\ W Ⓠ[sp ⊖ 40] = raddr /\ W Ⓠ[sp ⊖ 32] = x19 /\ W Ⓠ[sp ⊖ 24] = x20 /\
  W Ⓠ[sp ⊖ 16] = x21.
Proof.
  intros sp mem raddr d q n x19 x20 x21 x29 K (KN & NF & ZK & Q0 & SP80 & SPlt & BD & BQ & DJ) W0 W1 W2 W3 W4 W.
  subst W. wp_unf. rewrite (msub_small 64 sp 48) by L64. rewrite !msub_small by L64.
  repeat split;
  repeat first
   [ rewrite getmem_setmem by (rewrite ?N.mod_small; L64); apply N.mod_small; L64
   | rewrite getmem_setmem_below by L64
   | rewrite getmem_setmem_above by L64
   | rewrite wcsncpy_proof.wset_read_above by (rewrite ?N2Nat.id; L64)
   | rewrite wcsncat_proof.wcpy_read_above by (rewrite ?N2Nat.id; L64) ].
Qed.
