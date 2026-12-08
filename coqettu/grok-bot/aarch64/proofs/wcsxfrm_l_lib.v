(* wcsxfrm_l: frame-read lemmas (stated in a clean context so the main proof
   never runs lia/rewrite searches over its large context).
   Full header (SEMANTICS, man-page SPECIFICATION, PROVENANCE, I/O specification)
   is in wcsxfrm_l_proof.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith Lia List.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokCommon GrokFrame.
From Grok.proofs Require wcslen_proof wmemcpy_proof.
From Grok.proofs Require Import wcsxfrm_l_defs.
Import ARM8Notations.
Open Scope N.

Ltac L64 := change (2^64) with 18446744073709551616 in *; lia.
Ltac frd := repeat first
  [ rewrite getmem_setmem by (rewrite ?N.mod_small; L64); apply N.mod_small; L64
  | rewrite getmem_setmem_below by L64 | rewrite getmem_setmem_above by L64 ].

Lemma wx_rd: ∀ sp mem raddr q n x29 x19 v1 v2 d qq k, 48 <= sp -> sp < 2^64 ->
  raddr < 2^64 -> x19 < 2^64 -> x29 < 2^64 -> v1 < 2^64 -> v2 < 2^64 ->
  d + 4 * N.of_nat k <= sp - 48 ->
  let W := wmemcpy_proof.wcpy (wx_frame sp mem raddr q n x29 x19 [Ⓠ sp ⊖ 16 := v1] [Ⓠ sp ⊖ 8 := v2]) d qq k in
  W Ⓠ[sp ⊖ 48] = x29 /\ W Ⓠ[sp ⊖ 40] = raddr /\ W Ⓠ[sp ⊖ 32] = x19 /\ W Ⓠ[sp ⊖ 16] = v1 /\ W Ⓠ[sp ⊖ 8] = v2.
Proof.
  intros. subst W. unfold wx_frame. rewrite !msub_small by L64.
  repeat split; (rewrite wcpy_read_above by L64); frd.
Qed.

Lemma wx_rd1: ∀ sp mem raddr q n x29 x19 v1 d qq k, 48 <= sp -> sp < 2^64 ->
  raddr < 2^64 -> x19 < 2^64 -> x29 < 2^64 -> v1 < 2^64 ->
  d + 4 * N.of_nat k <= sp - 48 ->
  let W := wmemcpy_proof.wcpy (wx_frame sp mem raddr q n x29 x19 [Ⓠ sp ⊖ 16 := v1]) d qq k in
  W Ⓠ[sp ⊖ 48] = x29 /\ W Ⓠ[sp ⊖ 40] = raddr /\ W Ⓠ[sp ⊖ 32] = x19 /\ W Ⓠ[sp ⊖ 16] = v1.
Proof.
  intros. subst W. unfold wx_frame. rewrite !msub_small by L64.
  repeat split; (rewrite wcpy_read_above by L64); frd.
Qed.

(* the zero word stored at d + 4(n-1) lies below the frame *)
Lemma wx_rd_store: ∀ (W:memory) sp d j a v, 48 <= sp -> sp < 2^64 -> d + 4*j + 4 <= sp - 48 ->
  8 <= a <= 48 -> W Ⓠ[sp ⊖ a] = v -> (W [Ⓓ d + 4*j := 0]) Ⓠ[sp ⊖ a] = v.
Proof.
  intros W sp d j a v H1 H2 H3 H4 RV. rewrite msub_small in RV |- * by L64.
  rewrite getmem_setmem_below by L64. exact RV.
Qed.
