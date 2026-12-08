(* strcasestr lemmas: 32-bit difference is zero iff equal; strncasecmp's
   result read through the agreement predicate.  Full header in strcasestr_proof.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith Lia.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokCommon.
From Grok.proofs Require Import tolower_proof strcasecmp_proof strncasecmp_proof.
From Grok.proofs Require Import strcasestr_defs.
Import ARM8Notations.
Open Scope N.

Lemma msub32_0: ∀ x y, x < 2^32 -> y < 2^32 -> (msub 32 x y = 0 <-> x = y).
Proof.
  intros x y X Y. unfold msub. rewrite (N.mod_small y) by exact Y.
  change (2^32) with 4294967296 in *.
  destruct (N.le_gt_cases y x) as [H|H].
  - replace (x + (4294967296 - y)) with ((x - y) + 1 * 4294967296) by lia.
    rewrite N.mod_add by discriminate. rewrite N.mod_small by lia. lia.
  - rewrite N.mod_small by lia. lia.
Qed.

Lemma ncres_ag: ∀ sp mem raddr x19 x20 x21 x29 h nd Lh Ln m i r,
  cs_ag sp mem raddr x19 x20 x21 x29 h nd Lh Ln m -> i <= Lh -> mem Ⓑ[h + Lh] = 0 -> mem Ⓑ[nd + Ln] = 0 ->
  ncres m (h + i) nd Ln r -> ncres mem (h + i) nd Ln r.
Proof.
  intros until r. intros AG IL ZH ZN NC.
  destruct NC as (k & KL & CE & NS & RE). destruct AG as (T & P & _).
  assert (KB: k <= Lh - i).
  { destruct (N.le_gt_cases k (Lh - i)) as [H|H]; [exact H|]. exfalso.
    destruct (CE (Lh - i) H) as [C _]. apply C.
    replace (h + i + (Lh - i)) with (h + Lh) by (clear - IL; lia). rewrite (T Lh (N.le_refl _)). exact ZH. }
  assert (BH': ∀ j, j <= k -> m Ⓑ[h + i + j] = mem Ⓑ[h + i + j]).
    intros j J. rewrite <- N.add_assoc. apply T. clear - J KB IL; lia.
  assert (BN': ∀ j, j <= k -> m Ⓑ[nd + j] = mem Ⓑ[nd + j]).
    intros j J. apply P. clear - J KL; lia.
  exists k. split. exact KL.
  split. intros j J. rewrite <- (BH' j), <- (BN' j) by (clear - J; lia). apply CE; exact J.
  split. unfold nstop in *. rewrite <- (BH' k), <- (BN' k) by lia. exact NS.
  rewrite <- (BH' k), <- (BN' k) by lia. exact RE.
Qed.
