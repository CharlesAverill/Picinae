(* strcasestr lemmas: the frame stores and strncasecmp's frame (below
   strcasestr's) preserve the agreement predicate cs_ag; string facts read
   through it.  Full header is in strcasestr_proof.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith Lia.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokCommon GrokFrame GrokDisj.
From Grok.proofs Require Import tolower_proof strcasecmp_proof strncasecmp_proof.
From Grok.proofs Require Import strcasestr_defs.
Import ARM8Notations.
Open Scope N.

Ltac cl := change (2^64) with 18446744073709551616 in *; lia.

Section L.
  Variables (sp mem raddr x19 x20 x21 x29 h nd Lh Ln : N).
  Hypotheses (S112: 112 <= sp) (SB: sp < 2^64) (BH: h + Lh < sp - 112) (BN: nd + Ln < sp - 112).

  Lemma M0_byte: ∀ a, a < sp - 112 ->
    cs_M0 sp mem raddr x19 x20 x29 Ⓑ[a] = mem Ⓑ[a].
  Proof.
    intros a A. unfold cs_M0.
    rewrite (msub_small 64 sp 48), (msub_small 64 sp 40), (msub_small 64 sp 32), (msub_small 64 sp 24) by cl.
    rewrite !getmem_setmem_disj by cl. reflexivity.
  Qed.

  Lemma ag_M1 (W29: x29 < 2^64) (W30: raddr < 2^64) (W19: x19 < 2^64) (W20: x20 < 2^64) (W21: x21 < 2^64):
    cs_ag sp mem raddr x19 x20 x21 x29 h nd Lh Ln (cs_M0 sp mem raddr x19 x20 x29 [Ⓠ sp ⊖ 16 := x21]).
  Proof.
    unfold cs_ag, cs_M0.
    rewrite (msub_small 64 sp 48), (msub_small 64 sp 40), (msub_small 64 sp 32), (msub_small 64 sp 24),
            (msub_small 64 sp 16) by cl.
    split; [intros j J; rewrite !getmem_setmem_disj by cl; reflexivity|].
    split; [intros j J; rewrite !getmem_setmem_disj by cl; reflexivity|].
    repeat split; memsimp2; first [reflexivity | apply N.mod_small; assumption].
  Qed.

  Lemma M0_q (W29: x29 < 2^64) (W30: raddr < 2^64) (W19: x19 < 2^64) (W20: x20 < 2^64):
    cs_M0 sp mem raddr x19 x20 x29 Ⓠ[sp ⊖ 48] = x29 /\ cs_M0 sp mem raddr x19 x20 x29 Ⓠ[sp ⊖ 40] = raddr /\
    cs_M0 sp mem raddr x19 x20 x29 Ⓠ[sp ⊖ 32] = x19 /\ cs_M0 sp mem raddr x19 x20 x29 Ⓠ[sp ⊖ 24] = x20.
  Proof.
    unfold cs_M0.
    rewrite (msub_small 64 sp 48), (msub_small 64 sp 40), (msub_small 64 sp 32), (msub_small 64 sp 24) by cl.
    repeat split; memsimp2; first [reflexivity | apply N.mod_small; assumption].
  Qed.

  Lemma ag_store: ∀ m a len v, sp - 112 <= a -> a + len <= sp - 48 -> 0 < len ->
    cs_ag sp mem raddr x19 x20 x21 x29 h nd Lh Ln m ->
    cs_ag sp mem raddr x19 x20 x21 x29 h nd Lh Ln (setmem 64 LittleE len m a v).
  Proof.
    intros m a len v A1 A2 L0 AG. unfold cs_ag in *.
    rewrite (msub_small 64 sp 48), (msub_small 64 sp 40), (msub_small 64 sp 32), (msub_small 64 sp 24),
            (msub_small 64 sp 16) in * by cl.
    destruct AG as (T & P & Q1 & Q2 & Q3 & Q4 & Q5).
    split; [intros j J; rewrite getmem_setmem_disj by cl; apply T; exact J|].
    split; [intros j J; rewrite getmem_setmem_disj by cl; apply P; exact J|].
    repeat split; rewrite getmem_setmem_disj by cl; assumption.
  Qed.

  Lemma ag_ncase: ∀ m r a b c d e f,
    cs_ag sp mem raddr x19 x20 x21 x29 h nd Lh Ln m ->
    cs_ag sp mem raddr x19 x20 x21 x29 h nd Lh Ln (ncase_frame (sp ⊖ 48) m r a b c d e f).
  Proof.
    intros until f. intro AG. unfold ncase_frame.
    rewrite (msub_small 64 sp 48) by cl.
    repeat (apply ag_store; [cl|cl|cl|]). exact AG.
  Qed.

  Lemma ag_pre: ∀ m i, cs_ag sp mem raddr x19 x20 x21 x29 h nd Lh Ln m -> i < Lh ->
    nilfree mem h Lh -> nilfree mem nd Ln -> mem Ⓑ[h + Lh] = 0 -> mem Ⓑ[nd + Ln] = 0 ->
    strncasecmp_pre (sp ⊖ 48) m (h + i) nd (Lh - i) Ln.
  Proof.
    intros m i AG I NFH NFN ZH ZN. destruct AG as (T & P & _).
    rewrite (msub_small 64 sp 48) by cl.
    unfold strncasecmp_pre.
    split. intros j J. rewrite <- N.add_assoc, (T (i + j)) by (clear - J I; lia). apply NFH. clear - J I; lia.
    split. replace (h + i + (Lh - i)) with (h + Lh) by (clear - I; lia). rewrite (T Lh (N.le_refl _)). exact ZH.
    split. intros j J. rewrite (P j) by (clear - J; lia). apply NFN. exact J.
    split. rewrite (P Ln (N.le_refl _)). exact ZN.
    split. clear - S112; lia. split. clear - SB; lia.
    split. clear - BH I; lia. clear - BN; lia.
  Qed.
End L.
