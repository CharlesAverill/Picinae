(* strstr lemmas: stack stores below strstr's frame preserve ss_ag; strchr's scan
   reads the original strings; window (packed big-endian byte) arithmetic.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith Lia.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokCommon GrokFrame GrokDisj.
From Grok.proofs Require strchr_callees.
From Grok.proofs Require Import strstr_defs.
Import ARM8Notations.
Open Scope N.

Ltac al := change (2^64) with 18446744073709551616 in *; lia.

Lemma byte_lt: ∀ m a, m Ⓑ[a] < 256.
Proof. intros. apply (getmem_bound 64 LittleE 1). Qed.

Lemma win2_inj: ∀ a b c d, a < 256 -> b < 256 -> c < 256 -> d < 256 ->
  a * 2^8 + b = c * 2^8 + d -> a = c /\ b = d.
Proof. intros. lia. Qed.

Lemma win3_inj: ∀ a b c d e f, a < 256 -> b < 256 -> c < 256 -> d < 256 -> e < 256 -> f < 256 ->
  a * 2^24 + b * 2^16 + c * 2^8 = d * 2^24 + e * 2^16 + f * 2^8 -> a = d /\ b = e /\ c = f.
Proof. intros. lia. Qed.

Lemma win4_inj: ∀ a b c d e f g k, a < 256 -> b < 256 -> c < 256 -> d < 256 ->
  e < 256 -> f < 256 -> g < 256 -> k < 256 ->
  a * 2^24 + b * 2^16 + c * 2^8 + d = e * 2^24 + f * 2^16 + g * 2^8 + k -> a = e /\ b = f /\ c = g /\ d = k.
Proof. intros. lia. Qed.

Lemma matchat_iff: ∀ m h n nl i, matchat m h n nl i <-> ∀ j, j < nl -> m Ⓑ[h + i + j] = m Ⓑ[n + j].
Proof. reflexivity. Qed.

Lemma matchat_first: ∀ m h n nl i, 0 < nl -> matchat m h n nl i -> m Ⓑ[h + i] = m Ⓑ[n].
Proof.
  intros m h n nl i NZ M. specialize (M 0 NZ). rewrite !N.add_0_r in M. exact M.
Qed.

Lemma slen_unique: ∀ m p l l', slen m p l -> slen m p l' -> l = l'.
Proof.
  intros m p l l' [N1 Z1] [N2 Z2].
  destruct (N.lt_trichotomy l l') as [LT|[EQ|GT]]; [|exact EQ|].
  - exfalso. apply (N2 l LT). exact Z1.
  - exfalso. apply (N1 l' GT). exact Z2.
Qed.

Lemma nilfree_slen_ge: ∀ m p l k, slen m p l -> nilfree m p k -> k <= l.
Proof.
  intros m p l k [N1 Z1] NF. destruct (N.le_gt_cases k l) as [H|H]; [exact H|].
  exfalso. apply (NF l H). exact Z1.
Qed.

Section L.
  Variables (sp mem raddr x29 h n hl nl : N).
  Hypotheses (S128: 128 <= sp) (SB: sp < 2^64)
             (HS: h + hl + 1 <= sp - 128 \/ sp <= h) (NS: n + nl + 1 <= sp - 128 \/ sp <= n)
             (HB: h + hl < 2^64) (NB: n + nl < 2^64).

  Lemma ag_store: ∀ m a len v, sp - 128 <= a -> a + len <= sp - 32 -> 0 < len ->
    ss_ag sp mem raddr x29 h n hl nl m -> ss_ag sp mem raddr x29 h n hl nl (setmem 64 LittleE len m a v).
  Proof.
    intros m a len v A1 A2 L0 AG. unfold ss_ag in *.
    rewrite ?(msub_small 64 sp 32), ?(msub_small 64 sp 24), ?(msub_small 64 sp 8) in * by al.
    destruct AG as (T & P & Q1 & Q2 & Q3).
    split; [intros i I; rewrite getmem_setmem_disj by al; apply T; exact I|].
    split; [intros i I; rewrite getmem_setmem_disj by al; apply P; exact I|].
    repeat split; rewrite getmem_setmem_disj by al; assumption.
  Qed.

  Lemma ag_chr: ∀ m cc, ss_ag sp mem raddr x29 h n hl nl m ->
    ss_ag sp mem raddr x29 h n hl nl (strchr_callees.chr_frame (sp ⊖ 32) m 0x15f6a8 cc (sp ⊖ 32)) /\
    ss_ag sp mem raddr x29 h n hl nl
      ((strchr_callees.chr_frame (sp ⊖ 32) m 0x15f6a8 cc (sp ⊖ 32))
         [Ⓠ (sp ⊖ 32) ⊖ 64 := (sp ⊖ 32) ⊖ 32] [Ⓠ (sp ⊖ 32) ⊖ 56 := 0x15ebdc] [Ⓠ (sp ⊖ 32) ⊖ 40 := h]).
  Proof.
    intros m cc AG. unfold strchr_callees.chr_frame.
    rewrite (msub_small 64 sp 32) by al.
    rewrite (msub_small 64 (sp - 32) 32), (msub_small 64 (sp - 32) 24), (msub_small 64 (sp - 32) 4),
            (msub_small 64 (sp - 32) 64), (msub_small 64 (sp - 32) 56), (msub_small 64 (sp - 32) 40) by al.
    split; repeat (apply ag_store; [al|al|al|]); exact AG.
  Qed.

  Lemma ag_entry (W29: x29 < 2^64) (W30: raddr < 2^64) (WN: n < 2^64):
    ss_ag sp mem raddr x29 h n hl nl (mem [Ⓠ sp ⊖ 32 := x29] [Ⓠ sp ⊖ 24 := raddr] [Ⓠ sp ⊖ 8 := n]).
  Proof.
    unfold ss_ag.
    rewrite (msub_small 64 sp 32), (msub_small 64 sp 24), (msub_small 64 sp 8) by al.
    split; [intros i I; rewrite !getmem_setmem_disj by al; reflexivity|].
    split; [intros i I; rewrite !getmem_setmem_disj by al; reflexivity|].
    repeat split; memsimp2; first [reflexivity | apply N.mod_small; assumption].
  Qed.

  Lemma ag_h: ∀ m i, ss_ag sp mem raddr x29 h n hl nl m -> i <= hl -> m Ⓑ[h + i] = mem Ⓑ[h + i].
  Proof. intros m i AG I. apply (proj1 AG). exact I. Qed.
  Lemma ag_n: ∀ m i, ss_ag sp mem raddr x29 h n hl nl m -> i <= nl -> m Ⓑ[n + i] = mem Ⓑ[n + i].
  Proof. intros m i AG I. apply (proj1 (proj2 AG)). exact I. Qed.

  Lemma scan_le: ∀ m c k, ss_ag sp mem raddr x29 h n hl nl m -> slen mem h hl ->
    strchr_callees.scan m h c k -> k <= hl.
  Proof.
    intros m c k AG [_ Z] S. destruct (N.le_gt_cases k hl) as [H|H]; [exact H|].
    exfalso. destruct (S hl H) as [S0 _]. apply S0. rewrite (ag_h m hl AG (N.le_refl _)). exact Z.
  Qed.
End L.
