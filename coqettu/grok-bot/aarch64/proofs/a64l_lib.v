(* a64l lemmas: stack stores of strchr (below a64l's frame) preserve the
   agreement predicate a6_ag, and table scans read through it.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith Lia.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokCommon GrokFrame GrokDisj.
From Grok.proofs Require strchr_callees.
From Grok.proofs Require Import a64l_defs.
Import ARM8Notations.
Open Scope N.

(* al runs lia on the whole context: fine here, but scan lemmas use explicit
   clear-ed side goals (a section-context lia there ran out of memory). *)
Ltac al := unfold TBL in *; change (2^64) with 18446744073709551616 in *; lia.

Section L.
  Variables (sp mem raddr x19 x20 x21 x22 x29 p : N).
  Hypotheses (S112: 112 <= sp) (SB: sp < 2^64)
             (TS: TBL + 65 <= sp - 112 \/ sp <= TBL) (PS: p + 6 <= sp - 112 \/ sp <= p) (PB: p + 6 < 2^64).

  Lemma ag_store: ∀ m a len v, sp - 112 <= a -> a + len <= sp - 48 -> 0 < len ->
    a6_ag sp mem raddr x19 x20 x21 x22 x29 p m ->
    a6_ag sp mem raddr x19 x20 x21 x22 x29 p (setmem 64 LittleE len m a v).
  Proof.
    intros m a len v A1 A2 L0 AG. unfold a6_ag in *.    rewrite ?(msub_small 64 sp 48), ?(msub_small 64 sp 40), ?(msub_small 64 sp 32), ?(msub_small 64 sp 24),
            ?(msub_small 64 sp 16), ?(msub_small 64 sp 8) in * by al.    destruct AG as (T & P & Q1 & Q2 & Q3 & Q4 & Q5 & Q6).
    split; [intros i I; rewrite getmem_setmem_disj by al; apply T; exact I|].    split; [intros i I; rewrite getmem_setmem_disj by al; apply P; exact I|].
    repeat split; rewrite getmem_setmem_disj by al; assumption.
  Qed.

  Lemma ag_chr: ∀ m cc, a6_ag sp mem raddr x19 x20 x21 x22 x29 p m ->
    a6_ag sp mem raddr x19 x20 x21 x22 x29 p (strchr_callees.chr_frame (sp ⊖ 48) m 0x13b118 cc (sp ⊖ 48)) /\
    a6_ag sp mem raddr x19 x20 x21 x22 x29 p
      ((strchr_callees.chr_frame (sp ⊖ 48) m 0x13b118 cc (sp ⊖ 48))
         [Ⓠ (sp ⊖ 48) ⊖ 64 := (sp ⊖ 48) ⊖ 32] [Ⓠ (sp ⊖ 48) ⊖ 56 := 0x15ebdc] [Ⓠ (sp ⊖ 48) ⊖ 40 := TBL]).
  Proof.
    intros m cc AG. unfold strchr_callees.chr_frame.
    rewrite (msub_small 64 sp 48) by al.
    rewrite (msub_small 64 (sp - 48) 32), (msub_small 64 (sp - 48) 24), (msub_small 64 (sp - 48) 4),
            (msub_small 64 (sp - 48) 64), (msub_small 64 (sp - 48) 56), (msub_small 64 (sp - 48) 40) by al.
    split; repeat (apply ag_store; [al|al|al|]); exact AG.
  Qed.

  Lemma scan_ag: ∀ m c k, a6_ag sp mem raddr x19 x20 x21 x22 x29 p m -> k <= 64 ->
    strchr_callees.scan m TBL c k -> strchr_callees.scan mem TBL c k.
  Proof.
    intros m c k AG K S i I. destruct AG as (T & _).
    assert (Hi: i <= 64) by (clear -I K; lia).    rewrite <- (T i Hi). apply S; exact I.
  Qed.

  Lemma scan_le64: ∀ m c k, a6_ag sp mem raddr x19 x20 x21 x22 x29 p m -> mem Ⓑ[TBL + 64] = 0 ->
    strchr_callees.scan m TBL c k -> k <= 64.
  Proof.
    intros m c k AG TZ S. destruct (N.le_gt_cases k 64) as [H|H]; [exact H|].
    exfalso. destruct AG as (T & _). destruct (S 64 H) as [S0 _]. apply S0.    rewrite (T 64 (N.le_refl 64)). exact TZ.
  Qed.
  Lemma ag_entry' (W29: x29 < 2^64) (W30: raddr < 2^64) (W19: x19 < 2^64) (W20: x20 < 2^64)
    (W21: x21 < 2^64) (W22: x22 < 2^64):
    a6_ag sp mem raddr x19 x20 x21 x22 x29 p
      (mem [Ⓠ sp ⊖ 48 := x29] [Ⓠ sp ⊖ 40 := raddr] [Ⓠ sp ⊖ 32 := x19] [Ⓠ sp ⊖ 24 := x20]
           [Ⓠ sp ⊖ 16 := x21] [Ⓠ sp ⊖ 8 := x22]).
  Proof.
    unfold a6_ag.
    rewrite (msub_small 64 sp 48), (msub_small 64 sp 40), (msub_small 64 sp 32), (msub_small 64 sp 24),
            (msub_small 64 sp 16), (msub_small 64 sp 8) by al.
    split; [intros i I; rewrite !getmem_setmem_disj by al; reflexivity|].
    split; [intros i I; rewrite !getmem_setmem_disj by al; reflexivity|].
    repeat split; memsimp2; first [reflexivity | apply N.mod_small; assumption].
  Qed.
End L.
