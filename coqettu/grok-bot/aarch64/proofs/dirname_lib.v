(* dirname frame lemmas: reads of the saved X29/X30/s slots, also after the
   final terminator store, provided the string lies outside the 32-byte frame.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith Lia.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokCommon GrokFrame GrokDisj.
From Grok.proofs Require Import dirname_defs.
Import ARM8Notations.
Open Scope N.

Ltac dnl := change (2^64) with 18446744073709551616 in *; lia.
Ltac dn_unf := unfold dn_M, dn_frame; rewrite ?(msub_small 64 _ 32), ?(msub_small 64 _ 24), ?(msub_small 64 _ 8) by dnl.
Ltac dn_mem := repeat first [ rewrite getmem_setmem by dnl | rewrite getmem_setmem_disj by dnl ];
               try (apply N.mod_small; dnl).

Section L.
  Variables (sp mem raddr x29 p : N).
  Hypotheses (S32: 32 <= sp) (SB: sp < 2^64) (RB: raddr < 2^64) (WB: x29 < 2^64) (PB: p < 2^64).
  Lemma dn_x30: dn_M sp mem raddr x29 p Ⓠ[sp ⊖ 24] = raddr.
  Proof. rewrite (msub_small 64 _ 24) by dnl. dn_unf. dn_mem. Qed.
  Lemma dn_x29: dn_M sp mem raddr x29 p Ⓠ[sp ⊖ 32] = x29.
  Proof. rewrite (msub_small 64 _ 32) by dnl. dn_unf. dn_mem. Qed.
  Lemma dn_x0: dn_M sp mem raddr x29 p Ⓠ[sp ⊖ 8] = p.
  Proof. rewrite (msub_small 64 _ 8) by dnl. dn_unf. dn_mem. Qed.
  Lemma dn_x30z: ∀ b v, b + 1 <= sp - 32 \/ sp <= b -> b < 2^64 ->
    (dn_M sp mem raddr x29 p [Ⓑ b := v]) Ⓠ[sp ⊖ 24] = raddr.
  Proof. intros b v H H1. rewrite (msub_small 64 _ 24) by dnl. rewrite getmem_setmem_disj by dnl.
    rewrite <- (msub_small 64 sp 24) by dnl. apply dn_x30. Qed.
  Lemma dn_x29z: ∀ b v, b + 1 <= sp - 32 \/ sp <= b -> b < 2^64 ->
    (dn_M sp mem raddr x29 p [Ⓑ b := v]) Ⓠ[sp ⊖ 32] = x29.
  Proof. intros b v H H1. rewrite (msub_small 64 _ 32) by dnl. rewrite getmem_setmem_disj by dnl.
    rewrite <- (msub_small 64 sp 32) by dnl. apply dn_x29. Qed.
  Lemma dn_byte: ∀ b, b + 1 <= sp - 32 \/ sp <= b -> b < 2^64 -> dn_M sp mem raddr x29 p Ⓑ[b] = mem Ⓑ[b].
  Proof. intros b H H1. dn_unf. dn_mem. reflexivity. Qed.
End L.
