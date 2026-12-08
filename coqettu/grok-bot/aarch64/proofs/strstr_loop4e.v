(* strstr: the end-of-haystack exit of the four-byte needle loop, as its own lemma (the loop VC
   is split at the compare so each proof term stays within the 8 GB build limit).
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith Lia List Bool.
Require Import Picinae_armv8.
From Grok.lifted Require strchr_armv8 strchrnul_armv8 strlen_armv8.
From Grok.lifted Require strstr_armv8.
From Grok.lib Require Import GrokCommon GrokStep GrokCall.
From Grok.proofs Require strchr_callees strchr_proof.
From Grok.proofs Require Import strstr_defs strstr_callees strstr_vc_pre strstr_lib strstr_win.
Import ARM8Notations.
Open Scope N.
Ltac ss_frame := split; [first [reflexivity | apply N.mod_small; assumption]|]; split; [assumption|]; split; [assumption|];
  try (split; [lia|]); split; [split; assumption|].


(* haystack ends inside window i: 0x15f7b4 (mov x2,#0) .. ret *)
Lemma ss_loop4_end: ∀ sp mem raddr x29 h n hl i (s:store) t
  (HL: slen mem h hl) (NL: slen mem n 4) (S128: 128 <= sp)
  (HS: h + hl + 1 <= sp - 128 \/ sp <= h) (NS: n + 4 + 1 <= sp - 128 \/ sp <= n)
  (HB: h + hl < 2^64) (NB: n + 4 < 2^64) (HZ: 0 < h) (SB: sp < 2^64)
  (LP: ss_loop sp mem raddr x29 h n hl 4 (s V_MEM64) i)
  (X2: s R_X2 = h + i + 3)
  (X0: s R_X0 = mem Ⓑ[h + i] * 2^24 + mem Ⓑ[h + i + 1] * 2^16 + mem Ⓑ[h + i + 2] * 2^8 + mem Ⓑ[h + i + 3])
  (X3: s R_X3 = mem Ⓑ[n] * 2^24 + mem Ⓑ[n + 1] * 2^16 + mem Ⓑ[n + 2] * 2^8 + mem Ⓑ[n + 3])
  (RSP: s R_SP = sp ⊖ 32) (R29: s R_X29 = sp ⊖ 32)
  (BC: mem Ⓑ[3 + h + i] = 0),
  nextinv ss_prog (invs3 sp mem raddr x29 h n hl 4 0 0) (exits3 sp mem raddr x29 h n hl 4 0 0) true ((Addr 0x15f7b4, s) :: t).
Proof.
  intros.
  pose proof LP as (LB & NF & NM & AG).
  destruct AG as (AGh & AGn & A32 & A24 & A8).
  repeat arm8_step.
  ss_frame. right. split. reflexivity.
  eapply (loop_end sp mem raddr x29 h n hl 4); try eassumption; try lia.
  rewrite (byte_idx mem (h + (i + 4 - 1)) (3 + h + i)) by lia. exact BC.
Qed.
