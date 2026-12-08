(* strstr: verification condition of the three-byte needle loop, as its own lemma
   (one file per loop keeps Rocq's memory below the 8 GB build limit).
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

(* VC of the 3-byte needle loop (invariant at 0x15f768) *)
Lemma ss_loop3_vc: ∀ sp mem raddr x29 h n hl nl (s1:store) t
  (HL: slen mem h hl) (NL: slen mem n nl) (S128: 128 <= sp)
  (HS: h + hl + 1 <= sp - 128 \/ sp <= h) (NS: n + nl + 1 <= sp - 128 \/ sp <= n)
  (HB: h + hl < 2^64) (NB: n + nl < 2^64) (HZ: 0 < h) (SB: sp < 2^64)
  (PRE: ∃ i, nl = 3 /\ ss_loop sp mem raddr x29 h n hl nl (s1 V_MEM64) i /\ s1 R_X2 = h + i + 2 /\ s1 R_X0 = mem Ⓑ[h + i] * 2^24 + mem Ⓑ[h + i + 1] * 2^16 + mem Ⓑ[h + i + 2] * 2^8 /\ s1 R_X5 = mem Ⓑ[n] * 2^24 + mem Ⓑ[n + 1] * 2^16 + mem Ⓑ[n + 2] * 2^8 /\
             s1 R_SP = sp ⊖ 32 /\ s1 R_X29 = sp ⊖ 32),
  nextinv ss_prog (invs3 sp mem raddr x29 h n hl nl 0 0) (exits3 sp mem raddr x29 h n hl nl 0 0) false ((Addr 0x15f768, s1) :: t).
Proof.
  intros.
destruct PRE as (i & NL3 & LP & X2 & X0 & X5 & RSP & R29).
  subst nl.
  pose proof LP as (LB & NF & NM & AG).
  destruct AG as (AGh & AGn & A32 & A24 & A8).
  assert (E1: s1 V_MEM64 Ⓑ[2 + h + i] = mem Ⓑ[2 + h + i]).
  { rewrite (byte_idx _ (2 + h + i) (h + (i + 2))) by lia. rewrite (byte_idx mem (2 + h + i) (h + (i + 2))) by lia. apply AGh. lia. }
  repeat arm8_step.
  all: rewrite ?E1 in *.
  + ss_frame. right. split. reflexivity.
    eapply (loop_end sp mem raddr x29 h n hl 3); try eassumption; try lia.
    rewrite (byte_idx mem (h + (i + 3 - 1)) (2 + h + i)) by lia. apply N.eqb_eq. exact BC.
  + ss_frame. left. exists i.
    rewrite msub2_eqb in BC0 by (bb; bbh; lia). apply N.eqb_eq in BC0.
    assert (M: matchat mem h n 3 i) by (bbh; apply match3; lia).
    split; [|split; [exact M|split; [exact NM|]]].
    eapply loop_found; try eassumption; lia.
    apply N.mod_small. lia.
  + exists (i + 1).
    rewrite msub2_eqb in BC0 by (bb; bbh; lia). apply N.eqb_neq in BC0. apply N.eqb_neq in BC.
    assert (NM2: ¬ matchat mem h n 3 i).
    { intro M. apply BC0. rewrite (matchat_first mem h n 3 i ltac:(lia) M).
      rewrite (match_inv mem h n 3 i 1 M), (match_inv mem h n 3 i 2 M) by lia. lia. }
    assert (LP': ss_loop sp mem raddr x29 h n hl 3 (s1 V_MEM64) (i + 1)).
    { eapply loop_adv; try eassumption; try lia. rewrite (byte_idx mem (h + (i + 3 - 1)) (2 + h + i)) by lia. exact BC. }
    pose proof LP' as (LB' & _).
    assert (E2: s1 V_MEM64 Ⓑ[3 + h + i] = mem Ⓑ[3 + h + i]).
    { rewrite (byte_idx _ (3 + h + i) (h + (i + 3))) by lia. rewrite (byte_idx mem (3 + h + i) (h + (i + 3))) by lia. apply AGh. lia. }
    split. reflexivity. split. exact LP'. split. rewrite N.mod_small by lia. lia.
    split. rewrite E2, lor_byte2, N.shiftl_mul_pow2 by apply byte_lt.
      rewrite (byte_idx mem (h + (i + 1)) (1 + h + i)) by lia. rewrite (byte_idx mem (h + (i + 1) + 1) (2 + h + i)) by lia.
      rewrite (byte_idx mem (h + (i + 1) + 2) (3 + h + i)) by lia. lia.
    split. first [reflexivity | lia]. split; assumption.
Qed.
