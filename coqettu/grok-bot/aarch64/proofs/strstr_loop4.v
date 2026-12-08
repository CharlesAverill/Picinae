(* strstr: verification condition of the four-byte needle loop (0x15f79c), as its own lemma;
   its three exits are proved in strstr_loop4e/m/a.v so each proof stays within the 8 GB build limit.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith Lia List Bool.
Require Import Picinae_armv8.
From Grok.lifted Require strchr_armv8 strchrnul_armv8 strlen_armv8.
From Grok.lifted Require strstr_armv8.
From Grok.lib Require Import GrokCommon GrokStep GrokCall.
From Grok.proofs Require strchr_callees strchr_proof.
From Grok.proofs Require Import strstr_defs strstr_callees strstr_vc_pre strstr_lib strstr_win strstr_loop4m strstr_loop4a strstr_loop4e.
Import ARM8Notations.
Open Scope N.
Ltac ss_frame := split; [first [reflexivity | apply N.mod_small; assumption]|]; split; [assumption|]; split; [assumption|];
  try (split; [lia|]); split; [split; assumption|].


Ltac keep_bytes := repeat match goal with H: ?T |- _ => lazymatch T with getmem _ _ _ _ _ < 256 => fail | _ => clear H end end.
Ltac ss4_bnd := bbh; keep_bytes; lia.

Ltac ss4_regs0 h i n := try (replace (h + i + 1) with (1 + h + i) by lia); try (replace (h + i + 2) with (2 + h + i) by lia);
  try (replace (h + i + 3) with (3 + h + i) by lia); try (replace (n + 1) with (1 + n) by lia);
  try (replace (n + 2) with (2 + n) by lia); try (replace (n + 3) with (3 + n) by lia);
  first [assumption | reflexivity | lia].
Ltac ss4_regs h i n := first [ assumption | ss4_regs0 h i n ].

(* VC of the 4-byte needle loop (invariant at 0x15f79c) *)
Lemma ss_loop4_vc: ∀ sp mem raddr x29 h n hl nl (s1:store) t
  (HL: slen mem h hl) (NL: slen mem n nl) (S128: 128 <= sp)
  (HS: h + hl + 1 <= sp - 128 \/ sp <= h) (NS: n + nl + 1 <= sp - 128 \/ sp <= n)
  (HB: h + hl < 2^64) (NB: n + nl < 2^64) (HZ: 0 < h) (SB: sp < 2^64)
  (PRE: ∃ i, nl = 4 /\ ss_loop sp mem raddr x29 h n hl nl (s1 V_MEM64) i /\ s1 R_X2 = h + i + 3 /\ s1 R_X0 = mem Ⓑ[h + i] * 2^24 + mem Ⓑ[h + i + 1] * 2^16 + mem Ⓑ[h + i + 2] * 2^8 + mem Ⓑ[h + i + 3] /\ s1 R_X3 = mem Ⓑ[n] * 2^24 + mem Ⓑ[n + 1] * 2^16 + mem Ⓑ[n + 2] * 2^8 + mem Ⓑ[n + 3] /\
             s1 R_SP = sp ⊖ 32 /\ s1 R_X29 = sp ⊖ 32),
  nextinv ss_prog (invs3 sp mem raddr x29 h n hl nl 0 0) (exits3 sp mem raddr x29 h n hl nl 0 0) false ((Addr 0x15f79c, s1) :: t).
Proof.
  intros.
destruct PRE as (i & NL4 & LP & X2 & X0 & X3 & RSP & R29).
  subst nl.
  pose proof LP as (LB & NF & NM & AG).
  destruct AG as (AGh & AGn & A32 & A24 & A8).
  assert (E1: s1 V_MEM64 Ⓑ[3 + h + i] = mem Ⓑ[3 + h + i]).
  { rewrite (byte_idx _ (3 + h + i) (h + (i + 3))) by lia. rewrite (byte_idx mem (3 + h + i) (h + (i + 3))) by lia. apply AGh. lia. }
  arm8_step. arm8_step.
  all: rewrite ?E1 in *.
  - (* cbz taken: end of haystack *)
    apply N.eqb_eq in BC.
    eapply (ss_loop4_end sp mem raddr x29 h n hl i); try exact BC; ss4_regs h i n.
  - arm8_step. arm8_step.
    + (* windows equal *)
      rewrite msub3_eqb in BC0 by ss4_bnd. apply N.eqb_eq in BC0.
      assert (M: matchat mem h n 4 i) by (bbh; apply match4; lia).
      eapply (ss_loop4_match sp mem raddr x29 h n hl i); try exact M; ss4_regs h i n.
    + (* windows differ *)
      rewrite msub3_eqb in BC0 by ss4_bnd. apply N.eqb_neq in BC0. apply N.eqb_neq in BC.
      assert (NM2: ¬ matchat mem h n 4 i).
      { intro M. apply BC0. rewrite (matchat_first mem h n 4 i ltac:(lia) M).
        rewrite (match_inv mem h n 4 i 1 M), (match_inv mem h n 4 i 2 M), (match_inv mem h n 4 i 3 M) by lia. lia. }
      eapply (ss_loop4_adv sp mem raddr x29 h n hl i); try exact NM2; try exact BC; ss4_regs h i n.
Qed.
