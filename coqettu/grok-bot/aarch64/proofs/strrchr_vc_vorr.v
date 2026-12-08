(* strrchr_vc_vorr.v — memrchr's NEON block, second half: 0x15e8cc (orr, fused by GrokPilOpt) .. 0x15e8dc (fmov); establishes mrf_vcheck at 0x15e8e0, inside strrchr's invariant family (level 1, framed memory rr_mem)
   Split out of strrchr_proof.v so that each proof term is checked on its own (the single
   NEON-block VC ran out of memory at 8 GB in Qed).  Steps rr_opt = GrokPilOpt.opt_prog orr_fuse rr_prog.
   Model:   Written by Grok Bot (agent coqettu) and machine-checked by Rocq. *)
From Stdlib Require Import Utf8 NArith Lia List.
Require Import Picinae_armv8.
From Grok.lifted Require strrchr_armv8 memrchr_armv8 strlen_armv8.
From Grok.lib Require Import GrokCommon GrokStep GrokPilOpt GrokLaneW GrokWords GrokNeon.
From Grok.proofs Require Import memrchr_defs memrchr_lib memrchr_full_defs memrchr_full_lib.
From Grok.proofs Require Import strrchr_defs.
Import ARM8Notations.
Open Scope N.

Lemma strrchr_vc_vorr: ∀ sp mem raddr x19 x29 p c n s1 t
    (MDL1: models arm8typctx s1)
    (PRE: mrf_vcmp sp (rr_mem sp mem raddr x19 x29 c) raddr x19 x29 p (c mod 2^32) n s1),
  nextinv rr_opt (invs1 sp mem raddr x19 x29 p c n) (exits1 sp mem raddr x19 x29 p c n)
          false ((Addr 0x15e8cc, s1)::t).
Proof.
  intros. destruct PRE as (j & N15 & JB & X2 & X4 & X3 & Z28 & Z23 & Z22 & Z25 & Z27 & X0 & X1 & PP & PN & NM & LN & MEM & SP & X30 & X19 & X29).
  pose proof (mf_divfacts n) as DV.
  match goal with NM: nomatch_above _ _ (c8 ?C) _ _ |- _ => remember (c8 C) as cc eqn:ECC end.
  assert (CC: cc < 256) by (subst cc; unfold c8; apply N.mod_lt; discriminate).
  once arm8_step. once genall. repeat (once arm8_step; once genall).
  try match goal with E: ?z = rr_mem _ _ _ _ _ _ |- _ => subst z end.
  match goal with NM: nomatch_above ?M _ _ _ _ |- context [?z mod 2^64 = 0 -> _] =>
    assert (NB16: z mod 2^64 = 0 -> nomatch_above M p cc (n - 16 * j - 16) n);
    [ let H5 := fresh "H5" in intro H5; mf_bytes z H5;
      eapply nomatch_block with (b := p + n - 16 - 16 * j); [clear - JB DV; lia | clear - JB DV PP; lia | | exact NM];
      mf_block16_lanes LN
    | ] end.
  subst cc.
  exists j. repeat match goal with |- _ /\ _ => split end; try reflexivity; try assumption.
  all: rewrite X4; clear - N15; lia.
Qed.
