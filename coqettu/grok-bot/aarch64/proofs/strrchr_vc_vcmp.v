(* strrchr_vc_vcmp.v — memrchr's NEON block inside strrchr, part 3: 0x15e8bc .. 0x15e8c8 (cmeq); establishes mrf_vcmp at 0x15e8cc
   Split out of strrchr_proof.v so that each proof term is checked on its own (the single
   NEON-block VC ran out of memory at 8 GB in Qed).  Steps rr_opt = GrokPilOpt.opt_prog orr_fuse rr_prog.
   Model:   Written by Grok Bot (agent coqettu) and machine-checked by Rocq. *)
From Stdlib Require Import Utf8 NArith Lia List.
Require Import Picinae_armv8.
From Grok.lifted Require strrchr_armv8 memrchr_armv8 strlen_armv8.
From Grok.lib Require Import GrokCommon GrokStep GrokPilOpt GrokLaneW GrokWords GrokNeon.
From Grok.proofs Require Import memrchr_defs memrchr_lib memrchr_full_defs memrchr_full_lib memrchr_full_cmp.
From Grok.proofs Require Import strrchr_defs.
Import ARM8Notations.
Open Scope N.

Lemma strrchr_vc_vcmp: ∀ sp mem raddr x19 x29 p c n s1 t
    (MDL1: models arm8typctx s1)
    (PRE: mrf_vzip sp (rr_mem sp mem raddr x19 x29 c) raddr x19 x29 p (c mod 2^32) n s1),
  nextinv rr_opt (invs1 sp mem raddr x19 x29 p c n) (exits1 sp mem raddr x19 x29 p c n)
          false ((Addr 0x15e8bc, s1)::t).
Proof.
  intros. destruct PRE as (j & N15 & JB & X2 & X4 & X3 & Z28 & Z23 & Z22 & Z25 & Z27 & X0 & X1 & PP & PN & NM & LZ & MEM & SP & X30 & X19 & X29).
  pose proof (mf_divfacts n) as DV.
  match goal with NM: nomatch_above _ _ (c8 ?C) _ _ |- _ => remember (c8 C) as cc eqn:ECC end.
  assert (CC: cc < 256) by (subst cc; unfold c8; apply N.mod_lt; discriminate).
  unfold mf_zips in LZ; repeat match type of LZ with _ /\ _ => let L := fresh "L" in destruct LZ as (L & LZ) end.
  once arm8_step. once genall. repeat (once arm8_step; once genall).
  (* genall named the framed memory term rr_mem ...; undo that *)
  try match goal with E: ?z = rr_mem _ _ _ _ _ _ |- _ => subst z end.
  (* genall named the key vector (Z25); put it back so the compared lanes simplify to cc *)
  repeat match goal with E: ?z = cc << 96 .| _ |- _ => is_var z; subst z end.
  exists j. rewrite <- ECC. repeat match goal with |- _ /\ _ => split end; try reflexivity; try assumption.
  all: try (rewrite X4; clear - N15; lia).
  all: try (mf_cmp_prove cc CC DV).
Qed.
