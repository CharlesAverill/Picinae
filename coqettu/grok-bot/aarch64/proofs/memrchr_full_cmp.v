(* memrchr (both paths): the CMEQ step of the NEON block (0x15e8bc..0x15e8c8), shared by
   memrchr_vc_vcmp.v and strrchr_vc_vcmp.v.
   Model:   Written by Grok Bot (agent coqettu) and machine-checked by Rocq. *)
From Stdlib Require Import Utf8 NArith Lia List.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokCommon GrokLaneW GrokWords GrokNeon.
From Grok.proofs Require Import memrchr_defs memrchr_lib memrchr_full_defs memrchr_full_lib.
Import ARM8Notations.
Open Scope N.

(* lanes of the key byte cc (the stepped key vector simplifies to these) *)
Lemma mf_lane_cc0: ∀ a, a < 256 -> lane 32 a 0 = a.
Proof. intros a A. unfold lane. rewrite N.mul_0_r, N.shiftr_0_r. apply N.mod_small. lia. Qed.
Lemma mf_lane_ccS: ∀ a k, a < 256 -> k <> 0 -> lane 32 a k = 0.
Proof. intros a k A K. unfold lane. rewrite mf_sh_small0 by (exact A || lia). reflexivity. Qed.

(* the CMEQs: a zero lane means the (zip) lane differs from the key; LZ: the mf_zips facts *)
Ltac mf_cmp_prove cc CC DV :=
  lazymatch goal with |- mf_lanes _ _ _ ?a ?b ?c ?d => mf_name a; mf_name b; mf_name c; mf_name d end;
  unfold mf_lanes; repeat split;
  let H := fresh "H" in intro H;
  match type of H with lane 32 ?v ?i = 0 => is_var v;
    lazymatch goal with Ev: v = _ |- _ => rewrite Ev in H end end; simp_hyp H;
  match type of H with (if lane 32 ?w ?i =? ?c then _ else _) = 0 =>
    let NE := fresh "NB" in assert (NE: lane 32 w i <> c) by (let Q := fresh "Q" in intro Q; rewrite Q, N.eqb_refl in H; discriminate);
    clear H;
    lazymatch goal with L: lane 32 w i = _ |- _ => rewrite L in NE end;
    repeat match type of NE with context [lane 32 cc ?k] =>
      first [ rewrite (mf_lane_cc0 cc CC) in NE | rewrite (mf_lane_ccS cc k CC) in NE by discriminate ] end end;
  mf_ccnorm cc CC; mf_nb_close cc DV.
