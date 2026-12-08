(* strcasestr: strlen's and strncasecmp's whole proofs transferred into the
   strcasestr invariant family.  Full header is in strcasestr_proof.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith Lia List.
From Stdlib Require Import FunctionalExtensionality.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokProgSubset.
From Grok.lifted Require strlen_armv8 strncasecmp_armv8 tolower_armv8.
From Grok.lifted Require strcasestr_armv8.
From Grok.lib Require Import GrokCommon GrokStep GrokCall GrokKeep.
From Grok.proofs Require strlen_proof.
From Grok.proofs Require Import tolower_proof strcasecmp_proof strncasecmp_proof.
From Grok.proofs Require Import strcasestr_defs strcasestr_callees.
Import ARM8Notations.
Open Scope N.

Ltac oc_cs := match goal with |- context [cs_invs ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?a9 ?a10 ?a11 ?a12 ?a13 ?T ?I ?P ?NI ?s1 ?a] =>
  let F := fresh "F" in let b := fresh "b" in let m := fresh "m" in
  destruct (cs_invs a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 T I P NI s1 a) as [[b m]|] eqn:F;
  [apply cs_lv in F; subst m; destruct b; reflexivity | reflexivity] end.
Ltac oc_sl IL := match goal with |- context [strlen_proof.invs ?b1 ?b2 ?b3 ?b4 ?T ?I ?P ?NI ?s1 ?a] =>
  let F := fresh "F" in let G := fresh "G" in let b := fresh "b" in let m := fresh "m" in
  destruct (strlen_proof.invs b1 b2 b3 b4 T I P NI s1 a) as [[b m]|] eqn:F;
  [ apply sl_lv in F; destruct F as [F G]; subst m; destruct b;
    [ first [reflexivity | (rewrite (G eq_refl) in IL; vm_compute in IL; discriminate IL)] | reflexivity ]
  | reflexivity ] end.
Ltac oc_nc IL := match goal with |- context [ninvs ?c1 ?c2 ?c3 ?c4 ?c5 ?c6 ?c7 ?c8 ?c9 ?c10 ?c11 ?c12 ?T ?I ?P ?NI ?s1 ?a] =>
  let F := fresh "F" in let G := fresh "G" in let b := fresh "b" in let m := fresh "m" in
  destruct (ninvs c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 T I P NI s1 a) as [[b m]|] eqn:F;
  [ apply nc_lv in F; destruct F as [F G]; subst m; destruct b;
    [ first [reflexivity | (destruct (G eq_refl) as [E|E]; rewrite E in IL; vm_compute in IL; discriminate IL)] | reflexivity ]
  | reflexivity ] end.
Ltac other_cases IL :=
  match goal with |- context [cs_rng ?a] => let C := fresh "C" in destruct (cs_rng a) eqn:C end;
  [ oc_cs
  | match goal with |- context [sl_rng ?a] => let C := fresh "C" in destruct (sl_rng a) eqn:C end;
    [ oc_sl IL | oc_nc IL ] ].

Theorem strlen_correct_in_cs:
  ∀ sp mem raddr x19 x20 x21 x22 x23 x29 h nd Lh Ln mc i s t xs'
    (ENTRY: startof t xs' = (Addr 0x15efa8, s)) (MDL: models arm8typctx s)
    (SP: s R_SP = sp ⊖ 48) (MEM: s V_MEM64 = cs_M0 sp mem raddr x19 x20 x29) (X30: s R_X30 = 0x15eb40)
    (X0: s R_X0 = nd) (K: keepl_st (cs_KS sp x21 x22 x23 h nd) s),
  satisfies_all cs_prog (invs0 sp mem raddr x19 x20 x21 x22 x23 x29 h nd Lh Ln mc i)
                        (exits0 sp mem raddr x19 x20 x21 x22 x23 x29 h nd Lh Ln mc i) (xs'::t).
Proof.
  intros.
  set (SLI := strlen_proof.invs (sp ⊖ 48) (cs_M0 sp mem raddr x19 x20 x29) 0x15eb40 nd).
  assert (XE: exits0 sp mem raddr x19 x20 x21 x22 x23 x29 h nd Lh Ln mc i = make_exits 0 strlen_armv8.strlen_armv8 SLI).
  { extensionality tt. destruct tt as [|[[a|i0] s1] t1]; try reflexivity.
    unfold exits0, make_exits. destruct (strlen_armv8.strlen_armv8 s1 a) as [insn|] eqn:IL.
    - rewrite (cs_contains0 _ _ _ IL). unfold invs. destruct (sl_rng_sl _ _ _ IL) as [R1 R2]. rewrite R1, R2. reflexivity.
    - destruct (cs_prog s1 a) eqn:IL2; [|reflexivity].
      unfold invs. other_cases IL. }
  unfold invs0. rewrite XE.
  apply satisfies_all_transfer with (p1 := strlen_armv8.strlen_armv8)
    (I1 := keepl_invs (make_invs 0 strlen_armv8.strlen_armv8 SLI) (cs_KS sp x21 x22 x23 h nd)).
  - exact cs_contains0.
  - intros a s1 t1 _ N0. unfold keepl_invs, make_invs. rewrite N0. reflexivity.
  - intros a s1 t1 H N0. unfold make_exits in H. rewrite N0 in H. discriminate H.
  - intros a s1 t1 insn IL. clear - IL. unfold keepl_invs, keepl_head, make_invs.
    rewrite (cs_contains0 _ _ _ IL), IL. unfold invs. destruct (sl_rng_sl _ _ _ IL) as [R1 R2]. rewrite R1, R2.
    unfold strlen_armv8.strlen_armv8 in IL.
    destruct a as [|q0]; [discriminate IL|]. repeat (destruct q0 as [q0|q0|]; try discriminate IL); reflexivity.
  - reflexivity.
  - reflexivity.
  - apply (satisfies_all_keepl _ _ _ (cs_KS sp x21 x22 x23 h nd) (cs_noassign sp x21 x22 x23 h nd) xs' t).
    + match goal with |- keepl_st _ (snd ?x) => replace x with (Addr 0x15efa8, s) by (symmetry; exact ENTRY) end.
      exact K.
    + intros xs1 t1 START. assert (START2: startof t1 xs1 = (Addr 0x15efa8, s)) by (rewrite START; exact ENTRY). clear START.
      eapply strlen_proof.strlen_partial_correctness; try eassumption. apply prog_subset_refl.
Qed.

Theorem ncase_correct_in_cs:
  ∀ sp mem raddr x19 x20 x21 x22 x23 x29 h nd Lh Ln mc i Lp s t xs'
    (PRE0: strncasecmp_pre (sp ⊖ 48) mc (h + i) nd Lp Ln)
    (ENTRY: startof t xs' = (Addr 0x15f004, s)) (MDL: models arm8typctx s)
    (SP: s R_SP = sp ⊖ 48) (MEM: s V_MEM64 = mc) (X30: s R_X30 = 0x15eb64)
    (X0: s R_X0 = h + i) (X1: s R_X1 = nd) (X2: s R_X2 = Ln)
    (X19: s R_X19 = h + i) (X20: s R_X20 = nd) (X21: s R_X21 = Ln) (X22: s R_X22 = x22) (X23: s R_X23 = x23)
    (X29: s R_X29 = sp ⊖ 48),
  satisfies_all cs_prog (invs1 sp mem raddr x19 x20 x21 x22 x23 x29 h nd Lh Ln mc i)
                        (exits1 sp mem raddr x19 x20 x21 x22 x23 x29 h nd Lh Ln mc i) (xs'::t).
Proof.
  intros.
  set (NI := ninvs (sp ⊖ 48) mc 0x15eb64 (h + i) nd Ln (h + i) nd Ln x22 x23 (sp ⊖ 48)).
  assert (XE: exits1 sp mem raddr x19 x20 x21 x22 x23 x29 h nd Lh Ln mc i = make_exits 1 strncasecmp_prog NI).
  { extensionality tt. destruct tt as [|[[a|i0] s1] t1]; try reflexivity.
    unfold exits1, make_exits. destruct (strncasecmp_prog s1 a) as [insn|] eqn:IL.
    - rewrite (cs_containsN _ _ _ IL). unfold invs. destruct (nc_rng _ _ _ IL) as [R1 R2]. rewrite R1, R2. reflexivity.
    - destruct (cs_prog s1 a) eqn:IL2; [|reflexivity].
      unfold invs. other_cases IL. }
  unfold invs1. rewrite XE.
  apply satisfies_all_transfer with (p1 := strncasecmp_prog) (I1 := make_invs 1 strncasecmp_prog NI).
  - exact cs_containsN.
  - intros a s1 t1 _ N0. unfold make_invs. rewrite N0. reflexivity.
  - intros a s1 t1 H N0. unfold make_exits in H. rewrite N0 in H. discriminate H.
  - intros a s1 t1 insn IL. unfold make_invs. rewrite (cs_containsN _ _ _ IL), IL.
    unfold invs. destruct (nc_rng _ _ _ IL) as [R1 R2]. rewrite R1, R2. reflexivity.
  - reflexivity.
  - reflexivity.
  - intros xs1 t1 START. assert (START2: startof t1 xs1 = (Addr 0x15f004, s)) by (rewrite START; exact ENTRY). clear START.
    eapply strncasecmp_partial_correctness; try eassumption; first [exact nc_contains1 | exact nc_contains0].
Qed.
