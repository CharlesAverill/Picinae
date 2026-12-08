(* basename callee lemmas: containment/typing for bn_prog and strlen's proof
   transferred into the basename invariant family (GrokCall).
   Full header is in basename_proof.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith Lia List.
From Stdlib Require Import FunctionalExtensionality.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokProgSubset.
From Grok.lifted Require strlen_armv8.
From Grok.lifted Require basename_armv8.
From Grok.lib Require Import GrokCommon GrokStep GrokCall.
From Grok.proofs Require Import strlen_proof.
From Grok.proofs Require Import dirname_defs basename_defs.
Import ARM8Notations.
Open Scope N.

Ltac contains_tac SC :=
  repeat first
  [ exact SC | discriminate SC | (rewrite SC; reflexivity)
  | match goal with |- context [match ?n with _ => _ end] => is_var n; destruct n end ].

Lemma bn_contains1: prog_subset basename_armv8.basename_armv8 bn_prog.
Proof.
  intros s a insn SC. unfold bn_prog, updateall2, updateall, strlen_armv8.strlen_armv8.
  contains_tac SC.
Qed.
Lemma bn_contains0: prog_subset strlen_armv8.strlen_armv8 bn_prog.
Proof. apply prog_subset_updateall2. Qed.

Theorem bn_prog_welltyped: welltyped_prog arm8typctx bn_prog.
Proof.
  intros s a. unfold bn_prog, updateall2, updateall.
  destruct (strlen_armv8.strlen_armv8 s a) as [[sz q]|] eqn:TL.
    pose proof (strlen_armv8.welltyped s a) as WT. rewrite TL in WT. exact WT.
    apply basename_armv8.welltyped.
Qed.

Lemma bn_prog_mono: ∀ prog, prog_subset basename_armv8.basename_armv8 prog ->
  prog_subset strlen_armv8.strlen_armv8 prog -> prog_subset bn_prog prog.
Proof.
  intros prog P1 P0. unfold bn_prog.
  rewrite <- (updateall2_prog_subset _ _ P0). apply updateall2_prog_mono. exact P1.
Qed.

Lemma strlen_post_addr: ∀ sp mem raddr p s a,
  strlen_proof.invs sp mem raddr p (option (bool*N))
    (fun m _ => Some (false,m)) (fun m _ => Some (true,m)) None s a = Some (true,0) -> a = 0x15f000.
Proof.
  intros sp mem raddr p s a H. unfold strlen_proof.invs in H.
  destruct a as [|q]; [discriminate H|].
  repeat (destruct q as [q|q|]; try discriminate H); first [reflexivity | discriminate H].
Qed.

Lemma bn_lv: ∀ sp mem raddr x29 p k s a b m,
  bn_invs sp mem raddr x29 p k (option (bool*N))
    (fun m _ => Some (false,m)) (fun m _ => Some (true,m)) None s a = Some (b,m) -> m = 1.
Proof.
  intros sp mem raddr x29 p k s a b m H. unfold bn_invs in H.
  destruct a as [|q]; [discriminate H|].
  repeat (destruct q as [q|q|]; try discriminate H); inversion H; reflexivity.
Qed.

Theorem strlen_correct_in_basename:
  ∀ s t xs' (ENTRY: startof t xs' = (Addr 0x15efa8, s)) (MDL: models arm8typctx s)
    sp mem raddr x29 p k
    (SP: s R_SP = sp ⊖ 32) (MEM: s V_MEM64 = dn_frame sp mem raddr x29 p) (X30: s R_X30 = 0x13b1a8)
    (X0: s R_X0 = p),
  satisfies_all bn_prog (invs0 sp mem raddr x29 p k) (exits0 sp mem raddr x29 p k) (xs'::t).
Proof.
  intros.
  assert (RNG: ∀ s0 a insn, strlen_armv8.strlen_armv8 s0 a = Some insn -> (a <? 0x15efa8) = false).
  { intros s0 a insn IL. unfold strlen_armv8.strlen_armv8 in IL.
    destruct a as [|q]; [discriminate IL|].
    repeat (destruct q as [q|q|]; try discriminate IL); reflexivity. }
  assert (XE: exits0 sp mem raddr x29 p k = make_exits 0 strlen_armv8.strlen_armv8
                 (strlen_proof.invs (sp ⊖ 32) (dn_frame sp mem raddr x29 p) 0x13b1a8 p)).
  { extensionality tt. destruct tt as [|[[a|i] s0] t0]; try reflexivity.
    unfold exits0, make_exits. destruct (strlen_armv8.strlen_armv8 s0 a) as [insn|] eqn:IL.
    - rewrite (bn_contains0 _ _ _ IL). unfold invs. rewrite (RNG _ _ _ IL). reflexivity.
    - destruct (bn_prog s0 a) eqn:IL2; [|reflexivity].
      unfold invs. destruct (a <? 0x15efa8).
      + match goal with |- context [bn_invs ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?T ?I ?P ?NI s0 a] =>
          destruct (bn_invs a1 a2 a3 a4 a5 a6 T I P NI s0 a) as [[b m]|] eqn:F end;
        [apply bn_lv in F; subst m; destruct b; reflexivity | reflexivity].
      + destruct (strlen_proof.invs _ _ _ _ _ _ _ _ s0 a) as [[[|] m]|] eqn:F; try reflexivity.
        destruct (N.eqb_spec m 0); [|reflexivity]. subst m.
        apply strlen_post_addr in F. subst a. vm_compute in IL. discriminate IL. }
  unfold invs0. rewrite XE.
  apply satisfies_all_transfer with (p1 := strlen_armv8.strlen_armv8)
    (I1 := make_invs 0 strlen_armv8.strlen_armv8 (strlen_proof.invs (sp ⊖ 32) (dn_frame sp mem raddr x29 p) 0x13b1a8 p)).
  - exact bn_contains0.
  - intros a s0 t0 _ N0. unfold make_invs. rewrite N0. reflexivity.
  - intros a s0 t0 H N0. unfold make_exits in H. rewrite N0 in H. discriminate H.
  - intros a s0 t0 insn IL. unfold make_invs. rewrite (bn_contains0 _ _ _ IL), IL.
    unfold invs. rewrite (RNG _ _ _ IL). reflexivity.
  - reflexivity.
  - reflexivity.
  - intros xs1 t1 START. assert (START2: startof t1 xs1 = (Addr 0x15efa8, s)) by (rewrite START; exact ENTRY). clear START.
    eapply strlen_partial_correctness; try eassumption. apply prog_subset_refl.
Qed.
