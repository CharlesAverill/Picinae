(* strstr callee lemmas: containment/typing for ss_prog and strchr's whole proof
   (strchr + __strchrnul + strlen, strchr_proof.v) transferred into the strstr
   invariant family (GrokCall).  Full header is in strstr_proof.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith Lia List.
From Stdlib Require Import FunctionalExtensionality.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokProgSubset.
From Grok.lifted Require strchr_armv8 strchrnul_armv8 strlen_armv8.
From Grok.lifted Require strstr_armv8.
From Grok.lib Require Import GrokCommon GrokStep GrokCall.
From Grok.proofs Require strchr_callees strchr_proof.
From Grok.proofs Require Import strstr_defs.
Import ARM8Notations.
Open Scope N.

Lemma chr_rng: ∀ s0 a insn, strchr_callees.strchr_prog s0 a = Some insn -> (a <? 0x15f684) = true.
Proof.
  intros s0 a insn IL.
  unfold strchr_callees.strchr_prog, updateall2, updateall, strlen_armv8.strlen_armv8,
    strchrnul_armv8.strchrnul_armv8, strchr_armv8.strchr_armv8 in IL.
  destruct a as [|q0]; [discriminate IL|]. repeat (destruct q0 as [q0|q0|]; try discriminate IL); reflexivity.
Qed.

Lemma ss_rng: ∀ s0 a insn, strstr_armv8.strstr_armv8 s0 a = Some insn -> (a <? 0x15f684) = false.
Proof.
  intros s0 a insn IL. unfold strstr_armv8.strstr_armv8 in IL.
  destruct a as [|q0]; [discriminate IL|]. repeat (destruct q0 as [q0|q0|]; try discriminate IL); reflexivity.
Qed.

Lemma ss_contains3: prog_subset strstr_armv8.strstr_armv8 ss_prog.
Proof.
  intros s a insn SC. unfold ss_prog, updateall2, updateall.
  destruct (strchr_callees.strchr_prog s a) eqn:E; [|exact SC].
  apply chr_rng in E. rewrite (ss_rng _ _ _ SC) in E. discriminate E.
Qed.

Lemma ss_containsC: prog_subset strchr_callees.strchr_prog ss_prog.
Proof. apply prog_subset_updateall2. Qed.

Theorem ss_prog_welltyped: welltyped_prog arm8typctx ss_prog.
Proof.
  intros s a. unfold ss_prog, updateall2, updateall.
  destruct (strchr_callees.strchr_prog s a) as [[sz q]|] eqn:TL.
    pose proof (strchr_callees.strchr_prog_welltyped s a) as WT. rewrite TL in WT. exact WT.
    apply strstr_armv8.welltyped.
Qed.

Lemma ss_prog_mono: ∀ prog, prog_subset strstr_armv8.strstr_armv8 prog -> prog_subset strchr_armv8.strchr_armv8 prog ->
  prog_subset strchrnul_armv8.strchrnul_armv8 prog -> prog_subset strlen_armv8.strlen_armv8 prog -> prog_subset ss_prog prog.
Proof.
  intros prog P3 P2 P1 P0. unfold ss_prog.
  rewrite <- (updateall2_prog_subset _ _ (strchr_callees.strchr_prog_mono _ P2 P1 P0)).
  apply updateall2_prog_mono. exact P3.
Qed.

Lemma ss_lv: ∀ sp mem raddr x29 h n hl nl s a b m,
  ss_invs sp mem raddr x29 h n hl nl (option (bool*N))
    (fun m _ => Some (false,m)) (fun m _ => Some (true,m)) None s a = Some (b,m) -> m = 3.
Proof.
  intros until m. intro H. unfold ss_invs in H.
  destruct a as [|q]; [discriminate H|].
  repeat (destruct q as [q|q|]; try discriminate H); inversion H; reflexivity.
Qed.

Lemma chr_post2: ∀ sp mem raddr p c x29 s a,
  strchr_callees.invs sp mem raddr p c x29 (option (bool*N))
    (fun m _ => Some (false,m)) (fun m _ => Some (true,m)) None s a = Some (true,2) -> a = 0x15ebf0.
Proof.
  intros until a. intro H. unfold strchr_callees.invs in H.
  destruct a as [|q]; [discriminate H|].
  repeat (destruct q as [q|q|]; try discriminate H); first [reflexivity | discriminate H].
Qed.

Lemma ss_sf: ∀ sp mem raddr x29 h n hl nl mc cc mc' cc',
  same_invset_family (invs sp mem raddr x29 h n hl nl mc cc) (invs sp mem raddr x29 h n hl nl mc' cc').
Proof. intros. reflexivity. Qed.

Theorem strchr_correct_in_strstr:
  ∀ sp mem raddr x29 h n hl nl mc cc s t xs'
    (ENTRY: startof t xs' = (Addr 0x15ebcc, s)) (MDL: models arm8typctx s)
    (SP: s R_SP = sp ⊖ 32) (MEM: s V_MEM64 = mc) (X30: s R_X30 = 0x15f6a8)
    (X0: s R_X0 = h) (X1: s R_X1 = cc) (X29: s R_X29 = sp ⊖ 32),
  satisfies_all ss_prog (invs2 sp mem raddr x29 h n hl nl mc cc)
                        (exits2 sp mem raddr x29 h n hl nl mc cc) (xs'::t).
Proof.
  intros.
  set (SCI := strchr_callees.invs (sp ⊖ 32) mc 0x15f6a8 h cc (sp ⊖ 32)).
  pose proof chr_rng as RNG.
  assert (XE: exits2 sp mem raddr x29 h n hl nl mc cc = make_exits 2 strchr_callees.strchr_prog SCI).
  { extensionality tt. destruct tt as [|[[a|i] s1] t1]; try reflexivity.
    unfold exits2, make_exits. destruct (strchr_callees.strchr_prog s1 a) as [insn|] eqn:IL.
    - rewrite (ss_containsC _ _ _ IL). unfold invs. rewrite (RNG _ _ _ IL). reflexivity.
    - destruct (ss_prog s1 a) eqn:IL2; [|reflexivity].
      unfold invs. destruct (a <? 0x15f684).
      + destruct (strchr_callees.invs _ _ _ _ _ _ _ _ _ _ s1 a) as [[[|] m]|] eqn:F; try reflexivity.
        destruct (N.eqb_spec m 2); [|reflexivity]. subst m.
        apply chr_post2 in F. subst a. vm_compute in IL. discriminate IL.
      + match goal with |- context [ss_invs ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?T ?I ?P ?NI s1 a] =>
          destruct (ss_invs a1 a2 a3 a4 a5 a6 a7 a8 T I P NI s1 a) as [[b m]|] eqn:F end;
        [apply ss_lv in F; subst m; destruct b; reflexivity | reflexivity]. }
  unfold invs2. rewrite XE.
  apply satisfies_all_transfer with (p1 := strchr_callees.strchr_prog) (I1 := make_invs 2 strchr_callees.strchr_prog SCI).
  - exact ss_containsC.
  - intros a s1 t1 _ N0. unfold make_invs. rewrite N0. reflexivity.
  - intros a s1 t1 H N0. unfold make_exits in H. rewrite N0 in H. discriminate H.
  - intros a s1 t1 insn IL. clear - IL.
    unfold strchr_callees.strchr_prog, updateall2, updateall, strlen_armv8.strlen_armv8,
      strchrnul_armv8.strchrnul_armv8, strchr_armv8.strchr_armv8 in IL.
    destruct a as [|q0]; [discriminate IL|]. repeat (destruct q0 as [q0|q0|]; try discriminate IL); reflexivity.
  - reflexivity.
  - reflexivity.
  - intros xs1 t1 START. assert (START2: startof t1 xs1 = (Addr 0x15ebcc, s)) by (rewrite START; exact ENTRY). clear START.
    eapply strchr_proof.strchr_partial_correctness; try eassumption;
      first [ exact strchr_callees.strchr_prog_contains2 | exact strchr_callees.strchr_prog_contains1
            | exact strchr_callees.strchr_prog_contains0 ].
Qed.
