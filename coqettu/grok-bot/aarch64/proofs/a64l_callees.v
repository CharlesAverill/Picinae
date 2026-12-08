(* a64l callee lemmas: containment/typing for a6_prog and strchr's whole proof
   (strchr + __strchrnul + strlen, strchr_proof.v) transferred into the a64l
   invariant family with X19..X22 carried across the call (GrokCall + GrokKeep).
   Full header is in a64l_proof.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith Lia List.
From Stdlib Require Import FunctionalExtensionality.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokProgSubset.
From Grok.lifted Require strchr_armv8 strchrnul_armv8 strlen_armv8.
From Grok.lifted Require a64l_armv8.
From Grok.lib Require Import GrokCommon GrokStep GrokCall GrokKeep.
From Grok.proofs Require strchr_callees strchr_proof.
From Grok.proofs Require Import a64l_defs.
Import ARM8Notations.
Open Scope N.

Ltac contains_tac SC :=
  repeat first
  [ exact SC | discriminate SC | (rewrite SC; reflexivity)
  | match goal with |- context [match ?n with _ => _ end] => is_var n; destruct n end ].

Lemma chr_rng: ∀ s0 a insn, strchr_callees.strchr_prog s0 a = Some insn -> (a <? 0x15ebcc) = false.
Proof.
  intros s0 a insn IL.
  unfold strchr_callees.strchr_prog, updateall2, updateall, strlen_armv8.strlen_armv8,
    strchrnul_armv8.strchrnul_armv8, strchr_armv8.strchr_armv8 in IL.
  destruct a as [|q0]; [discriminate IL|]. repeat (destruct q0 as [q0|q0|]; try discriminate IL); reflexivity.
Qed.
Lemma a6_rng: ∀ s0 a insn, a64l_armv8.a64l_armv8 s0 a = Some insn -> (a <? 0x15ebcc) = true.
Proof.
  intros s0 a insn IL. unfold a64l_armv8.a64l_armv8 in IL.
  destruct a as [|q0]; [discriminate IL|]. repeat (destruct q0 as [q0|q0|]; try discriminate IL); reflexivity.
Qed.

Lemma a6_contains3: prog_subset a64l_armv8.a64l_armv8 a6_prog.
Proof.
  intros s a insn SC. unfold a6_prog, updateall2, updateall.
  destruct (strchr_callees.strchr_prog s a) eqn:E; [|exact SC].
  apply chr_rng in E. rewrite (a6_rng _ _ _ SC) in E. discriminate E.
Qed.
Lemma a6_containsC: prog_subset strchr_callees.strchr_prog a6_prog.
Proof. apply prog_subset_updateall2. Qed.

Theorem a6_prog_welltyped: welltyped_prog arm8typctx a6_prog.
Proof.
  intros s a. unfold a6_prog, updateall2, updateall.
  destruct (strchr_callees.strchr_prog s a) as [[sz q]|] eqn:TL.
    pose proof (strchr_callees.strchr_prog_welltyped s a) as WT. rewrite TL in WT. exact WT.
    apply a64l_armv8.welltyped.
Qed.

Lemma a6_prog_mono: ∀ prog, prog_subset a64l_armv8.a64l_armv8 prog -> prog_subset strchr_armv8.strchr_armv8 prog ->
  prog_subset strchrnul_armv8.strchrnul_armv8 prog -> prog_subset strlen_armv8.strlen_armv8 prog -> prog_subset a6_prog prog.
Proof.
  intros prog P3 P2 P1 P0. unfold a6_prog.
  rewrite <- (updateall2_prog_subset _ _ (strchr_callees.strchr_prog_mono _ P2 P1 P0)).
  apply updateall2_prog_mono. exact P3.
Qed.

Lemma a6_lv: ∀ sp mem raddr x19 x20 x21 x22 x29 p s a b m,
  a6_invs sp mem raddr x19 x20 x21 x22 x29 p (option (bool*N))
    (fun m _ => Some (false,m)) (fun m _ => Some (true,m)) None s a = Some (b,m) -> m = 3.
Proof.
  intros until m. intro H. unfold a6_invs in H.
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

Lemma a6_noassign: ∀ p n acc vx, In vx (a6_KS p n acc) -> prog_noassign (fst vx) strchr_callees.strchr_prog.
Proof. intros p n acc vx IN. simpl in IN. destruct IN as [<-|[<-|[<-|[<-|[]]]]]; simpl; prove_noassign. Qed.

Lemma a6_sf: ∀ sp mem raddr x19 x20 x21 x22 x29 p mc cc n acc mc' cc' n' acc',
  same_invset_family (invs sp mem raddr x19 x20 x21 x22 x29 p mc cc n acc)
                     (invs sp mem raddr x19 x20 x21 x22 x29 p mc' cc' n' acc').
Proof. intros. reflexivity. Qed.

Theorem strchr_correct_in_a64l:
  ∀ sp mem raddr x19 x20 x21 x22 x29 p mc cc n acc s t xs'
    (ENTRY: startof t xs' = (Addr 0x15ebcc, s)) (MDL: models arm8typctx s)
    (SP: s R_SP = sp ⊖ 48) (MEM: s V_MEM64 = mc) (X30: s R_X30 = 0x13b118)
    (X0: s R_X0 = TBL) (X1: s R_X1 = cc) (X29: s R_X29 = sp ⊖ 48)
    (K: keepl_st (a6_KS p n acc) s),
  satisfies_all a6_prog (invs2 sp mem raddr x19 x20 x21 x22 x29 p mc cc n acc)
                        (exits2 sp mem raddr x19 x20 x21 x22 x29 p mc cc n acc) (xs'::t).
Proof.
  intros.
  set (SCI := strchr_callees.invs (sp ⊖ 48) mc 0x13b118 TBL cc (sp ⊖ 48)).
  pose proof chr_rng as RNG.
  assert (XE: exits2 sp mem raddr x19 x20 x21 x22 x29 p mc cc n acc = make_exits 2 strchr_callees.strchr_prog SCI).
  { extensionality tt. destruct tt as [|[[a|i] s1] t1]; try reflexivity.
    unfold exits2, make_exits. destruct (strchr_callees.strchr_prog s1 a) as [insn|] eqn:IL.
    - rewrite (a6_containsC _ _ _ IL). unfold invs. rewrite (RNG _ _ _ IL). reflexivity.
    - destruct (a6_prog s1 a) eqn:IL2; [|reflexivity].
      unfold invs. destruct (a <? 0x15ebcc).
      + match goal with |- context [a6_invs ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?a9 ?T ?I ?P ?NI s1 a] =>
          destruct (a6_invs a1 a2 a3 a4 a5 a6 a7 a8 a9 T I P NI s1 a) as [[b m]|] eqn:F end;
        [apply a6_lv in F; subst m; destruct b; reflexivity | reflexivity].
      + destruct (strchr_callees.invs _ _ _ _ _ _ _ _ _ _ s1 a) as [[[|] m]|] eqn:F; try reflexivity.
        destruct (N.eqb_spec m 2); [|reflexivity]. subst m.
        apply chr_post2 in F. subst a. vm_compute in IL. discriminate IL. }
  unfold invs2. rewrite XE.
  apply satisfies_all_transfer with (p1 := strchr_callees.strchr_prog)
    (I1 := keepl_invs (make_invs 2 strchr_callees.strchr_prog SCI) (a6_KS p n acc)).
  - exact a6_containsC.
  - intros a s1 t1 _ N0. unfold keepl_invs, make_invs. rewrite N0. reflexivity.
  - intros a s1 t1 H N0. unfold make_exits in H. rewrite N0 in H. discriminate H.
  - intros a s1 t1 insn IL. clear - IL.
    unfold strchr_callees.strchr_prog, updateall2, updateall, strlen_armv8.strlen_armv8,
      strchrnul_armv8.strchrnul_armv8, strchr_armv8.strchr_armv8 in IL.
    destruct a as [|q0]; [discriminate IL|]. repeat (destruct q0 as [q0|q0|]; try discriminate IL); reflexivity.
  - reflexivity.
  - reflexivity.
  - apply (satisfies_all_keepl _ _ _ (a6_KS p n acc) (a6_noassign p n acc) xs' t).
    + match goal with |- keepl_st _ (snd ?x) => replace x with (Addr 0x15ebcc, s) by (symmetry; exact ENTRY) end.
      exact K.
    + intros xs1 t1 START. assert (START2: startof t1 xs1 = (Addr 0x15ebcc, s)) by (rewrite START; exact ENTRY). clear START.
      eapply strchr_proof.strchr_partial_correctness; try eassumption;
        first [ exact strchr_callees.strchr_prog_contains2 | exact strchr_callees.strchr_prog_contains1
              | exact strchr_callees.strchr_prog_contains0 ].
Qed.
