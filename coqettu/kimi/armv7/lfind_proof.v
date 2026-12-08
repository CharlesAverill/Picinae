(* lfind -- linear search with an abstract comparator

   SEMANTICS
   ---------
   The implementation compares the key with each array element in increasing
   index order.  It returns the first matching element, or NULL after the final
   element.  The comparator is arbitrary code whose zero-result meaning, memory
   preservation, stack preservation, and callee-saved register preservation are
   explicit hypotheses of the theorem.  No comparator axiom is introduced.

   SPECIFICATION (POSIX lfind)
   ---------------------------

     SYNOPSIS
            #include <search.h>
            void *lfind(const void *key, const void *base, size_t *nmemb,
                        size_t size,
                        int (*compar)(const void *, const void *));

     RETURN VALUE
            lfind returns a pointer to the first matching array element, or NULL
            if no element matches.  The first-match statement is parameterized by
            the semantic relation [same]; comparator result zero is equivalent to
            [same key element].

   PROVENANCE
   ----------
   Binary:  coqettu/alpine_musl/armv7/lib/ld-musl-armhf.so.1, musl 1.2.6-r6
            sha256 30ad527c462b535e1b83932f70f1b6f3b00d999f95683fc1c3a877d0ac8e779e
            lfind at ELF VA 0x46d11 (Thumb); Ghidra image base 0x10000,
            lifted entry 0x56d10.
   Lifter:  Ghidra 12.0 (headless) + pcode2coq, global addressing;
            see lfind_armv7.v.
   Model:   This specification and proof were written by Kimi, an AI model by
            Moonshot AI, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS, Thumb state)
   -----------------------------------------------
   Input:   R0 = key, R1 = base, R2 = nmemb, R3 = size, comparator at [SP].
            Start at 0x56d10.  The count is read after the eight-word register
            save, so the specification also covers a count pointer into that
            frame without an extra aliasing assumption.
   Output:  At POP, R0 is the first matching modular element address or zero.
            Memory contains the eight saved words and SP = initial SP-32.
            The proof stops before POP because its ISA-mode-switch userop is
            unmodeled.
 *)

From Stdlib Require Import NArith Lia.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import
  armv7_search lfind_armv7 lfind_family.
Import ARM7Notations.
Open Scope N.
Open Scope bool.

Theorem lfind_nwc : forall s1 s2, lfind_armv7 s1 = lfind_armv7 s2.
Proof. reflexivity. Qed.

Theorem lfind_welltyped : welltyped_prog arm7typctx lfind_armv7.
Proof. exact welltyped. Qed.

Ltac arm7_effinv_ext EXT :=
  lazymatch goal with
  | |- effinv ?b ?p ?Inv ?xp ((Addr ?a, ?s) :: ?t) = ?r =>
      destruct (lfind_armv7 s a) as [[sz q]|] eqn:IL; [|discriminate];
      assert (IL' : p s a = Some (sz,q)) by (apply EXT; exact IL);
      unfold effinv, effexit, make_invs, make_exits, lfind_family;
      rewrite IL';
      lazymatch goal with
      | |- context [lfind_comparator_entry ?ps0] =>
          destruct (a =? lfind_comparator_entry ps0) eqn:AC;
          cbn [N.eqb N.compare]; reflexivity
      end
  end.

Ltac arm7_invhere_ext EXT :=
  match goal with |- context [Addr ?a] =>
    eapply nextinv_here; [arm7_effinv_ext EXT | hnf; psimpl_goal];
    idtac "Goal at <" a ">"
  end.

Ltac arm7_maybe_invhere_ext EXT :=
  lazymatch goal with
  | |- nextinv ?p ?Inv ?xp ?b ((Addr ?a, ?s) :: ?t) =>
      lazymatch a with
      | 0x56d10 => arm7_invhere_ext EXT
      | 0x56d22 => arm7_invhere_ext EXT
      | 0x56d3c => arm7_invhere_ext EXT
      | _ => idtac
      end
  end.

Ltac arm7_step_ext EXT :=
  repeat match goal with [ H: MemAcc _ _ _ _ _ |- _ ] => clear H end;
  eapply NIStep;
    [arm7_effinv_ext EXT | apply EXT; reflexivity | ISA_symbolic_interp];
  arm7_maybe_invhere_ext EXT.

Lemma lfind_pre_cases prog cmp same cs ps a s t :
  true_inv (get_precondition prog
    (make_invs 1 prog (lfind_family cmp same cs ps))
    (make_exits 1 prog (lfind_family cmp same cs ps)) a s t) ->
  (a = lfind_entry /\ s = ps) \/ (a = 0x56d22 /\ lfind_loop same ps s).
Proof.
  intro PRE.
  destruct (N.eq_dec a lfind_entry) as [E|E].
  - left. subst a. unfold lfind_entry in *. split; [reflexivity|].
    unfold get_precondition, make_invs, make_exits, lfind_family in PRE.
    destruct (prog s 0x56d10) as [[sz q]|]; simpl in PRE;
      [exact PRE|contradiction].
  - destruct (N.eq_dec a 0x56d22) as [E0|E0].
    + right. subst a. split; [reflexivity|].
      unfold get_precondition, make_invs, make_exits, lfind_family in PRE.
      destruct (prog s 0x56d22) as [[sz q]|]; simpl in PRE;
        [exact PRE|contradiction].
    + destruct (N.eq_dec a 0x56d3c) as [E1|E1].
      * exfalso. subst a.
        unfold get_precondition, make_invs, make_exits, lfind_family in PRE.
        destruct (prog s 0x56d3c) as [[sz q]|]; simpl in PRE; contradiction.
      * destruct (N.eq_dec a 0x56d2c) as [E2|E2].
        -- exfalso. subst a.
           unfold get_precondition, make_invs, make_exits, lfind_family in PRE.
           destruct (prog s 0x56d2c) as [[sz q]|]; simpl in PRE; contradiction.
        -- apply N.eqb_neq in E, E0, E1, E2.
           unfold lfind_entry in E, E0.
           destruct (N.eq_dec a cmp) as [C|C].
           ** exfalso. subst a.
              unfold get_precondition, make_invs, make_exits, lfind_family in PRE.
              rewrite !E, !E0, !E1, !E2, !N.eqb_refl in PRE.
              destruct (prog s cmp) as [[sz q]|]; simpl in PRE; try contradiction.
           ** exfalso. apply N.eqb_neq in C.
              unfold get_precondition, make_invs, make_exits, lfind_family in PRE.
              rewrite !E, !E0, !E1, !E2, !C in PRE.
              destruct (prog s a) as [[sz q]|]; simpl in PRE; contradiction.
Qed.

Lemma lfind_call_post_cases prog cmp same cs ps a s t :
  true_inv (get_postcondition prog
    (make_invs 0 prog (lfind_family cmp same cs ps))
    (make_exits 0 prog (lfind_family cmp same cs ps)) a s t) ->
  a = 0x56d2c /\ lfind_comparator_post same cs s.
Proof.
  intro PRE.
  destruct (N.eq_dec a 0x56d2c) as [E|E].
  - subst a. split; [reflexivity|].
    unfold get_postcondition, make_invs, make_exits, lfind_family in PRE.
    destruct (prog s 0x56d2c) as [[sz q]|]; simpl in PRE;
      [exact PRE|contradiction].
  - destruct (N.eq_dec a lfind_entry) as [E0|E0].
    + exfalso. subst a. unfold lfind_entry in *.
      unfold get_postcondition, make_invs, make_exits, lfind_family in PRE.
      destruct (prog s 0x56d10) as [[sz q]|]; simpl in PRE; contradiction.
    + destruct (N.eq_dec a 0x56d22) as [E1|E1].
      * exfalso. subst a.
        unfold get_postcondition, make_invs, make_exits, lfind_family in PRE.
        destruct (prog s 0x56d22) as [[sz q]|]; simpl in PRE; contradiction.
      * destruct (N.eq_dec a 0x56d3c) as [E2|E2].
        -- exfalso. subst a.
           unfold get_postcondition, make_invs, make_exits, lfind_family in PRE.
           destruct (prog s 0x56d3c) as [[sz q]|]; simpl in PRE; contradiction.
        -- apply N.eqb_neq in E, E0, E1, E2.
           unfold lfind_entry in E, E0.
           destruct (N.eq_dec a cmp) as [C|C].
           ** exfalso. subst a.
              unfold get_postcondition, make_invs, make_exits, lfind_family in PRE.
              rewrite !E, !E0, !E1, !E2, !N.eqb_refl in PRE.
              destruct (prog s cmp) as [[sz q]|]; simpl in PRE; try contradiction.
           ** exfalso. apply N.eqb_neq in C.
              unfold get_postcondition, make_invs, make_exits, lfind_family in PRE.
              rewrite !E, !E0, !E1, !E2, !C in PRE.
              destruct (prog s a) as [[sz q]|]; simpl in PRE; contradiction.
Qed.

Theorem lfind_correct :
  forall prog (EXT : prog_subset lfind_armv7 prog) (same : N -> N -> Prop)
         ps t xs
         (ENTRY : startof t xs = (Addr lfind_entry, ps))
         (MDL : models arm7typctx ps)
         (WTP : welltyped_prog arm7typctx prog)
         (CMP : forall cs ps0 t0 xs0,
            startof t0 xs0 = (Addr (lfind_comparator_entry ps), cs) ->
            models arm7typctx cs ->
            satisfies_all prog
              (make_invs 0 prog (lfind_family (lfind_comparator_entry ps) same cs ps0))
              (make_exits 0 prog (lfind_family (lfind_comparator_entry ps) same cs ps0)) (xs0 :: t0)),
    satisfies_all prog
      (make_invs 1 prog (lfind_family (lfind_comparator_entry ps) same ps ps))
      (make_exits 1 prog (lfind_family (lfind_comparator_entry ps) same ps ps)) (xs :: t).
Proof.
  intros prog EXT same ps t xs ENTRY MDL WTP CMP.
  apply prove_invs.
  - simpl. rewrite ENTRY.
    destruct (lfind_armv7 ps lfind_entry) as [[sz q]|] eqn:IL; [|discriminate].
    assert (IL' : prog ps lfind_entry = Some (sz,q)) by (apply EXT; exact IL).
    eapply nextinv_here with (P := ps = ps).
    + unfold effinv, effexit, make_invs, make_exits, lfind_family.
      rewrite IL'. reflexivity.
    + reflexivity.
  - intros t1 a1 s1 t2 UT SPL PRE.
    erewrite startof_prefix in ENTRY; try eassumption.
    eapply models_at_invariant; try eassumption.
    intro MDL1.
    pose proof (lfind_pre_cases prog (lfind_comparator_entry ps)
      same ps ps a1 s1 t1 PRE) as CASES.
    clear - ps same MDL1 EXT CMP WTP CASES.
    destruct CASES as [CASE|CASE]; destruct CASE as [A PRE]; subst a1.

    * simpl in PRE. subst s1.
      pose proof (getmem_bound 32 LittleE 4 (lfind_pushmem ps) (ps R_R2)) as NB.
      change (lfind_nmemb ps < 2^32) in NB.
      do 7 (eapply NIStep;
        [arm7_effinv_ext EXT | apply EXT; reflexivity | ISA_symbolic_interp];
        arm7_maybe_invhere_ext EXT).
      unfold lfind_loop, lfind_frame. exists 0.
      split; [lia|].
      split; [elimstore; psimpl; reflexivity|].
      split; [unfold search_element; elimstore; psimpl; reflexivity|].
      split; [elimstore; psimpl; reflexivity|].
      split; [elimstore; psimpl; reflexivity|].
      split; [unfold lfind_nmemb, lfind_pushmem; elimstore; reflexivity|].
      split; [unfold lfind_comparator; elimstore; psimpl; reflexivity|].
      split; [apply search_prefix_zero|].
      split; [exact NB|].
      split; [unfold lfind_pushmem; psimpl; reflexivity|].
      elimstore; psimpl; reflexivity.

    * unfold lfind_loop, lfind_frame in PRE.
      destruct PRE as (i & IN & R5 & R4 & R8 & R9 & R10 & R7 & PREFIX & NB & MEM & SP).
      do 2 arm7_step_ext EXT.
      -- psimpl in BC. rewrite !N.mod_small in BC by lia.
         destruct (i =? lfind_nmemb ps) eqn:IE; simpl in BC; try discriminate.
         apply N.eqb_eq in IE. subst i.
         do 2 arm7_step_ext EXT.
         unfold lfind_post. exists (lfind_nmemb ps).
         repeat split; elimstore; psimpl; try assumption; try reflexivity; try lia.
      -- psimpl in BC. rewrite !N.mod_small in BC by lia.
         destruct (i =? lfind_nmemb ps) eqn:IE; simpl in BC; try discriminate.
         apply N.eqb_neq in IE. assert (HIN : i < lfind_nmemb ps) by lia.
         do 3 arm7_step_ext EXT. set (callee := update _ _ _).
         eapply models_after_steps. eassumption.
           exact WTP. intro MDL2.
         eapply (perform_call 0).
         ++ reflexivity.
         ++ intros. exact (CMP callee ps _ _ ENTRY MDL2).
         ++ reflexivity.
         ++ intros a' s' t2 ENTRY2 XP UT PRE.
            assert (MDL' : models arm7typctx s').
            { eapply preservation_exec_prog; try eassumption. }
            pose proof (lfind_call_post_cases prog (lfind_comparator_entry ps)
              same callee ps a' s' (t2 ++ t1) PRE) as [A POST].
            subst a'.
            unfold lfind_comparator_post in POST.
            destruct POST as (ZERO & CM & CSP & C4 & C5 & C6 & C7 & C8 & C9 & C10).
            assert (ARG0 : callee R_R0 = ps R_R0).
            { unfold callee. psimpl. reflexivity. }
            assert (ARG1 : callee R_R1 = search_element (ps R_R1) (ps R_R3) i).
            { unfold callee. psimpl. reflexivity. }
            rewrite ARG0, ARG1 in ZERO.
            assert (CM' : s' V_MEM32 = lfind_pushmem ps).
            { rewrite CM. unfold callee. elimstore. psimpl. reflexivity. }
            assert (CSP' : s' R_SP = (ps R_SP) ⊖ 32).
            { rewrite CSP. unfold callee. psimpl. exact SP. }
            assert (C4' : s' R_R4 = search_element (ps R_R1) (ps R_R3) i).
            { rewrite C4. unfold callee. psimpl. reflexivity. }
            assert (C5' : s' R_R5 = i).
            { rewrite C5. unfold callee. psimpl. reflexivity. }
            assert (C7' : s' R_R7 = lfind_comparator ps).
            { rewrite C7. unfold callee. psimpl. reflexivity. }
            assert (C8' : s' R_R8 = ps R_R0).
            { rewrite C8. unfold callee. psimpl. reflexivity. }
            assert (C9' : s' R_R9 = ps R_R3).
            { rewrite C9. unfold callee. psimpl. exact R9. }
            assert (C10' : s' R_R10 = lfind_nmemb ps).
            { rewrite C10. unfold callee. psimpl. reflexivity. }
            do 5 arm7_step_ext EXT.
            ** psimpl in BC0. destruct (s' R_R0 =? 0) eqn:RZ; simpl in BC0; try discriminate.
               apply N.eqb_eq in RZ.
               assert (HIT : same (ps R_R0) (search_element (ps R_R1) (ps R_R3) i)).
               { apply ZERO. exact RZ. }
               do 2 arm7_step_ext EXT.
               unfold lfind_post, lfind_frame. exists i.
               split; [lia|].
               split; [exact PREFIX|].
               split.
               { right. split; [exact HIN|].
                 split; [psimpl; reflexivity| exact HIT]. }
               split; [psimpl; exact CM'|].
               psimpl. exact CSP'.
            ** psimpl in BC0. destruct (s' R_R0 =? 0) eqn:RZ; simpl in BC0; try discriminate.
               apply N.eqb_neq in RZ.
               assert (NSAME : ~ same (ps R_R0) (search_element (ps R_R1) (ps R_R3) i)).
               { intro HIT. apply ZERO in HIT. congruence. }
               unfold lfind_loop, lfind_frame. exists (i+1).
               split; [lia|].
               split.
               { psimpl. rewrite N.mod_small by (clear - HIN NB; lia).
                 clear - HIN NB. lia. }
               split.
               { psimpl. rewrite <- search_element_succ. reflexivity. }
               split; [psimpl; first [reflexivity| exact C8']|].
               split; [psimpl; first [reflexivity| exact C9']|].
               split; [psimpl; first [reflexivity| exact C10']|].
               split; [psimpl; first [reflexivity| exact C7']|].
               split; [apply search_prefix_succ; [exact PREFIX| exact NSAME]|].
               split; [exact NB|].
               split; [psimpl; first [reflexivity| exact CM']|].
               psimpl. first [reflexivity| exact CSP'].
Qed.
