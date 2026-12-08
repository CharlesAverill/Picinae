(* lsearch -- linear search and insertion with abstract comparator and memcpy

   The caller theorem proves both the first-match result and the insertion tail
   path.  MEMCPY is an explicit theorem hypothesis, not an axiom; this theorem is
   not counted as complete until that contract is proved by the actual lifted
   memcpy implementation.  The proof stops before POP/BX mode-switch userops.
 *)

From Stdlib Require Import NArith Lia FunctionalExtensionality.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import
  armv7_search memcpy_family lsearch_armv7 lsearch_family.
Import ARM7Notations.
Open Scope N.
Open Scope bool.

Theorem lsearch_nwc : forall s1 s2, lsearch_armv7 s1 = lsearch_armv7 s2.
Proof. reflexivity. Qed.

Theorem lsearch_welltyped : welltyped_prog arm7typctx lsearch_armv7.
Proof. exact welltyped. Qed.

Ltac lsearch_effinv_ext EXT :=
  lazymatch goal with
  | |- effinv ?b ?p ?Inv ?xp ((Addr ?a, ?s) :: ?t) = ?r =>
      destruct (lsearch_armv7 s a) as [[sz q]|] eqn:IL; [|discriminate];
      assert (IL' : p s a = Some (sz,q)) by (apply EXT; exact IL);
      unfold effinv, effexit, make_invs, make_exits, lsearch_family;
      rewrite IL';
      lazymatch goal with
      | |- context [lsearch_comparator_entry ?ps0] =>
          destruct (a =? lsearch_comparator_entry ps0) eqn:AC;
          cbn [N.eqb N.compare]; reflexivity
      end
  end.

Ltac lsearch_invhere_ext EXT :=
  match goal with |- context [Addr ?a] =>
    eapply nextinv_here; [lsearch_effinv_ext EXT | hnf; psimpl_goal]
  end.

Ltac lsearch_maybe_invhere_ext EXT :=
  lazymatch goal with
  | |- nextinv ?p ?Inv ?xp ?b ((Addr ?a, ?s) :: ?t) =>
      lazymatch a with
      | 0x56cc8 => lsearch_invhere_ext EXT
      | 0x56ce6 => lsearch_invhere_ext EXT
      | 0x56cf6 => lsearch_invhere_ext EXT
      | _ => idtac
      end
  end.

Ltac lsearch_step_ext EXT :=
  repeat match goal with [ H: MemAcc _ _ _ _ _ |- _ ] => clear H end;
  eapply NIStep;
    [lsearch_effinv_ext EXT | apply EXT; reflexivity | ISA_symbolic_interp];
  lsearch_maybe_invhere_ext EXT.

Ltac lsearch_step_ut_ext EXT :=
  repeat match goal with [ H: MemAcc _ _ _ _ _ |- _ ] => clear H end;
  eapply NIStep_unterminated;
    [lsearch_effinv_ext EXT | apply EXT; reflexivity | ISA_symbolic_interp; let U := fresh "UTS" in intro U | eassumption];
  lsearch_maybe_invhere_ext EXT.

Lemma lsearch_pre_cases prog cmp same cs ps a s t :
  true_inv (get_precondition prog
    (make_invs 1 prog (lsearch_family cmp same cs ps))
    (make_exits 1 prog (lsearch_family cmp same cs ps)) a s t) ->
  (a = lsearch_entry /\ s = ps) \/
  (a = lsearch_loop_entry /\ lsearch_loop same ps s) \/
  (a = memcpy_entry /\ lsearch_insert_tail same ps s).
Proof.
  intro PRE.
  destruct (N.eq_dec a lsearch_entry) as [E|E].
  - left. subst a. unfold lsearch_entry in *. split; [reflexivity|].
    unfold get_precondition, make_invs, make_exits, lsearch_family,
      lsearch_entry, lsearch_loop_entry, lsearch_found_return,
      lsearch_comparator_return in PRE.
    destruct (prog s 0x56cc8) as [[sz q]|]; simpl in PRE;
      [exact PRE|contradiction].
  - destruct (N.eq_dec a lsearch_loop_entry) as [E0|E0].
    + right. left. subst a. unfold lsearch_loop_entry in *. split; [reflexivity|].
      unfold get_precondition, make_invs, make_exits, lsearch_family,
        lsearch_entry, lsearch_loop_entry, lsearch_found_return,
        lsearch_comparator_return in PRE.
      destruct (prog s 0x56ce6) as [[sz q]|]; simpl in PRE;
        [exact PRE|contradiction].
    + destruct (N.eq_dec a memcpy_entry) as [E1|E1].
      * right. right. subst a. split; [reflexivity|].
        unfold get_precondition, make_invs, make_exits, lsearch_family,
          lsearch_entry, lsearch_loop_entry, lsearch_found_return,
          lsearch_comparator_return in PRE.
        destruct (prog s memcpy_entry) as [[sz q]|]; simpl in PRE;
          [exact PRE|contradiction].
      * destruct (N.eq_dec a lsearch_found_return) as [E2|E2].
        -- exfalso. subst a.
           unfold get_precondition, make_invs, make_exits, lsearch_family,
             lsearch_entry, lsearch_loop_entry, lsearch_found_return,
             lsearch_comparator_return in PRE.
           destruct (prog s 0x56cf6) as [[sz q]|]; simpl in PRE; contradiction.
        -- destruct (N.eq_dec a lsearch_comparator_return) as [E3|E3].
           ** exfalso. subst a.
              unfold get_precondition, make_invs, make_exits, lsearch_family,
                lsearch_entry, lsearch_loop_entry, lsearch_found_return,
                lsearch_comparator_return in PRE.
              destruct (prog s 0x56cf0) as [[sz q]|]; simpl in PRE; contradiction.
           ** destruct (N.eq_dec a memcpy_return) as [E4|E4].
              --- exfalso. subst a.
                  unfold get_precondition, make_invs, make_exits, lsearch_family,
                    lsearch_entry, lsearch_loop_entry, lsearch_found_return,
                    lsearch_comparator_return in PRE.
                  destruct (prog s memcpy_return) as [[sz q]|]; simpl in PRE; contradiction.
              --- apply N.eqb_neq in E, E0, E1, E2, E3, E4.
                  unfold lsearch_entry, lsearch_loop_entry, lsearch_found_return,
                    lsearch_comparator_return in E, E0, E2, E3.
                  destruct (N.eq_dec a cmp) as [C|C].
                  ++ exfalso. subst a.
                     unfold get_precondition, make_invs, make_exits, lsearch_family,
                       lsearch_entry, lsearch_loop_entry, lsearch_found_return,
                       lsearch_comparator_return in PRE.
                     rewrite !E, !E0, !E1, !E2, !E3, !E4, !N.eqb_refl in PRE.
                     destruct (prog s cmp) as [[sz q]|]; simpl in PRE; try contradiction.
                  ++ exfalso. apply N.eqb_neq in C.
                     unfold get_precondition, make_invs, make_exits, lsearch_family,
                       lsearch_entry, lsearch_loop_entry, lsearch_found_return,
                       lsearch_comparator_return in PRE.
                     rewrite !E, !E0, !E1, !E2, !E3, !E4, !C in PRE.
                     destruct (prog s a) as [[sz q]|]; simpl in PRE; contradiction.
Qed.

Lemma lsearch_call_post_cases prog cmp same cs ps a s t :
  true_inv (get_postcondition prog
    (make_invs 0 prog (lsearch_family cmp same cs ps))
    (make_exits 0 prog (lsearch_family cmp same cs ps)) a s t) ->
  a = lsearch_comparator_return /\ lsearch_comparator_post same cs s.
Proof.
  intro PRE.
  destruct (N.eq_dec a lsearch_comparator_return) as [E|E].
  - subst a. split; [reflexivity|].
    unfold get_postcondition, make_invs, make_exits, lsearch_family,
      lsearch_entry, lsearch_loop_entry, lsearch_found_return,
      lsearch_comparator_return in PRE.
    destruct (prog s 0x56cf0) as [[sz q]|]; simpl in PRE;
      [exact PRE|contradiction].
  - destruct (N.eq_dec a lsearch_entry) as [E0|E0].
    + exfalso. subst a.
      unfold get_postcondition, make_invs, make_exits, lsearch_family,
        lsearch_entry, lsearch_loop_entry, lsearch_found_return,
        lsearch_comparator_return in PRE.
      destruct (prog s 0x56cc8) as [[sz q]|]; simpl in PRE; contradiction.
    + destruct (N.eq_dec a lsearch_loop_entry) as [E1|E1].
      * exfalso. subst a.
        unfold get_postcondition, make_invs, make_exits, lsearch_family,
          lsearch_entry, lsearch_loop_entry, lsearch_found_return,
          lsearch_comparator_return in PRE.
        destruct (prog s 0x56ce6) as [[sz q]|]; simpl in PRE; contradiction.
      * destruct (N.eq_dec a lsearch_found_return) as [E2|E2].
        -- exfalso. subst a.
           unfold get_postcondition, make_invs, make_exits, lsearch_family,
             lsearch_entry, lsearch_loop_entry, lsearch_found_return,
             lsearch_comparator_return in PRE.
           destruct (prog s 0x56cf6) as [[sz q]|]; simpl in PRE; contradiction.
        -- destruct (N.eq_dec a memcpy_entry) as [E3|E3].
           ** exfalso. subst a.
              unfold get_postcondition, make_invs, make_exits, lsearch_family,
                lsearch_entry, lsearch_loop_entry, lsearch_found_return,
                lsearch_comparator_return in PRE.
              destruct (prog s memcpy_entry) as [[sz q]|]; simpl in PRE; contradiction.
           ** destruct (N.eq_dec a memcpy_return) as [E4|E4].
              --- exfalso. subst a.
                  unfold get_postcondition, make_invs, make_exits, lsearch_family,
                    lsearch_entry, lsearch_loop_entry, lsearch_found_return,
                    lsearch_comparator_return in PRE.
                  destruct (prog s memcpy_return) as [[sz q]|]; simpl in PRE; contradiction.
              --- apply N.eqb_neq in E, E0, E1, E2, E3, E4.
                  unfold lsearch_entry, lsearch_loop_entry, lsearch_found_return,
                    lsearch_comparator_return in E, E0, E1, E2.
                  destruct (N.eq_dec a cmp) as [C|C].
                  ++ exfalso. subst a.
                     unfold get_postcondition, make_invs, make_exits, lsearch_family,
                       lsearch_entry, lsearch_loop_entry, lsearch_found_return,
                       lsearch_comparator_return in PRE.
                     rewrite !E, !E0, !E1, !E2, !E3, !E4, !N.eqb_refl in PRE.
                     destruct (prog s cmp) as [[sz q]|]; simpl in PRE; try contradiction.
                  ++ exfalso. apply N.eqb_neq in C.
                     unfold get_postcondition, make_invs, make_exits, lsearch_family,
                       lsearch_entry, lsearch_loop_entry, lsearch_found_return,
                       lsearch_comparator_return in PRE.
                     rewrite !E, !E0, !E1, !E2, !E3, !E4, !C in PRE.
                     destruct (prog s a) as [[sz q]|]; simpl in PRE; contradiction.
Qed.

Theorem lsearch_correct_with_memcpy :
  forall prog (EXT : prog_subset lsearch_armv7 prog) (same : N -> N -> Prop)
         ps t xs
         (ENTRY : startof t xs = (Addr lsearch_entry, ps))
         (MDL : models arm7typctx ps)
         (WTP : welltyped_prog arm7typctx prog)
         (CMP : forall cs ps0 t0 xs0,
            startof t0 xs0 = (Addr (lsearch_comparator_entry ps), cs) ->
            models arm7typctx cs ->
            satisfies_all prog
              (make_invs 0 prog (lsearch_family (lsearch_comparator_entry ps) same cs ps0))
              (make_exits 0 prog (lsearch_family (lsearch_comparator_entry ps) same cs ps0)) (xs0 :: t0))
         (MEMCPY : forall cs0 ps0 ms t0 xs0,
            startof t0 xs0 = (Addr memcpy_entry, ms) ->
            models arm7typctx ms -> lsearch_insert_tail same ps ms ->
            satisfies_all prog
              (make_invs 1 prog (lsearch_family (lsearch_comparator_entry ps) same cs0 ps0))
              (make_exits 1 prog (lsearch_family (lsearch_comparator_entry ps) same cs0 ps0)) (xs0 :: t0)),
    satisfies_all prog
      (make_invs 1 prog (lsearch_family (lsearch_comparator_entry ps) same ps ps))
      (make_exits 1 prog (lsearch_family (lsearch_comparator_entry ps) same ps ps)) (xs :: t).
Proof.
  intros prog EXT same ps t xs ENTRY MDL WTP CMP MEMCPY.
  apply prove_invs.
  - simpl. rewrite ENTRY.
    destruct (lsearch_armv7 ps lsearch_entry) as [[sz q]|] eqn:IL; [|discriminate].
    assert (IL' : prog ps lsearch_entry = Some (sz,q)) by (apply EXT; exact IL).
    eapply nextinv_here with (P := ps = ps).
    + unfold effinv, effexit, make_invs, make_exits, lsearch_family.
      rewrite IL'. reflexivity.
    + reflexivity.
  - intros t1 a1 s1 t2 UT SPL PRE.
    erewrite startof_prefix in ENTRY; try eassumption.
    eapply models_at_invariant; try eassumption.
    intro MDL1.
    pose proof (lsearch_pre_cases prog (lsearch_comparator_entry ps)
      same ps ps a1 s1 t1 PRE) as CASES.
    clear - ps same MDL MDL1 EXT CMP WTP MEMCPY UT ENTRY CASES.
    destruct CASES as [CASE|[CASE|CASE]]; destruct CASE as [A PRE]; subst a1.

    * simpl in PRE. subst s1.
      pose proof (getmem_bound 32 LittleE 4 (lsearch_pushmem ps) (ps R_R2)) as NB.
      change (lsearch_nmemb ps < 2^32) in NB.
      do 10 lsearch_step_ext EXT.
      unfold lsearch_loop, lsearch_frame. exists 0.
      split; [lia|].
      split; [elimstore; psimpl; reflexivity|].
      split; [unfold search_element; elimstore; psimpl; reflexivity|].
      split; [elimstore; psimpl; reflexivity|].
      split; [elimstore; psimpl; reflexivity|].
      split; [unfold lsearch_nmemb, lsearch_pushmem; elimstore; reflexivity|].
      split; [unfold lsearch_comparator; elimstore; psimpl; reflexivity|].
      split; [elimstore; psimpl; reflexivity|].
      split; [elimstore; psimpl; reflexivity|].
      split; [apply search_prefix_zero|].
      split; [exact NB|].
      split; [unfold lsearch_pushmem; psimpl; reflexivity|].
      elimstore; psimpl; reflexivity.

    * unfold lsearch_loop, lsearch_frame in PRE.
      destruct PRE as (i & IN & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 &
        PREFIX & NB & MEM & SP).
      destruct (N.eq_dec i (lsearch_nmemb ps)) as [IE|IE].
      -- subst i. do 2 lsearch_step_ext EXT.
         all: simpl in BC; try discriminate.
         do 7 lsearch_step_ext EXT.
         set (ms := update _ _ _). intro XP.
         assert (MDL2 : models arm7typctx ms).
         { eapply preservation_exec_prog with (s := ps); try eassumption.
           rewrite startof_app. exact ENTRY. }
         assert (CI : forall xs tr,
           make_invs 1 prog (lsearch_family (lsearch_comparator_entry ps) same ps ps) (xs :: tr) =
           make_invs 1 prog (lsearch_family (lsearch_comparator_entry ps) same ps ps) (xs :: nil))
           by (intros; reflexivity).
         assert (CX : forall xs tr,
           make_exits 1 prog (lsearch_family (lsearch_comparator_entry ps) same ps ps) (xs :: tr) =
           make_exits 1 prog (lsearch_family (lsearch_comparator_entry ps) same ps ps) (xs :: nil))
           by (intros; reflexivity).
         assert (XNIL : make_exits 1 prog
           (lsearch_family (lsearch_comparator_entry ps) same ps ps) nil = false)
           by reflexivity.
         apply (nextinv_apptrace prog _ _ true _ nil (Addr memcpy_entry, ms)).
         ++ intros xs tr. etransitivity; [apply CX|symmetry; apply CX].
         ++ match goal with |- nextinv' _ ?f _ _ _ =>
             replace f with (make_invs 1 prog
               (lsearch_family (lsearch_comparator_entry ps) same ps ps))
           end.
           all: try (extensionality tr; destruct tr; [reflexivity|];
             etransitivity; [apply CI|symmetry; apply CI]).
           apply (MEMCPY ps ps ms nil (Addr memcpy_entry, ms));
             [reflexivity|exact MDL2| |apply exec_prog_none|constructor; exact XNIL].
           unfold lsearch_insert_tail, lsearch_countmem.
           rewrite IE in PREFIX.
           split; [exact PREFIX|].
           split; [exact NB|].
           split; [unfold ms, search_element; psimpl; f_equal; apply N.add_comm|].
           split; [psimpl; reflexivity|].
           split; [psimpl; reflexivity|].
           split; [psimpl; reflexivity|].
           split; [psimpl; reflexivity|].
           split; [psimpl; reflexivity|].
           split; [psimpl; reflexivity|].
           split; [psimpl; reflexivity|].
           split; [psimpl; reflexivity|].
           split; [psimpl; reflexivity|].
           split; [psimpl; reflexivity|].
           split; [psimpl; reflexivity|].
           split; [psimpl; reflexivity|].
           split; [psimpl; reflexivity|].
           psimpl. reflexivity.
      -- do 2 lsearch_step_ext EXT.
         all: psimpl in BC;
           rewrite !N.mod_small in BC by (try exact NB; clear - IN NB; lia);
           destruct (i =? lsearch_nmemb ps) eqn:E;
           simpl in BC; try discriminate;
           first [apply N.eqb_eq in E| apply N.eqb_neq in E];
           try (exfalso; clear - IE E; lia).
         assert (HIN : i < lsearch_nmemb ps) by lia.
         do 3 lsearch_step_ext EXT. set (callee := update _ _ _).
         eapply models_after_steps. eassumption.
           exact WTP. intro MDL2.
         eapply (perform_call 0).
         ++ reflexivity.
         ++ intros ? ? ENTRY0. exact (CMP callee ps _ _ ENTRY0 MDL2).
         ++ reflexivity.
         ++ intros a' s' t2 ENTRY2 XP UT2 PRE.
            assert (MDL' : models arm7typctx s').
            { eapply preservation_exec_prog; try eassumption. }
            pose proof (lsearch_call_post_cases prog (lsearch_comparator_entry ps)
              same callee ps a' s' (t2 ++ t1) PRE) as [A POST].
            subst a'.
            unfold lsearch_comparator_post in POST.
            destruct POST as (ZERO & CM & CSP & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11).
            assert (ARG0 : callee R_R0 = ps R_R0).
            { unfold callee. psimpl. reflexivity. }
            assert (ARG1 : callee R_R1 = search_element (ps R_R1) (ps R_R3) i).
            { unfold callee. psimpl. reflexivity. }
            rewrite ARG0, ARG1 in ZERO.
            assert (CM' : s' V_MEM32 = lsearch_pushmem ps).
            { rewrite CM. unfold callee. elimstore. psimpl. reflexivity. }
            assert (CSP' : s' R_SP = (ps R_SP) ⊖ 40).
            { rewrite CSP. unfold callee. psimpl. exact SP. }
            assert (C4' : s' R_R4 = i).
            { rewrite C4. unfold callee. psimpl. first [reflexivity|exact R4]. }
            assert (C5' : s' R_R5 = search_element (ps R_R1) (ps R_R3) i).
            { rewrite C5. unfold callee. psimpl. first [reflexivity|exact R5]. }
            assert (C6' : s' R_R6 = ps R_R3).
            { rewrite C6. unfold callee. psimpl. first [reflexivity|exact R6]. }
            assert (C7' : s' R_R7 = ps R_R0).
            { rewrite C7. unfold callee. psimpl. first [reflexivity|exact R7]. }
            assert (C8' : s' R_R8 = lsearch_nmemb ps).
            { rewrite C8. unfold callee. psimpl. first [reflexivity|exact R8]. }
            assert (C9' : s' R_R9 = lsearch_comparator ps).
            { rewrite C9. unfold callee. psimpl. first [reflexivity|exact R9]. }
            assert (C10' : s' R_R10 = ps R_R2).
            { rewrite C10. unfold callee. psimpl. first [reflexivity|exact R10]. }
            assert (C11' : s' R_R11 = ps R_R1).
            { rewrite C11. unfold callee. psimpl. first [reflexivity|exact R11]. }
            destruct (s' R_R0 =? 0) eqn:ZR; revgoals.
            ** do 2 lsearch_step_ext EXT.
               all: psimpl in BC0; destruct (s' R_R0 =? 0) eqn:ZE;
                 simpl in BC0; try discriminate;
                 try (exfalso; clear - ZR ZE; congruence).
               do 2 lsearch_step_ext EXT.
               assert (NSAME : ~ same (ps R_R0) (search_element (ps R_R1) (ps R_R3) i)).
               { intro HIT. apply ZERO in HIT. apply N.eqb_neq in ZE. congruence. }
               unfold lsearch_loop, lsearch_frame. exists (i+1).
               split; [lia|].
               split.
               { psimpl. rewrite N.mod_small by (clear - HIN NB; lia).
                 clear - HIN NB. lia. }
               split; [psimpl; rewrite <- search_element_succ; reflexivity|].
               split; [psimpl; first [reflexivity|exact C6']|].
               split; [psimpl; first [reflexivity|exact C7']|].
               split; [psimpl; first [reflexivity|exact C8']|].
               split; [psimpl; first [reflexivity|exact C9']|].
               split; [psimpl; first [reflexivity|exact C10']|].
               split; [psimpl; first [reflexivity|exact C11']|].
               split; [apply search_prefix_succ; [exact PREFIX| exact NSAME]|].
               split; [exact NB|].
               split; [psimpl; first [reflexivity|exact CM']|].
               psimpl. first [reflexivity|exact CSP'].
            ** do 2 lsearch_step_ext EXT.
               all: psimpl in BC0; destruct (s' R_R0 =? 0) eqn:ZE;
                 simpl in BC0; try discriminate;
                 try (exfalso; clear - ZR ZE; congruence).
               do 1 lsearch_step_ext EXT.
               assert (HIT : same (ps R_R0) (search_element (ps R_R1) (ps R_R3) i)).
               { apply ZERO. apply N.eqb_eq. exact ZE. }
               unfold lsearch_found_post, lsearch_frame. exists i.
               split; [exact HIN|].
               split; [exact PREFIX|].
               split; [exact HIT|].
               split; [psimpl; first [reflexivity|exact C5']|].
               split; [psimpl; first [reflexivity|exact CM']|].
               psimpl. first [reflexivity|exact CSP'].
    * intro XP.
      assert (MDL2 : models arm7typctx s1).
      { eapply preservation_exec_prog with (s := ps); try eassumption. }
      assert (CI : forall xs tr,
        make_invs 1 prog (lsearch_family (lsearch_comparator_entry ps) same ps ps) (xs :: tr) =
        make_invs 1 prog (lsearch_family (lsearch_comparator_entry ps) same ps ps) (xs :: nil))
        by (intros; reflexivity).
      assert (CX : forall xs tr,
        make_exits 1 prog (lsearch_family (lsearch_comparator_entry ps) same ps ps) (xs :: tr) =
        make_exits 1 prog (lsearch_family (lsearch_comparator_entry ps) same ps ps) (xs :: nil))
        by (intros; reflexivity).
      assert (XNIL : make_exits 1 prog
        (lsearch_family (lsearch_comparator_entry ps) same ps ps) nil = false)
        by reflexivity.
      apply (nextinv_apptrace prog _ _ false _ nil (Addr memcpy_entry, s1)).
      -- intros xs tr. etransitivity; [apply CX|symmetry; apply CX].
      -- match goal with |- nextinv' _ ?f _ _ _ =>
          replace f with (make_invs 1 prog
            (lsearch_family (lsearch_comparator_entry ps) same ps ps))
         end.
         all: try (extensionality tr; destruct tr; [reflexivity|];
           etransitivity; [apply CI|symmetry; apply CI]).
         apply (MEMCPY ps ps s1 nil (Addr memcpy_entry, s1));
           [reflexivity|exact MDL2|exact PRE|apply exec_prog_none|constructor; exact XNIL].
Qed.
