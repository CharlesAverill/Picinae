(* bsearch -- binary search with an abstract three-way comparator

   The theorem proves a matching pointer or NULL.  Sortedness and transitivity
   of the semantic ordering imply that NULL excludes a match at every original
   array index.  Comparator correctness is an explicit hypothesis, not an axiom.
   The proof stops before the final POP because its ISA-mode-switch userop is
   unmodeled.

   Binary: coqettu/alpine_musl/armv7/lib/ld-musl-armhf.so.1, musl 1.2.6-r6,
   sha256 30ad527c462b535e1b83932f70f1b6f3b00d999f95683fc1c3a877d0ac8e779e.
   ELF bsearch 0x4a57d (Thumb), Ghidra image base 0x10000, lifted 0x5a57c.
 *)

From Stdlib Require Import NArith Lia.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import
  armv7_search signed_div_spec bsearch_armv7 bsearch_family.
Import ARM7Notations.
Open Scope N.
Open Scope bool.

Theorem bsearch_nwc : forall s1 s2, bsearch_armv7 s1 = bsearch_armv7 s2.
Proof. reflexivity. Qed.

Theorem bsearch_welltyped : welltyped_prog arm7typctx bsearch_armv7.
Proof. exact welltyped. Qed.

Ltac bsearch_effinv_ext EXT :=
  lazymatch goal with
  | |- effinv ?b ?p ?Inv ?xp ((Addr ?a, ?s) :: ?t) = ?r =>
      destruct (bsearch_armv7 s a) as [[sz q]|] eqn:IL; [|discriminate];
      assert (IL' : p s a = Some (sz,q)) by (apply EXT; exact IL);
      unfold effinv, effexit, make_invs, make_exits, bsearch_family;
      rewrite IL';
      lazymatch goal with
      | |- context [bsearch_comparator_entry ?ps0] =>
          destruct (a =? bsearch_comparator_entry ps0) eqn:AC;
          cbn [N.eqb N.compare]; reflexivity
      end
  end.

Ltac bsearch_invhere_ext EXT :=
  match goal with |- context [Addr ?a] =>
    eapply nextinv_here; [bsearch_effinv_ext EXT | hnf; psimpl_goal]
  end.

Ltac bsearch_maybe_invhere_ext EXT :=
  lazymatch goal with
  | |- nextinv ?p ?Inv ?xp ?b ((Addr ?a, ?s) :: ?t) =>
      lazymatch a with
      | 0x5a57c => bsearch_invhere_ext EXT
      | 0x5a590 => bsearch_invhere_ext EXT
      | 0x5a5b4 => bsearch_invhere_ext EXT
      | _ => idtac
      end
  end.

Ltac bsearch_step_ext EXT :=
  repeat match goal with [ H: MemAcc _ _ _ _ _ |- _ ] => clear H end;
  eapply NIStep;
    [bsearch_effinv_ext EXT | apply EXT; reflexivity | ISA_symbolic_interp];
  bsearch_maybe_invhere_ext EXT.

Lemma bsearch_pre_cases prog cmp lt cs ps a s t :
  true_inv (get_precondition prog
    (make_invs 1 prog (bsearch_family cmp lt cs ps))
    (make_exits 1 prog (bsearch_family cmp lt cs ps)) a s t) ->
  (a = bsearch_entry /\ s = ps) \/ (a = bsearch_loop_entry /\ bsearch_loop lt ps s).
Proof.
  intro PRE.
  destruct (N.eq_dec a bsearch_entry) as [E|E].
  - left. subst a. unfold bsearch_entry in *. split; [reflexivity|].
    unfold get_precondition, make_invs, make_exits, bsearch_family,
        bsearch_entry, bsearch_loop_entry, bsearch_return, bsearch_comparator_return in PRE.
    destruct (prog s 0x5a57c) as [[sz q]|]; simpl in PRE;
      [exact PRE|contradiction].
  - destruct (N.eq_dec a bsearch_loop_entry) as [E0|E0].
    + right. subst a. unfold bsearch_loop_entry in *. split; [reflexivity|].
      unfold get_precondition, make_invs, make_exits, bsearch_family,
        bsearch_entry, bsearch_loop_entry, bsearch_return, bsearch_comparator_return in PRE.
      destruct (prog s 0x5a590) as [[sz q]|]; simpl in PRE;
        [exact PRE|contradiction].
    + destruct (N.eq_dec a bsearch_return) as [E1|E1].
      * exfalso. subst a. unfold bsearch_return in *.
        unfold get_precondition, make_invs, make_exits, bsearch_family,
        bsearch_entry, bsearch_loop_entry, bsearch_return, bsearch_comparator_return in PRE.
        destruct (prog s 0x5a5b4) as [[sz q]|]; simpl in PRE; contradiction.
      * destruct (N.eq_dec a bsearch_comparator_return) as [E2|E2].
        -- exfalso. subst a. unfold bsearch_comparator_return in *.
           unfold get_precondition, make_invs, make_exits, bsearch_family,
        bsearch_entry, bsearch_loop_entry, bsearch_return, bsearch_comparator_return in PRE.
           destruct (prog s 0x5a59e) as [[sz q]|]; simpl in PRE; contradiction.
        -- apply N.eqb_neq in E, E0, E1, E2.
           unfold bsearch_entry, bsearch_loop_entry, bsearch_return,
             bsearch_comparator_return in E, E0, E1, E2.
           destruct (N.eq_dec a cmp) as [C|C].
           ** exfalso. subst a.
              unfold get_precondition, make_invs, make_exits, bsearch_family,
        bsearch_entry, bsearch_loop_entry, bsearch_return, bsearch_comparator_return in PRE.
              rewrite !E, !E0, !E1, !E2, !N.eqb_refl in PRE.
              destruct (prog s cmp) as [[sz q]|]; simpl in PRE; try contradiction.
           ** exfalso. apply N.eqb_neq in C.
              unfold get_precondition, make_invs, make_exits, bsearch_family,
        bsearch_entry, bsearch_loop_entry, bsearch_return, bsearch_comparator_return in PRE.
              rewrite !E, !E0, !E1, !E2, !C in PRE.
              destruct (prog s a) as [[sz q]|]; simpl in PRE; contradiction.
Qed.

Lemma bsearch_call_post_cases prog cmp lt cs ps a s t :
  true_inv (get_postcondition prog
    (make_invs 0 prog (bsearch_family cmp lt cs ps))
    (make_exits 0 prog (bsearch_family cmp lt cs ps)) a s t) ->
  a = bsearch_comparator_return /\ bsearch_comparator_post lt cs s.
Proof.
  intro PRE.
  destruct (N.eq_dec a bsearch_comparator_return) as [E|E].
  - subst a. split; [reflexivity|].
    unfold get_postcondition, make_invs, make_exits, bsearch_family,
        bsearch_entry, bsearch_loop_entry, bsearch_return, bsearch_comparator_return in PRE.
    destruct (prog s 0x5a59e) as [[sz q]|]; simpl in PRE;
      [exact PRE|contradiction].
  - destruct (N.eq_dec a bsearch_entry) as [E0|E0].
    + exfalso. subst a.
      unfold get_postcondition, make_invs, make_exits, bsearch_family,
        bsearch_entry, bsearch_loop_entry, bsearch_return, bsearch_comparator_return in PRE.
      destruct (prog s 0x5a57c) as [[sz q]|]; simpl in PRE; contradiction.
    + destruct (N.eq_dec a bsearch_loop_entry) as [E1|E1].
      * exfalso. subst a.
        unfold get_postcondition, make_invs, make_exits, bsearch_family,
        bsearch_entry, bsearch_loop_entry, bsearch_return, bsearch_comparator_return in PRE.
        destruct (prog s 0x5a590) as [[sz q]|]; simpl in PRE; contradiction.
      * destruct (N.eq_dec a bsearch_return) as [E2|E2].
        -- exfalso. subst a.
           unfold get_postcondition, make_invs, make_exits, bsearch_family,
        bsearch_entry, bsearch_loop_entry, bsearch_return, bsearch_comparator_return in PRE.
           destruct (prog s 0x5a5b4) as [[sz q]|]; simpl in PRE; contradiction.
        -- apply N.eqb_neq in E, E0, E1, E2.
           unfold bsearch_entry, bsearch_loop_entry, bsearch_return,
             bsearch_comparator_return in E, E0, E1, E2.
           destruct (N.eq_dec a cmp) as [C|C].
           ** exfalso. subst a.
              unfold get_postcondition, make_invs, make_exits, bsearch_family,
        bsearch_entry, bsearch_loop_entry, bsearch_return, bsearch_comparator_return in PRE.
              rewrite !E, !E0, !E1, !E2, !N.eqb_refl in PRE.
              destruct (prog s cmp) as [[sz q]|]; simpl in PRE; try contradiction.
           ** exfalso. apply N.eqb_neq in C.
              unfold get_postcondition, make_invs, make_exits, bsearch_family,
        bsearch_entry, bsearch_loop_entry, bsearch_return, bsearch_comparator_return in PRE.
              rewrite !E, !E0, !E1, !E2, !C in PRE.
              destruct (prog s a) as [[sz q]|]; simpl in PRE; contradiction.
Qed.

Theorem bsearch_correct :
  forall prog (EXT : prog_subset bsearch_armv7 prog) (lt : N -> N -> Prop)
         ps t xs
         (ENTRY : startof t xs = (Addr bsearch_entry, ps))
         (MDL : models arm7typctx ps)
         (WTP : welltyped_prog arm7typctx prog)
         (SORT : bsearch_sorted lt (ps R_R1) (ps R_R3) (ps R_R2))
         (TRANS : forall x y z, lt x y -> lt y z -> lt x z)
         (CMP : forall cs ps0 t0 xs0,
            startof t0 xs0 = (Addr (bsearch_comparator_entry ps), cs) ->
            models arm7typctx cs ->
            satisfies_all prog
              (make_invs 0 prog (bsearch_family (bsearch_comparator_entry ps) lt cs ps0))
              (make_exits 0 prog (bsearch_family (bsearch_comparator_entry ps) lt cs ps0)) (xs0 :: t0)),
    satisfies_all prog
      (make_invs 1 prog (bsearch_family (bsearch_comparator_entry ps) lt ps ps))
      (make_exits 1 prog (bsearch_family (bsearch_comparator_entry ps) lt ps ps)) (xs :: t).
Proof.
  intros prog EXT lt ps t xs ENTRY MDL WTP SORT TRANS CMP.
  apply prove_invs.
  - simpl. rewrite ENTRY.
    destruct (bsearch_armv7 ps bsearch_entry) as [[sz q]|] eqn:IL; [|discriminate].
    assert (IL' : prog ps bsearch_entry = Some (sz,q)) by (apply EXT; exact IL).
    eapply nextinv_here with (P := ps = ps).
    + unfold effinv, effexit, make_invs, make_exits, bsearch_family.
      rewrite IL'. reflexivity.
    + reflexivity.
  - intros t1 a1 s1 t2 UT SPL PRE.
    erewrite startof_prefix in ENTRY; try eassumption.
    eapply models_at_invariant; try eassumption.
    intro MDL1.
    pose proof (bsearch_pre_cases prog (bsearch_comparator_entry ps)
      lt ps ps a1 s1 t1 PRE) as CASES.
    clear - ps lt MDL1 EXT CMP WTP SORT TRANS CASES.
    destruct CASES as [CASE|CASE]; destruct CASE as [A PRE]; subst a1.

    * simpl in PRE. subst s1.
      pose proof (MDL1 R_R2 32 eq_refl) as NB.
      do 7 bsearch_step_ext EXT.
      unfold bsearch_loop, bsearch_frame. exists 0, (ps R_R2).
      split; [lia|].
      split; [elimstore; psimpl; reflexivity|].
      split; [unfold search_element; elimstore; psimpl; reflexivity|].
      split; [elimstore; psimpl; reflexivity|].
      split; [unfold bsearch_comparator; elimstore; psimpl; reflexivity|].
      split; [elimstore; psimpl; reflexivity|].
      split; [intros j HJ; lia|].
      split; [intros j HJ HJN; exfalso; simpl in HJ; lia|].
      split; [exact NB|].
      split; [unfold bsearch_pushmem; psimpl; reflexivity|].
      elimstore; psimpl; reflexivity.

    * unfold bsearch_loop, bsearch_frame in PRE.
      destruct PRE as (off & rem & BOUND & R4 & R6 & R7 & R8 & R9 &
        LEFT & RIGHT & NB & MEM & SP).
      destruct (N.eq_dec rem 0) as [RZ|RZ].
      -- subst rem. do 2 bsearch_step_ext EXT.
         do 2 bsearch_step_ext EXT.
         unfold bsearch_post, bsearch_frame. split.
         { right. split; [elimstore; psimpl; reflexivity|].
           rewrite RZ in RIGHT.
           eapply bsearch_no_same_bounds with (off := off) (rem := 0).
           - exact LEFT.
           - exact RIGHT.
           - reflexivity. }
         split; [elimstore; psimpl; reflexivity|].
         elimstore; psimpl; reflexivity.
      -- do 2 bsearch_step_ext EXT.
         all: destruct (rem =? 0) eqn:E; simpl in BC; try discriminate;
           first [apply N.eqb_eq in E| apply N.eqb_neq in E];
           try (exfalso; clear - RZ E; lia).
         assert (MIDLT : rem / 2 < rem) by (apply N.div_lt; lia).
         set (mid := rem / 2).
         assert (MIDBOUND : off + mid < ps R_R2) by (unfold mid; lia).
         do 4 bsearch_step_ext EXT. set (callee := update _ _ _).
         eapply models_after_steps. eassumption.
           exact WTP. intro MDL2.
         eapply (perform_call 0).
         ++ reflexivity.
         ++ intros. exact (CMP callee ps _ _ ENTRY MDL2).
         ++ reflexivity.
         ++ intros a' s' t2 ENTRY2 XP UT PRE.
            assert (MDL' : models arm7typctx s').
            { eapply preservation_exec_prog; try eassumption. }
            pose proof (bsearch_call_post_cases prog (bsearch_comparator_entry ps)
              lt callee ps a' s' (t2 ++ t1) PRE) as [A POST].
            subst a'.
            unfold bsearch_comparator_post in POST.
            destruct POST as (NEGREL & POSREL & ZEROREL & CM & CSP &
              C4 & C5 & C6 & C7 & C8 & C9 & C10).
            assert (ARG0 : callee R_R0 = ps R_R0).
            { unfold callee. psimpl. reflexivity. }
            assert (ARG1 : callee R_R1 = search_element (ps R_R1) (ps R_R3) (off + mid)).
            { unfold callee, mid. psimpl. rewrite N.shiftr_div_pow2. simpl.
              apply search_element_add. }
            rewrite ARG0, ARG1 in NEGREL, POSREL, ZEROREL.
            assert (CM' : s' V_MEM32 = bsearch_pushmem ps).
            { rewrite CM. unfold callee. elimstore. psimpl. reflexivity. }
            assert (CSP' : s' R_SP = (ps R_SP) ⊖ 32).
            { rewrite CSP. unfold callee. psimpl. exact SP. }
            assert (C4' : s' R_R4 = rem).
            { rewrite C4. unfold callee. psimpl. first [reflexivity|exact R4]. }
            assert (C5' : s' R_R5 = mid).
            { rewrite C5. unfold callee, mid. psimpl. rewrite N.shiftr_div_pow2. simpl. reflexivity. }
            assert (C6' : s' R_R6 = search_element (ps R_R1) (ps R_R3) off).
            { rewrite C6. unfold callee. psimpl. first [reflexivity|exact R6]. }
            assert (C7' : s' R_R7 = ps R_R3).
            { rewrite C7. unfold callee. psimpl. first [reflexivity|exact R7]. }
            assert (C8' : s' R_R8 = bsearch_comparator ps).
            { rewrite C8. unfold callee. psimpl. first [reflexivity|exact R8]. }
            assert (C9' : s' R_R9 = ps R_R0).
            { rewrite C9. unfold callee. psimpl. first [reflexivity|exact R9]. }
            assert (C10' : s' R_R10 = search_element (ps R_R1) (ps R_R3) (off + mid)).
            { rewrite C10. unfold callee, mid. psimpl. rewrite N.shiftr_div_pow2. simpl.
              apply search_element_add. }
            pose proof (MDL' R_R0 32 eq_refl) as R0B.
            destruct (slt 32 (s' R_R0) 0) eqn:NEG.
            ** assert (HNEG : lt (ps R_R0) (search_element (ps R_R1) (ps R_R3) (off + mid))).
               { apply NEGREL. apply N.eqb_eq. rewrite <- slt32_sign by exact R0B. exact NEG. }
               do 3 bsearch_step_ext EXT.
               all: psimpl in BC0;
                 rewrite msub_0_r, N.mod_small, slt32_nf in BC0 by exact R0B;
                 destruct (s' R_R0 >> 31 =? 0) eqn:SIGNZ; simpl in BC0; try discriminate;
                 rewrite slt32_sign in NEG by exact R0B; apply N.eqb_eq in NEG;
                 first [apply N.eqb_eq in SIGNZ| apply N.eqb_neq in SIGNZ];
                 try (exfalso; clear - NEG SIGNZ; lia).
               bsearch_step_ext EXT.
               unfold bsearch_loop, bsearch_frame. exists off, mid.
               split; [unfold mid; lia|].
               split; [psimpl; first [reflexivity|exact C5']|].
               split; [psimpl; first [reflexivity|exact C6']|].
               split; [psimpl; first [reflexivity|exact C7']|].
               split; [psimpl; first [reflexivity|exact C8']|].
               split; [psimpl; first [reflexivity|exact C9']|].
               split; [exact LEFT|].
               split.
               { apply bsearch_right_shrink with (rem := rem); try assumption.
                 unfold mid; lia. }
               split; [exact NB|].
               split; [psimpl; first [reflexivity|exact CM']|].
               psimpl. first [reflexivity|exact CSP'].
            ** do 3 bsearch_step_ext EXT.
               pose proof (sign_bound (s' R_R0) R0B) as SB.
               all: psimpl in BC0;
                 rewrite msub_0_r, N.mod_small, slt32_nf in BC0 by exact R0B;
                 destruct (s' R_R0 >> 31 =? 0) eqn:SIGNZ; simpl in BC0; try discriminate;
                 rewrite slt32_sign in NEG by exact R0B; apply N.eqb_neq in NEG;
                 first [apply N.eqb_eq in SIGNZ| apply N.eqb_neq in SIGNZ];
                 try (exfalso; clear - NEG SIGNZ SB; lia).
               destruct (s' R_R0 =? 0) eqn:ZR; revgoals.
               --- bsearch_step_ext EXT.
                   all: psimpl in BC1; destruct (s' R_R0 =? 0) eqn:ZE;
                     simpl in BC1; try discriminate;
                     try (exfalso; clear - ZR ZE; congruence).
                   do 3 bsearch_step_ext EXT.
                   assert (HPOS : lt (search_element (ps R_R1) (ps R_R3) (off + mid)) (ps R_R0)).
                   { apply POSREL. split.
                     - exact SIGNZ.
                     - apply N.eqb_neq. exact ZE. }
                   unfold bsearch_loop, bsearch_frame.
                   exists (off + mid + 1), (rem - (mid + 1)).
                   split; [unfold mid; lia|].
                   split.
                   { psimpl. rewrite bsearch_remaining by
                       (try exact MIDLT; clear - BOUND NB; lia).
                     clear - MIDLT. lia. }
                   split.
                   { psimpl. rewrite <- search_element_succ. reflexivity. }
                   split; [psimpl; first [reflexivity|exact C7']|].
                   split; [psimpl; first [reflexivity|exact C8']|].
                   split; [psimpl; first [reflexivity|exact C9']|].
                   split.
                   { apply bsearch_left_grow with (rem := rem); assumption. }
                   split.
                   { intros j HJ HJN. apply RIGHT; [|exact HJN]. unfold mid in *. lia. }
                   split; [exact NB|].
                   split; [psimpl; first [reflexivity|exact CM']|].
                   psimpl. first [reflexivity|exact CSP'].
               --- bsearch_step_ext EXT.
                   all: psimpl in BC1; destruct (s' R_R0 =? 0) eqn:ZE;
                     simpl in BC1; try discriminate;
                     try (exfalso; clear - ZR ZE; congruence).
                   bsearch_step_ext EXT.
                   assert (HIT : bsearch_same lt (ps R_R0)
                     (search_element (ps R_R1) (ps R_R3) (off + mid))).
                   { apply ZEROREL. apply N.eqb_eq. exact ZE. }
                   unfold bsearch_post, bsearch_frame. split.
                   { left. exists (off + mid). split; [exact MIDBOUND|].
                     split; [exact HIT|]. psimpl. first [reflexivity|exact C10']. }
                   split; [psimpl; first [reflexivity|exact CM']|].
                   psimpl. first [reflexivity|exact CSP'].
Qed.
