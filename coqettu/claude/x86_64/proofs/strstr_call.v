(* strstr -- the call to strchr and the dispatch on the needle length (case of strstr_proof.v).
   Written by Claude Opus 5.5 (claude-opus-5-5) and checked by Rocq. *)
Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.strstr_amd64 CoqEtTu.programs.strchr_amd64 CoqEtTu.programs.strchrnul_amd64
               CoqEtTu.programs.strlen_amd64 CoqEtTu.programs.twoway_strstr_amd64
               CoqEtTu.programs.memcmp_amd64 CoqEtTu.programs.memchr_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_compose CoqEtTu.lib.x64_callback.
Require Import CoqEtTu.proofs.strlen_proof CoqEtTu.proofs.strchrnul_proof CoqEtTu.proofs.strchr_proof
               CoqEtTu.proofs.index_proof CoqEtTu.proofs.twoway_inv CoqEtTu.proofs.strstr_inv CoqEtTu.proofs.strstr_win
               CoqEtTu.proofs.twoway_lor.
Open Scope N.

Ltac enum_disj P :=
  let st := fresh "st" in let a := fresh "a" in let H := fresh "H" in let L := fresh "L" in
  intros st a H; destruct (P st a) eqn:L; [|contradiction]; clear H; revert L; unfold P;
  repeat first [ discriminate | match goal with |- context [match ?n with _ => _ end] => destruct n end ];
  intros; vm_compute; reflexivity.

Lemma strchr_prog_tw_disj: forall s a, strchr_program s a <> None -> twoway_code s a = None.
Proof.
  intros s a H. unfold strchr_program, strchrnul_program, updateall2, updateall in H.
  destruct (strlen_amd64 s a) eqn:L1.
  - revert L1. unfold strlen_amd64.
    repeat first [ discriminate | match goal with |- context [match ?n with _ => _ end] => destruct n end ];
    intros; vm_compute; reflexivity.
  - destruct (strchrnul_amd64 s a) eqn:L2.
    + revert L2. unfold strchrnul_amd64.
      repeat first [ discriminate | match goal with |- context [match ?n with _ => _ end] => destruct n end ];
      intros; vm_compute; reflexivity.
    + destruct (strchr_amd64 s a) eqn:L3; [|contradiction].
      revert L3. unfold strchr_amd64.
      repeat first [ discriminate | match goal with |- context [match ?n with _ => _ end] => destruct n end ];
      intros; vm_compute; reflexivity.
Qed.

Lemma strchr_prog_in_ss: prog_subset strchr_program strstr_code.
Proof.
  eapply prog_subset_trans; [apply cb_subset, strchr_prog_tw_disj | apply prog_subset_updateall2].
Qed.

Lemma ss_code_welltyped: welltyped_prog x64typctx strstr_code.
Proof.
  apply cb_welltyped; [exact strstr_amd64.welltyped|].
  apply cb_welltyped; [exact strchr_program_welltyped|].
  apply cb_welltyped; [exact twoway_strstr_amd64.welltyped|].
  apply cb_welltyped; [exact memcmp_amd64.welltyped | exact memchr_amd64.welltyped].
Qed.

Lemma ss_call: forall s0 m h n Lh Ln s2 t0, s0 R_RSP < 2^64 -> models x64typctx s2 ->
  (forall j, j <= Lh -> h ⊕ j <> 0) ->
  (match ss_invs s0 m h n Lh Ln ((Addr 0x1349b8, s2)::nil) with Some P => P | None => False end) ->
  nextinv strstr_code (ss_invs s0 m h n Lh Ln) ss_exit false ((Addr 0x1349b8, s2) :: t0).
Proof.
  intros s0 m h n Lh Ln s2 t0 RB MDL1 HZ PRE. unfold ss_invs in PRE.
  destruct PRE as (LN0 & MEM & RDI & RSI & (SF & QN & RSP & CS & OK)).
  pose proof OK as (NH & ZH & NN & ZN & LB & LnB & OVh & OVn).
  x64_step.
  match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s3 := S) end.
  apply (models_after_steps strstr_code _ _ _ _ s3 nil _ s2 t0 MDL1 ss_code_welltyped). intro MDL3.
  assert (S3M: s3 V_MEM64 = s2 V_MEM64 [Ⓠ s0 R_RSP ⊖ 32 := 0x1349bd]) by (unfold s3; cb_reg; rewrite ?RSP, ?MEM; reflexivity).
  assert (F3: stack_frame m (s3 V_MEM64) (s0 R_RSP) FR) by (rewrite S3M; apply stack_frame_store; [unfold FR; lia | unfold FR; lia | exact SF]).
  assert (YM: forall j, j <= Lh + (Ln .| 63) -> s3 V_MEM64 Ⓑ[h ⊕ j] = Y m h j)
    by (intros j J; apply (ss_byte s0 m h n Lh Ln); try assumption; apply N.mod_mod; discriminate).
  assert (NB: n < 2^64) by (rewrite <- QN; apply getmem_bound).
  assert (X0: m Ⓑ[n] = X m n 0) by (unfold X; rewrite N.add_0_r, N.mod_small by exact NB; reflexivity).
  assert (C8: scast 8 32 (m Ⓑ[n]) mod 2^8 = X m n 0) by (rewrite X0; apply sx_low8, getmem_bound).
  assert (S3R: s3 R_RSP = s0 R_RSP ⊖ 32) by (unfold s3; cb_reg; rewrite ?RSP; clear - RB; mlia).
  eapply (call_leaf_ni strstr_code strchr_program _ _ (strchr_invs s3 (s3 V_MEM64) h (scast 8 32 (m Ⓑ[n])))
            strchr_exit).
  - exact strchr_prog_in_ss.
  - intros a st t' EXIT NOCODE. unfold strchr_invs.
    unfold strchr_program, strchrnul_program, updateall2, updateall in NOCODE.
    repeat first
    [ reflexivity | discriminate EXIT | discriminate NOCODE
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  - intros t' [x' s''] START. apply strchr_correct; first
      [ apply strchr_in_prog | apply strchrnul_in_prog | apply strlen_in_prog
      | exact START | exact MDL3 | reflexivity | (unfold s3; cb_reg; assumption) | idtac ].
    exists Lh. split. intros j J. rewrite YM by lia. apply NH, J. split. rewrite YM by lia. exact ZH.
    rewrite S3R. intros [x [y [X1 [Y1 E]]]]. apply OVh. exists x, (FR - 80 + y). split. lia. split. unfold FR; lia.
    clear - E RB. unfold FR in *. mlia.
  - intros a st t' NC. unfold ss_invs, ss_exit.
    unfold strchr_program, strchrnul_program, updateall2, updateall in NC.
    repeat first
    [ split | reflexivity | (exfalso; apply NC; reflexivity)
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  - intros [[a|i] st] t'; reflexivity.
  - intros [[a|i] st] t'; reflexivity.
  - intros a st t' X. unfold strchr_exit in X. addr_cases X; discriminate.
  - split; reflexivity.
  - intros. split; reflexivity.
  - intros a' s' t2 ENTRY' UT PRE.
    unfold get_postcondition in PRE.
    destruct (strchr_exit _) eqn:EX; [|destruct PRE].
    unfold strchr_exit in EX. addr_cases EX.
    simpl in PRE.
    apply (models_after_steps _ _ _ _ _ s' t2 _ s2 t0 MDL1 ss_code_welltyped). intro MDL4.
    destruct PRE as (RES & SFc & RSP' & CS').
    rewrite C8 in RES.
    assert (F4: stack_frame m (s' V_MEM64) (s0 R_RSP) FR).
    { intros b B. rewrite SFc. apply F3, B. rewrite S3R. clear - B RB. unfold FR in *. unfold msub in *. mlia. }
    assert (RA: s' V_MEM64 Ⓠ[s0 R_RSP ⊖ 32] = 0x1349bd).
    { rewrite <- S3R, (stack_frame_get8 _ _ _ 48 _ SFc) by (try lia; rewrite S3R; clear - RB; mlia).
      rewrite S3R, S3M, getmem_setmem by lia. reflexivity. }
    assert (QN4: s' V_MEM64 Ⓠ[s0 R_RSP ⊖ 16] = n).
    { rewrite (stack_frame_get8 _ _ _ 48 _ SFc) by (try lia; rewrite S3R; clear - RB; mlia).
      rewrite S3M, getmem_noverlap, QN by (intros [i0 [j0 [I0 [J0 E0]]]]; clear - I0 J0 E0 RB; mlia). reflexivity. }
    destruct CS' as (D0 & D1 & D2 & D3 & D4 & D5).
    unfold s3 in D0, D1, D2, D3, D4, D5. rewrite !update_frame in D0, D1, D2, D3, D4, D5 by discriminate.
    destruct RES as (k & CF & RK).
    clear MDL1 MDL3 SFc SF.
    destruct CS as (C0 & C1 & C2 & C3 & C4 & C5).
    rewrite C0 in D0; rewrite C1 in D1; rewrite C2 in D2; rewrite C3 in D3; rewrite C4 in D4; rewrite C5 in D5.
    assert (CS4: callee_saved_eq s0 s') by (repeat split; assumption).
    clear C0 C1 C2 C3 C4 C5 D0 D1 D2 D3 D4 D5.
    assert (YM4: forall j a, j <= Lh + (Ln .| 63) -> a mod 2^64 = (h + j) mod 2^64 -> s' V_MEM64 Ⓑ[a] = Y m h j)
      by (intros j a J A; apply (ss_byte s0 m h n Lh Ln); assumption).
    assert (XM4: forall j a, j <= Ln -> a mod 2^64 = (n + j) mod 2^64 -> s' V_MEM64 Ⓑ[a] = X m n j)
      by (intros j a J A; apply (ss_nbyte s0 m h n Lh Ln); assumption).
    assert (YK3: forall j, j <= Lh + (Ln .| 63) -> s3 V_MEM64 Ⓑ[h ⊕ j] = Y m h j) by exact YM.
    (* where strchr stopped *)
    assert (KL: k <= Lh).
    { destruct (N.le_gt_cases k Lh) as [H|H]. exact H. exfalso. destruct (CF Lh H) as [Z _]. rewrite YK3 in Z by lia. exact (Z ZH). }
    assert (CFY: forall q, q < k -> Y m h q <> X m n 0) by (intros q Q; destruct (CF q Q) as [_ Z]; rewrite YK3 in Z by lia; exact Z).
    assert (CFZ: forall q, q < k -> Y m h q <> 0) by (intros q Q; destruct (CF q Q) as [Z _]; rewrite YK3 in Z by lia; exact Z).
    assert (X0N: X m n 0 <> 0) by (apply NN; exact LN0).
    assert (NOK: forall q, q < k -> ~ occ_at m h n Ln q)
      by (intros q Q OC; apply (CFY q Q); rewrite <- (N.add_0_r q); apply OC, LN0).
    assert (LNB: forall j, (forall i, i <= j -> X m n i <> 0) -> j < Ln)
      by (intros j J; destruct (N.lt_ge_cases j Ln) as [H|H]; [exact H | exfalso; apply (J Ln H); exact ZN]).
    assert (LNE: forall j, X m n j = 0 -> (forall i, i < j -> X m n i <> 0) -> Ln = j)
      by (intros j J I; destruct (N.lt_trichotomy j Ln) as [H|[H|H]]; [exfalso; exact (NN j H J) | symmetry; exact H | exfalso; exact (I Ln H ZN)]).
    assert (LHE: forall j, Y m h j = 0 -> (forall i, i < j -> Y m h i <> 0) -> Lh = j)
      by (intros j J I; destruct (N.lt_trichotomy j Lh) as [H|[H|H]]; [exfalso; exact (NH j H J) | symmetry; exact H | exfalso; exact (I Lh H ZH)]).
    destruct RK as [(YK & RAX)|(YK & XN & RAX)].
    + (* found the first letter at k *)
      rewrite YK3 in YK by lia.
      assert (KLt: k < Lh) by (destruct (N.lt_ge_cases k Lh) as [H|H]; [exact H | exfalso; apply X0N; rewrite <- YK; replace k with Lh by lia; exact ZH]).
      pose proof (ge63_lor Ln) as G63.
      assert (YB0: s' V_MEM64 Ⓑ[h + k] = Y m h k) by (apply YM4; [lia | reflexivity]).
      assert (YB1: s' V_MEM64 Ⓑ[1 + h + k] = Y m h (k + 1)) by (apply YM4; [lia | f_equal; lia]).
      assert (YB1': s' V_MEM64 Ⓑ[1 + (h + k)] = Y m h (k + 1)) by (apply YM4; [lia | f_equal; lia]).
      assert (YB2: s' V_MEM64 Ⓑ[2 + h + k] = Y m h (k + 2)) by (apply YM4; [lia | f_equal; lia]).
      assert (YB2': s' V_MEM64 Ⓑ[2 + (h + k)] = Y m h (k + 2)) by (apply YM4; [lia | f_equal; lia]).
      assert (YB3: s' V_MEM64 Ⓑ[3 + h + k] = Y m h (k + 3)) by (apply YM4; [lia | f_equal; lia]).
      assert (YB3': s' V_MEM64 Ⓑ[3 + (h + k)] = Y m h (k + 3)) by (apply YM4; [lia | f_equal; lia]).
      assert (XB0: s' V_MEM64 Ⓑ[n] = X m n 0) by (apply XM4; [lia | rewrite N.add_0_r; reflexivity]).
      assert (XB1: s' V_MEM64 Ⓑ[1 + n] = X m n 1) by (apply XM4; [lia | f_equal; lia]).
      assert (XB2: X m n 1 <> 0 -> s' V_MEM64 Ⓑ[2 + n] = X m n 2)
        by (intro Z; apply XM4; [enough (1 < Ln) by lia; apply (LNB 1); intros i I; destruct (N.eq_dec i 0) as [->|E]; [exact X0N | replace i with 1 by lia; exact Z] | f_equal; lia]).
      assert (XB3: X m n 1 <> 0 -> X m n 2 <> 0 -> s' V_MEM64 Ⓑ[3 + n] = X m n 3)
        by (intros Z1 Z2; apply XM4; [enough (2 < Ln) by lia; apply (LNB 2); intros i I; destruct (N.lt_trichotomy i 1) as [E|[E|E]];
            [replace i with 0 by lia; exact X0N | rewrite E; exact Z1 | replace i with 2 by lia; exact Z2] | f_equal; lia]).
      assert (XB4: X m n 1 <> 0 -> X m n 2 <> 0 -> X m n 3 <> 0 -> s' V_MEM64 Ⓑ[4 + n] = X m n 4)
        by (intros Z1 Z2 Z3; apply XM4; [enough (3 < Ln) by lia; apply (LNB 3); intros i I; destruct (N.lt_trichotomy i 1) as [E|[E|E]];
            [replace i with 0 by lia; exact X0N | rewrite E; exact Z1 | destruct (N.eq_dec i 2) as [->|E2]; [exact Z2 | replace i with 3 by lia; exact Z3]] | f_equal; lia]).
      assert (YNZ: forall j, j < k -> Y m h j <> 0) by exact CFZ.
      assert (FY: forall q, q < k + 1 -> Y m h q <> 0)
        by (intros q Q; destruct (N.lt_ge_cases q k) as [H|H]; [apply CFZ, H | replace q with k by lia; rewrite YK; exact X0N]).
      assert (FY2: Y m h (k + 1) <> 0 -> forall q, q < k + 2 -> Y m h q <> 0)
        by (intros Z q Q; destruct (N.lt_ge_cases q (k + 1)) as [H|H]; [apply FY, H | replace q with (k + 1) by lia; exact Z]).
      assert (FY3: Y m h (k + 1) <> 0 -> Y m h (k + 2) <> 0 -> forall q, q < k + 3 -> Y m h q <> 0)
        by (intros Z1 Z2 q Q; destruct (N.lt_ge_cases q (k + 2)) as [H|H]; [apply (FY2 Z1), H | replace q with (k + 2) by lia; exact Z2]).
      x64_step. rewrite ?S3R, ?RA. repeat x64_step.
      all: rewrite ?QN4 in *.
      all: rewrite ?rol16, ?rol16q, ?rol16m, ?bswap4 in *.
      all: rewrite ?YB0, ?YB1, ?YB1', ?YB2, ?YB2', ?YB3, ?YB3', ?XB0, ?XB1 in *.
      all: try (rewrite (XB2 ltac:(apply N.eqb_neq; exact BC0)) in *).
      all: try (rewrite (XB3 ltac:(apply N.eqb_neq; exact BC0) ltac:(apply N.eqb_neq; exact BC2)) in *).
      all: try (rewrite (XB4 ltac:(apply N.eqb_neq; exact BC0) ltac:(apply N.eqb_neq; exact BC2) ltac:(apply N.eqb_neq; exact BC4)) in *).
      all: assert (NXT: forall j, j <= Lh -> Y m h j <> 0 -> j < Lh)
             by (intros j J Z; destruct (N.eq_dec j Lh) as [->|E]; [exfalso; exact (Z ZH) | lia]).
      all: assert (RET: forall j, k + j = Lh -> j < Ln -> tw_result m h n Lh Ln 0 /\ stack_frame m (s' V_MEM64) (s0 R_RSP) FR /\
                      s0 R_RSP mod 2^64 = s0 R_RSP)
             by (intros j J1 J2; split; [right; split; [reflexivity|]; intros a A; apply NOK; lia | split; [exact F4 | apply N.mod_small, RB]]).
      all: assert (SSF: forall st:store, st V_MEM64 = s' V_MEM64 -> st R_RSP = s0 R_RSP ⊖ 24 -> callee_saved_eq s0 st ->
                      ssf s0 m h n Lh Ln st)
             by (intros st E1 E2 E3; unfold ssf; rewrite E1, E2; exact (conj F4 (conj QN4 (conj eq_refl (conj E3 OK))))).
      all: first
      [ (* 5+ bytes: on to twoway *)
        apply N.eqb_neq in BC6; apply N.eqb_neq in BC4; apply N.eqb_neq in BC2; apply N.eqb_neq in BC0;
        assert (L5: 4 < Ln) by (apply (LNB 4); intros i I; destruct (N.lt_trichotomy i 2) as [E|[E|E]];
          [destruct (N.eq_dec i 0) as [->|E']; [exact X0N | replace i with 1 by lia; exact BC0] | rewrite E; exact BC2 |
           destruct (N.eq_dec i 3) as [->|E']; [exact BC4 | replace i with 4 by lia; exact BC6]]);
        exists k; split; [exact KLt|]; split; [exact L5|]; split; [exact YK|]; split; [exact NOK|];
        split; [reflexivity|]; split; [reflexivity|]; apply SSF; cb_reg; first [reflexivity | callee_saved_tac]
      | (* 4-byte needle *)
        apply N.eqb_eq in BC6; apply N.eqb_neq in BC4; apply N.eqb_neq in BC2; apply N.eqb_neq in BC0;
        assert (L4: Ln = 4) by (apply LNE; [exact BC6 | intros i I; destruct (N.lt_trichotomy i 2) as [E|[E|E]];
          [destruct (N.eq_dec i 0) as [->|E']; [exact X0N | replace i with 1 by lia; exact BC0] | rewrite E; exact BC2 |
           replace i with 3 by lia; exact BC4]]);
        apply N.eqb_neq in BC1; apply N.eqb_neq in BC3; apply N.eqb_neq in BC5;
        exists (k + 3); split; [exact L4|]; split; [lia|]; split;
        [assert (K1: k + 1 < Lh) by (apply NXT; [lia | exact BC1]); assert (K2: k + 2 < Lh) by (apply NXT; [lia | exact BC3]); lia|];
        split; [intros q Q; apply NOK; lia|]; split; [clear - KLt LB; mlia|]; split; [reflexivity|];
        split; [replace (k + 3 - 3) with k by lia; replace (k + 3 - 2) with (k + 1) by lia; replace (k + 3 - 1) with (k + 2) by lia; reflexivity|];
        apply SSF; cb_reg; first [reflexivity | callee_saved_tac]
      | (* 3 letters fit, the haystack ends at k + 3 *)
        apply N.eqb_eq in BC5; apply N.eqb_neq in BC4; apply N.eqb_neq in BC3; apply N.eqb_neq in BC2; apply N.eqb_neq in BC1;
        apply N.eqb_neq in BC0;
        assert (L4: 3 < Ln) by (apply (LNB 3); intros i I; destruct (N.lt_trichotomy i 2) as [E|[E|E]];
          [destruct (N.eq_dec i 0) as [->|E']; [exact X0N | replace i with 1 by lia; exact BC0] | rewrite E; exact BC2 |
           replace i with 3 by lia; exact BC4]);
        assert (LH: Lh = k + 3) by (apply LHE; [exact BC5 | exact (FY3 BC1 BC3)]);
        destruct (RET 3 ltac:(lia) L4) as (R1 & R2 & R3); split; [exact R1|]; split; [exact R2|]; split; [exact R3|]; callee_saved_tac
      | (* 3-byte needle *)
        apply N.eqb_eq in BC4; apply N.eqb_neq in BC2; apply N.eqb_neq in BC0;
        assert (L3: Ln = 3) by (apply LNE; [exact BC4 | intros i I; destruct (N.lt_trichotomy i 1) as [E|[E|E]];
          [replace i with 0 by lia; exact X0N | rewrite E; exact BC0 | replace i with 2 by lia; exact BC2]]);
        apply N.eqb_neq in BC1; apply N.eqb_neq in BC3;
        exists (k + 2); split; [exact L3|]; split; [lia|]; split;
        [assert (K1: k + 1 < Lh) by (apply NXT; [lia | exact BC1]); lia|];
        split; [intros q Q; apply NOK; lia|]; split; [clear - KLt LB; mlia|];
        split; [rewrite or3 by apply getmem_bound; reflexivity|];
        split; [rewrite or3 by apply getmem_bound; replace (k + 2 - 2) with k by lia; replace (k + 2 - 1) with (k + 1) by lia; reflexivity|];
        apply SSF; cb_reg; first [reflexivity | callee_saved_tac]
      | (* 2 letters fit, the haystack ends at k + 2 *)
        apply N.eqb_eq in BC3; apply N.eqb_neq in BC2; apply N.eqb_neq in BC1; apply N.eqb_neq in BC0;
        assert (L3: 2 < Ln) by (apply (LNB 2); intros i I; destruct (N.lt_trichotomy i 1) as [E|[E|E]];
          [replace i with 0 by lia; exact X0N | rewrite E; exact BC0 | replace i with 2 by lia; exact BC2]);
        assert (LH: Lh = k + 2) by (apply LHE; [exact BC3 | exact (FY2 BC1)]);
        destruct (RET 2 ltac:(lia) L3) as (R1 & R2 & R3); split; [exact R1|]; split; [exact R2|]; split; [exact R3|]; callee_saved_tac
      | (* 2-byte needle *)
        apply N.eqb_eq in BC2; apply N.eqb_neq in BC0;
        assert (L2: Ln = 2) by (apply LNE; [exact BC2 | intros i I; destruct (N.eq_dec i 0) as [->|E]; [exact X0N | replace i with 1 by lia; exact BC0]]);
        apply N.eqb_neq in BC1;
        exists (k + 1); split; [exact L2|]; split; [lia|]; split;
        [destruct (N.le_gt_cases (k + 1) Lh) as [H|H]; [exact H | exfalso; apply BC1; replace (k + 1) with Lh by lia; exact ZH]|];
        split; [intros q Q; apply NOK; lia|]; split; [clear - KLt LB; mlia|]; split; [reflexivity|];
        split; [replace (k + 1 - 1) with k by lia; reflexivity|];
        apply SSF; cb_reg; first [reflexivity | callee_saved_tac]
      | (* 1 letter fits, the haystack ends at k + 1 *)
        apply N.eqb_eq in BC1; apply N.eqb_neq in BC0;
        assert (L2: 1 < Ln) by (apply (LNB 1); intros i I; destruct (N.eq_dec i 0) as [->|E]; [exact X0N | replace i with 1 by lia; exact BC0]);
        assert (LH: Lh = k + 1) by (apply LHE; [exact BC1 | exact FY]);
        destruct (RET 1 ltac:(lia) L2) as (R1 & R2 & R3); split; [exact R1|]; split; [exact R2|]; split; [exact R3|]; callee_saved_tac
      | (* 1-byte needle: found at k *)
        apply N.eqb_eq in BC0; apply N.eqb_neq in BC;
        assert (L1: Ln = 1) by (apply LNE; [exact BC0 | intros i I; replace i with 0 by lia; exact X0N]);
        split; [left; exists k; split; [lia|]; split; [intros j J; replace j with 0 by lia; rewrite N.add_0_r; exact YK|];
                split; [exact NOK | reflexivity]|];
        split; [exact F4|]; split; [apply N.mod_small, RB|]; callee_saved_tac
      | (* strchr's pointer would be NULL: impossible *)
        apply N.eqb_eq in BC; exfalso; exact (HZ k ltac:(lia) BC) ].
    + (* the first letter does not occur *)
      rewrite YK3 in YK by lia.
      assert (KE: k = Lh) by (symmetry; apply LHE; [exact YK | exact CFZ]).
      x64_step. rewrite ?S3R, ?RA. repeat x64_step.
      split. right. split. reflexivity. intros a A. apply NOK. lia.
      split. exact F4. split. apply N.mod_small, RB. callee_saved_tac.
Qed.

Lemma ss_entry: forall s0 m h n Lh Ln s2 t0, s0 R_RSP < 2^64 -> models x64typctx s2 ->
  (match ss_invs s0 m h n Lh Ln ((Addr 0x1349a0, s2)::nil) with Some P => P | None => False end) ->
  nextinv strstr_code (ss_invs s0 m h n Lh Ln) ss_exit false ((Addr 0x1349a0, s2) :: t0).
Proof.
  intros s0 m h n Lh Ln s2 t0 RB MDL1 PRE. unfold ss_invs in PRE.
  destruct PRE as (MEM & RDI & RSI & RSP & CS & OK).
  pose proof OK as (NH & ZH & NN & ZN & LB & LnB & OVh & OVn).
  assert (HB: h < 2^64) by (rewrite <- RDI; apply (MDL1 R_RDI 64); reflexivity).
  assert (NB: n < 2^64) by (rewrite <- RSI; apply (MDL1 R_RSI 64); reflexivity).
  assert (X0: m Ⓑ[n] = X m n 0) by (unfold X; rewrite N.add_0_r, N.mod_small by exact NB; reflexivity).
  assert (C8: scast 8 32 (m Ⓑ[n]) mod 2^8 = X m n 0) by (rewrite X0; apply sx_low8, getmem_bound).
  repeat x64_step.
  all: rewrite ?C8 in *.
  - (* empty needle: h *)
    apply N.eqb_eq in BC.
    assert (L0: Ln = 0) by (destruct (N.eq_dec Ln 0) as [E|E]; [exact E | exfalso; exact (NN 0 ltac:(lia) BC)]).
    split. left. exists 0. split. lia. split. intros j J. lia. split. intros a A. lia.
      rewrite N.add_0_r. symmetry. apply N.mod_small, HB.
    split. apply stack_frame_refl. split. exact RSP. callee_saved_tac.
  - apply N.eqb_neq in BC.
    split. destruct (N.eq_dec Ln 0) as [E|E]; [exfalso; apply BC; rewrite E in ZN; unfold X; exact ZN | lia].
    split. reflexivity. split. reflexivity. split. apply sx_mod.
    unfold ssf. cb_reg. split. apply stack_frame_store; [unfold FR; lia | unfold FR; lia | apply stack_frame_refl].
    split. rewrite getmem_setmem by lia. apply N.mod_small, NB.
    split. reflexivity. split. callee_saved_tac. exact OK.
Qed.
