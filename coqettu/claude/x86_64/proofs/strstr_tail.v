(* strstr -- the tail call to twoway_strstr for needles of 5+ bytes (case of strstr_proof.v).
   Written by Claude Opus 5.5 (claude-opus-5-5) and checked by Rocq. *)
Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.strstr_amd64 CoqEtTu.programs.strchr_amd64 CoqEtTu.programs.strchrnul_amd64
               CoqEtTu.programs.strlen_amd64 CoqEtTu.programs.twoway_strstr_amd64
               CoqEtTu.programs.memcmp_amd64 CoqEtTu.programs.memchr_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_compose CoqEtTu.lib.x64_tail
               CoqEtTu.lib.x64_callback.
Require Import CoqEtTu.proofs.strlen_proof CoqEtTu.proofs.strchrnul_proof CoqEtTu.proofs.strchr_proof
               CoqEtTu.proofs.twoway_inv CoqEtTu.proofs.twoway_calls CoqEtTu.proofs.twoway_proof
               CoqEtTu.proofs.strstr_inv CoqEtTu.proofs.strstr_win CoqEtTu.proofs.strstr_call.
Open Scope N.

Lemma tw_memchr_disj: forall s a, twoway_strstr_amd64 s a <> None -> memchr_amd64 s a = None.
Proof. enum_disj twoway_strstr_amd64. Qed.

Lemma tw_memcmp_disj: forall s a, twoway_strstr_amd64 s a <> None -> memcmp_amd64 s a = None.
Proof. enum_disj twoway_strstr_amd64. Qed.

Lemma tw_amd64_disj: forall s a, twoway_strstr_amd64 s a <> None -> updateall2 memcmp_amd64 memchr_amd64 s a = None.
Proof.
  intros s a H. unfold updateall2, updateall. rewrite (tw_memchr_disj s a H), (tw_memcmp_disj s a H). reflexivity.
Qed.

Lemma tw_in_tw: prog_subset twoway_strstr_amd64 twoway_code.
Proof. apply cb_subset, tw_amd64_disj. Qed.

Lemma tw_code_in_ss: prog_subset twoway_code strstr_code.
Proof. eapply prog_subset_trans; apply prog_subset_updateall2. Qed.

(* twoway's answer for h + k, with no occurrence before k, is strstr's answer for h *)
Lemma tw_result_shift: forall m m' h n Lh Ln k r, k <= Lh ->
  (forall j, j <= Lh -> m' Ⓑ[h ⊕ j] = m Ⓑ[h ⊕ j]) -> (forall j, j <= Ln -> m' Ⓑ[n ⊕ j] = m Ⓑ[n ⊕ j]) ->
  (forall q, q < k -> ~ occ_at m h n Ln q) -> tw_result m' (h ⊕ k) n (Lh - k) Ln r -> tw_result m h n Lh Ln r.
Proof.
  intros m m' h n Lh Ln k r KL HM NM NO RES.
  assert (OC: forall a, k + a + Ln <= Lh -> (occ_at m' (h ⊕ k) n Ln a <-> occ_at m h n Ln (k + a))).
  { intros a A. unfold occ_at, X, Y. split; intros O j J.
    - rewrite <- HM, <- NM by lia. rewrite <- (O j J).
      f_equal. rewrite N.add_mod_idemp_l by discriminate. f_equal. lia.
    - rewrite NM, <- (O j J) by lia. rewrite <- HM by lia.
      f_equal. rewrite N.add_mod_idemp_l by discriminate. f_equal. lia. }
  destruct RES as [(a & A1 & A2 & A3 & A4)|(R0 & A1)].
  - left. exists (k + a). split. lia. split. apply OC. lia. exact A2.
    split. intros q Q. destruct (N.lt_ge_cases q k) as [H|H]. apply NO, H.
      replace q with (k + (q - k)) by lia. intro O. apply (A3 (q - k)). lia. apply OC. lia. exact O.
    rewrite A4. rewrite N.add_mod_idemp_l by discriminate. f_equal. lia.
  - right. split. exact R0. intros a A. destruct (N.lt_ge_cases a k) as [H|H]. apply NO, H.
    replace a with (k + (a - k)) by lia. intro O. apply (A1 (a - k)). lia. apply OC. lia. exact O.
Qed.

Lemma ss_tail: forall s0 m h n Lh Ln s2 t0, s0 R_RSP < 2^64 -> models x64typctx s2 ->
  (forall j, j <= Lh -> h ⊕ j <> 0) ->
  (match ss_invs s0 m h n Lh Ln ((Addr 0x134a15, s2)::nil) with Some P => P | None => False end) ->
  nextinv strstr_code (ss_invs s0 m h n Lh Ln) ss_exit false ((Addr 0x134a15, s2) :: t0).
Proof.
  intros s0 m h n Lh Ln s2 t0 RB MDL1 HZ PRE. unfold ss_invs in PRE.
  destruct PRE as (k & KL & L5 & YK & NO & RAX & RDX & (SF & QN & RSP & CS & OK)).
  pose proof OK as (NH & ZH & NN & ZN & LB & LnB & OVh & OVn).
  do 4 x64_step.
  match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s5 := S) end.
  apply (models_after_steps strstr_code _ _ _ _ s5 _ _ s2 t0 MDL1 ss_code_welltyped). intro MDL5.
  assert (S5R: s5 R_RSP = s0 R_RSP) by (unfold s5; cb_reg; rewrite ?RSP; clear - RB; mlia).
  assert (S5M: s5 V_MEM64 = s2 V_MEM64) by (unfold s5; cb_reg; reflexivity).
  assert (S5D: s5 R_RDI = h ⊕ k) by (unfold s5; cb_reg; first [reflexivity | exact RAX]).
  assert (S5S: s5 R_RSI = n) by (unfold s5; cb_reg; first [reflexivity | exact RDX]).
  assert (CS5: callee_saved_eq s0 s5) by (unfold s5; callee_saved_tac).
  assert (HM: forall j, j <= Lh + (Ln .| 63) -> s5 V_MEM64 Ⓑ[h ⊕ j] = m Ⓑ[h ⊕ j])
    by (intros j J; rewrite S5M; apply (ss_byte s0 m h n Lh Ln); [exact SF | exact RB | exact OK | exact J | apply N.mod_mod; discriminate]).
  assert (NM: forall j, j <= Ln -> s5 V_MEM64 Ⓑ[n ⊕ j] = m Ⓑ[n ⊕ j])
    by (intros j J; rewrite S5M; apply (ss_nbyte s0 m h n Lh Ln); [exact SF | exact RB | exact OK | exact J | apply N.mod_mod; discriminate]).
  assert (HK: forall i, (h ⊕ k) ⊕ i = h ⊕ (k + i)) by (intro i; rewrite N.add_mod_idemp_l by discriminate; f_equal; lia).
  assert (TOK: tw_ok (s5 V_MEM64) (h ⊕ k) n (Lh - k) Ln (s5 R_RSP)).
  { rewrite S5R. split. intros i I. rewrite HK, HM by lia. apply NH. lia.
    split. rewrite HK, HM by lia. replace (k + (Lh - k)) with Lh by lia. exact ZH.
    split. intros i I. rewrite NM by lia. apply NN, I.
    split. rewrite NM by lia. exact ZN.
    split. lia. split. lia. split. lia.
    split. intros [x [y [X1 [Y1 E]]]]. apply OVh. exists (k + x), y. split. lia. split. exact Y1.
      rewrite <- E. rewrite N.add_mod_idemp_l by discriminate. f_equal. lia.
    exact OVn. }
  assert (THZ: (h ⊕ k) ⊕ (Lh - k) <> 0) by (rewrite HK; replace (k + (Lh - k)) with Lh by lia; apply HZ; lia).
  eapply (tail_leaf_ni strstr_code twoway_code _ _ (tw_invs s5 (s5 V_MEM64) (h ⊕ k) n (Lh - k) Ln) tw_exit).
  - exact tw_code_in_ss.
  - intros a st t' EXIT NOCODE. unfold tw_invs.
    repeat first
    [ reflexivity | discriminate EXIT | (vm_compute in NOCODE; discriminate NOCODE)
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  - intros t' [x' s''] START.
    apply twoway_correct; [apply tw_in_tw | apply memcmp_in_tw | apply memchr_in_tw | exact START | exact MDL5 | reflexivity
                          | exact S5D | exact S5S | exact TOK | exact THZ].
  - intros a st t' NC X2. unfold ss_invs, ss_exit. unfold tw_exit in X2.
    repeat first
    [ split | reflexivity | (exfalso; apply NC; reflexivity) | discriminate X2
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  - intros a st t' X2. unfold ss_exit, ss_invs, tw_invs. unfold tw_exit in X2.
    repeat first
    [ discriminate X2
    | (split; [reflexivity|]; unfold post_or_true, true_inv; intro POST)
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    all: destruct POST as (RES & SFt & RSPt & CSt).
    all: unfold ss_post.
    all: split; [apply (tw_result_shift m (s5 V_MEM64) h n Lh Ln k (st R_RAX)); [lia | intros j J; apply HM; lia | exact NM | exact NO | exact RES]|].
    all: split; [intros b B; rewrite SFt by (rewrite S5R; exact B); rewrite S5M; apply SF, B|].
    all: split; [rewrite RSPt; exact S5R | exact (callee_saved_eq_trans _ _ _ CS5 CSt)].
  - intros [[a|i] st] t'; reflexivity.
  - intros [[a|i] st] t'; reflexivity.
  - intros a st t' X. unfold tw_exit in X. addr_cases X; discriminate.
  - split; reflexivity.
  - intros. split; reflexivity.
Qed.
