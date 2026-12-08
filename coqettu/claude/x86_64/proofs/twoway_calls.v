(* twoway_strstr -- the memcmp and memchr calls (cases of twoway_proof.v).  Written by Claude Opus 5.5
   (claude-opus-5-5) and checked by Rocq. *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.twoway_strstr_amd64 CoqEtTu.programs.memcmp_amd64 CoqEtTu.programs.memchr_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_compose CoqEtTu.lib.x64_tail
               CoqEtTu.lib.x64_callback CoqEtTu.lib.twoway_words.
Require Import CoqEtTu.proofs.strlen_proof CoqEtTu.proofs.memcmp_proof CoqEtTu.proofs.memchr_proof
               CoqEtTu.proofs.twoway_inv CoqEtTu.proofs.twoway_search CoqEtTu.proofs.twoway_mem.
Open Scope N.




Ltac enum_disj P :=
  let st := fresh "st" in let a := fresh "a" in let H := fresh "H" in let L := fresh "L" in
  intros st a H; destruct (P st a) eqn:L; [|contradiction]; clear H; revert L; unfold P;
  repeat first [ discriminate | match goal with |- context [match ?n with _ => _ end] => destruct n end ];
  intros; vm_compute; reflexivity.

Lemma memcmp_memchr_disj: forall s a, memcmp_amd64 s a <> None -> memchr_amd64 s a = None.
Proof. enum_disj memcmp_amd64. Qed.

Lemma tw_code_welltyped: welltyped_prog x64typctx twoway_code.
Proof.
  apply cb_welltyped; [exact twoway_strstr_amd64.welltyped|].
  apply cb_welltyped; [exact memcmp_amd64.welltyped | exact memchr_amd64.welltyped].
Qed.

Lemma memcmp_in_tw: prog_subset memcmp_amd64 twoway_code.
Proof. eapply prog_subset_trans; [apply cb_subset, memcmp_memchr_disj | apply prog_subset_updateall2]. Qed.

Lemma memchr_in_tw: prog_subset memchr_amd64 twoway_code.
Proof. eapply prog_subset_trans; [apply prog_subset_updateall2 | apply prog_subset_updateall2]. Qed.

Lemma memcmp_pp: forall m (M:memory) n Ln i p r, (forall j, j <= Ln -> M Ⓑ[n ⊕ j] = X m n j) -> p + i <= Ln ->
  memcmp_result M n ((n + p) mod 2^64) i r -> (r mod 2^32 = 0 <-> prefix_per (X m n) Ln i p).
Proof.
  intros m M n Ln i p r XM PI RES.
  assert (SH: forall j, j < i -> M Ⓑ[((n + p) mod 2^64) ⊕ j] = X m n (j + p)).
  { intros j J. rewrite <- XM by lia. f_equal. rewrite N.add_mod_idemp_l by discriminate. f_equal. lia. }
  destruct RES as [[EQ R0]|[K (KI & EQ & NE & RV)]].
  - split; intro H. split. exact PI. intros j J. rewrite <- XM by lia. rewrite (EQ j J), SH by exact J. reflexivity.
    rewrite R0. reflexivity.
  - rewrite XM, SH in NE by lia. split; intro H.
    + exfalso. apply NE. rewrite RV in H.
      assert (B1: X m n K < 256) by apply getmem_bound. assert (B2: X m n (K + p) < 256) by apply getmem_bound.
      rewrite XM, SH in H by lia. unfold msub in H. change (2^32) with 4294967296 in H.
      rewrite N.mod_mod in H by discriminate. clear - H B1 B2. lia.
    + exfalso. apply NE. apply H. exact KI.
Qed.

Lemma tw_memcmp: forall s0 m h n Lh Ln s2 t0, s0 R_RSP < 2^64 -> models x64typctx s2 ->
  PRE_AT s0 m h n Lh Ln 0x124755 s2 ->
  nextinv twoway_code (tw_invs s0 m h n Lh Ln) tw_exit false ((Addr 0x124755, s2) :: t0).
Proof.
  intros s0 m h n Lh Ln s2 t0 RB MDL1 PRE. unfold PRE_AT, tw_invs in PRE.
  destruct PRE as (i & p & IL & CR & P0 & PER & MIN & RDI & RBX & RSI & RDX & RBP & R13 & R14 & QI & QP & R15 & R12 &
                   (SF & SL & RSP & OK) & TB & LNH).
  pose proof OK as (NH & ZH & NN & ZN & LN0 & LB & LnB & OVh & OVn).
  assert (PI: p + i <= Ln) by exact (minper_le _ _ _ _ IL MIN).
  x64_step.
  match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s3 := S) end.
  apply (models_after_steps twoway_code _ _ _ _ s3 nil _ s2 t0 MDL1 tw_code_welltyped). intro MDL3.
  eapply (call_leaf_ni twoway_code memcmp_amd64 _ _ (memcmp_invs s3 (s3 V_MEM64) n (n ⊕ p) i) memcmp_exit).
  - exact memcmp_in_tw.
  - intros a st t' EXIT NOCODE. unfold memcmp_invs.
    repeat first
    [ reflexivity | discriminate EXIT | discriminate NOCODE
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  - intros t' [x' s''] START.
    apply memcmp_correct; [apply prog_subset_refl | exact START | exact MDL3 | reflexivity | | |];
      unfold s3; cb_reg; assumption.
  - intros a st t' NCD. unfold tw_invs, tw_exit.
    repeat first
    [ split | reflexivity | (exfalso; apply NCD; reflexivity)
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  - intros [[a|i'] st] t'; reflexivity.
  - intros [[a|i'] st] t'; reflexivity.
  - intros a st t' X. unfold memcmp_exit in X. addr_cases X; discriminate.
  - split; reflexivity.
  - intros. split; reflexivity.
  - intros a' s' t2 ENTRY' UT PRE.
    unfold get_postcondition in PRE.
    destruct (memcmp_exit _) eqn:EX; [|destruct PRE].
    unfold memcmp_exit in EX. addr_cases EX.
    all: simpl in PRE.
    all: apply (models_after_steps _ _ _ _ _ s' t2 _ s2 t0 MDL1 tw_code_welltyped).
    all: intro MDL4.
    all: destruct PRE as (RES & ME & RSP' & CS').
    all: assert (S3R: s3 R_RSP = BASE (s0 R_RSP) ⊖ 8) by (unfold s3; cb_reg; first [reflexivity | rewrite RSP; reflexivity]).
    all: assert (S3M: s3 V_MEM64 = s2 V_MEM64 [Ⓠ BASE (s0 R_RSP) ⊖ 8 := 0x12475a])
           by (unfold s3; cb_reg; first [reflexivity | rewrite RSP; reflexivity]).
    all: assert (RSP2: s' R_RSP = BASE (s0 R_RSP) ⊖ 8) by (rewrite RSP', S3R; reflexivity).
    all: assert (RA: s' V_MEM64 Ⓠ[BASE (s0 R_RSP) ⊖ 8] = 0x12475a) by (rewrite ME, S3M, getmem_setmem by lia; reflexivity).
    all: assert (RA1: s' V_MEM64 Ⓠ[s3 R_RSP] = 0x12475a) by (rewrite S3R; exact RA).
    all: destruct CS' as (D0 & D1 & D2 & D3 & D4 & D5).
    all: unfold s3 in D0, D1, D2, D3, D4, D5. all: rewrite !update_frame in D0, D1, D2, D3, D4, D5 by discriminate.
    all: rewrite RBX in D0; rewrite RBP in D1; rewrite R12 in D2; rewrite R13 in D3; rewrite R14 in D4; rewrite R15 in D5.
    all: assert (RA3: s3 V_MEM64 Ⓠ[BASE (s0 R_RSP) ⊖ 8] = 0x12475a) by (rewrite S3M, getmem_setmem by lia; reflexivity).
    all: assert (HB: h < 2^64) by (rewrite <- R12; apply (MDL1 R_R12 64); reflexivity).
    all: x64_step; rewrite ?RA3; repeat x64_step.
    all: clear MDL1 MDL3 MDL4.
    all: assert (BL: below16 (s0 R_RSP) (s2 V_MEM64) (s3 V_MEM64)) by (rewrite S3M; apply below16_push, RB).
    all: pose proof (below16_frame s0 m _ _ RB SF BL) as F3.
    all: pose proof (below16_slots s0 _ _ RB SL BL) as SL3.
    all: pose proof (below16_tbl s0 m _ _ n Ln RB BL TB) as TB3.
    all: assert (XM: forall j, j <= Ln -> s3 V_MEM64 Ⓑ[n ⊕ j] = X m n j)
           by (intros j J; rewrite getmem_mod_l; exact (frame_byte m _ _ n (Ln + 1) j F3 RB OVn ltac:(lia))).
    all: pose proof (memcmp_pp m (s3 V_MEM64) n Ln i p (s' R_RAX) XM PI RES) as PPI.
    all: assert (QI3: s3 V_MEM64 Ⓠ[BASE (s0 R_RSP)] = i ⊖ 1)
           by (rewrite <- QI; replace (BASE (s0 R_RSP)) with (BASE (s0 R_RSP) ⊕ 0) by (clear - RB; unfold BASE; mlia);
               apply below16_local; [exact RB | exact BL | lia]).
    all: assert (QP3: s3 V_MEM64 Ⓠ[BASE (s0 R_RSP) ⊕ 16] = p) by (rewrite <- QP; apply below16_local; [exact RB | exact BL | lia]).
    all: assert (NV: forall o o' (M:memory) v, o + 8 <= o' \/ o' + 8 <= o -> o + 8 <= 0x848 -> o' + 8 <= 0x848 ->
                   (M [Ⓠ o' + BASE (s0 R_RSP) := v]) Ⓠ[BASE (s0 R_RSP) ⊕ o] = M Ⓠ[BASE (s0 R_RSP) ⊕ o])
           by (intros o o' M v O1 O2 O3; apply getmem_noverlap; intros [i0 [j0 [I0 [J0 E0]]]]; clear - O1 O2 O3 I0 J0 E0 RB;
               unfold BASE in *; mlia).
    all: assert (NV0: forall o' (M:memory) v, 8 <= o' -> o' + 8 <= 0x848 ->
                   (M [Ⓠ o' + BASE (s0 R_RSP) := v]) Ⓠ[BASE (s0 R_RSP)] = M Ⓠ[BASE (s0 R_RSP)])
           by (intros o' M v O1 O2; apply getmem_noverlap; intros [i0 [j0 [I0 [J0 E0]]]]; clear - O1 O2 I0 J0 E0 RB;
               unfold BASE in *; mlia).
    all: assert (SV: forall o (M:memory) v, v < 2^64 -> (M [Ⓠ o + BASE (s0 R_RSP) := v]) Ⓠ[BASE (s0 R_RSP) ⊕ o] = v)
           by (intros o M v V;
               replace (BASE (s0 R_RSP) ⊕ o) with ((o + BASE (s0 R_RSP)) mod 2^64) by (f_equal; lia);
               rewrite getmem_mod_l, getmem_setmem by lia; apply N.mod_small; exact V).
    all: assert (LS: forall (M:memory) o v, stack_frame m M (s0 R_RSP) FR -> slots s0 M -> tbl m M n (BASE (s0 R_RSP)) Ln ->
                   o + 8 <= 32 -> stack_frame m (M [Ⓠ o + BASE (s0 R_RSP) := v]) (s0 R_RSP) FR /\
                   slots s0 (M [Ⓠ o + BASE (s0 R_RSP) := v]) /\ tbl m (M [Ⓠ o + BASE (s0 R_RSP) := v]) n (BASE (s0 R_RSP)) Ln)
           by (intros M o v F S T O; destruct (frame_local_store s0 m M (o + BASE (s0 R_RSP)) 8 v RB ltac:(lia) ltac:(lia)
                  ltac:(clear - RB O; unfold BASE; mlia) F S) as [F' S']; split; [exact F'|split; [exact S'|]];
               apply tbl_store; [intros o' O1 O2 [i0 [j0 [I0 [J0 E0]]]]; clear - O O1 O2 I0 J0 E0 RB; unfold BASE in *; mlia | exact T]).
    all: assert (GB: Ln .| 63 < 2^64) by (apply N.lt_le_trans with (2^62); [|lia]; destruct OK as (_ & _ & _ & _ & _ & LB' & _); lia).
    all: assert (PER': forall (PP: prefix_per (X m n) Ln i p), period (X m n) Ln p)
           by (intros [_ PP] t' _ T'; destruct (N.lt_ge_cases t' i) as [H|H]; [apply PP, H | apply PER; lia]).
    all: assert (I1: ~ prefix_per (X m n) Ln i p -> 1 <= i)
           by (intros NP; destruct (N.eq_dec i 0) as [Z|Z]; [exfalso; apply NP; split; [exact PI | intros j J; lia] | lia]).
    (* the three outcomes, at each of memcmp's two RETs *)
    all: assert (ST0: forall a, a < 0 -> ~ occ_at m h n Ln a) by (intros a A; lia).
    all: assert (H0: h ⊕ 0 = h) by (rewrite N.add_0_r; apply N.mod_small, HB).
    all: lazymatch goal with
    | BC0: (_ <? _) = true |- _ =>
        (* non-periodic, shift max(ms, l-ms-1)+1 = i *)
        apply N.eqb_neq in BC; assert (NP: ~ prefix_per (X m n) Ln i p) by (rewrite <- PPI; exact BC);
        apply N.ltb_lt in BC0; specialize (I1 NP);
        exists i, i, 0, 0, 0, 0;
        destruct (LS (s3 V_MEM64) 24 0 F3 SL3 TB3 ltac:(lia)) as (F4 & S4 & T4);
        destruct (LS _ 16 i F4 S4 T4 ltac:(lia)) as (F5 & S5 & T5);
        destruct (LS _ 8 (Ln .| 63) F5 S5 T5 ltac:(lia)) as (F6 & S6 & T6);
        unfold srch, twf; cb_reg;
        refine (conj (conj F6 (conj S6 (conj eq_refl OK))) (conj _ (conj (N.le_refl 0) (conj (N.le_0_l _) (conj ST0 (conj (or_introl eq_refl) (conj T6 (conj LNH (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))))))))));
        [ split; [exact IL|]; split; [exact CR|]; split; [lia|]; split; [lia|]; right;
          exists p; split; [exact P0|]; split; [exact PER|]; split; [exact MIN|]; split; [exact NP|]; split; [exact I1|];
          split; [clear - BC0 I1 IL LnB; unfold msub in *; change (2^64) with 18446744073709551616 in *; lia | reflexivity]
        | rewrite !NV0 by lia; exact QI3
        | rewrite SV by exact GB; reflexivity
        | rewrite NV by lia; rewrite SV by (first [exact GB | lia | (unfold msub; apply N.mod_lt; discriminate)]); reflexivity
        | rewrite !NV by lia; rewrite SV by (first [exact GB | lia | (unfold msub; apply N.mod_lt; discriminate)]); reflexivity
        | first [exact H0 | exact (eq_sym H0)] | first [exact H0 | exact (eq_sym H0)]
        | first [reflexivity | exact D3] | first [reflexivity | exact D0] | first [reflexivity | exact D1] | first [reflexivity | exact D5] ]
    | BC0: (_ <? _) = false |- _ =>
        apply N.eqb_neq in BC; assert (NP: ~ prefix_per (X m n) Ln i p) by (rewrite <- PPI; exact BC);
        apply N.ltb_ge in BC0; specialize (I1 NP);
        exists i, (1 + Ln ⊖ i), 0, 0, 0, 0;
        destruct (LS (s3 V_MEM64) 24 0 F3 SL3 TB3 ltac:(lia)) as (F4 & S4 & T4);
        destruct (LS _ 16 (1 + Ln ⊖ i) F4 S4 T4 ltac:(lia)) as (F5 & S5 & T5);
        destruct (LS _ 8 (Ln .| 63) F5 S5 T5 ltac:(lia)) as (F6 & S6 & T6);
        unfold srch, twf; cb_reg;
        refine (conj (conj F6 (conj S6 (conj eq_refl OK))) (conj _ (conj (N.le_refl 0) (conj (N.le_0_l _) (conj ST0 (conj (or_introl eq_refl) (conj T6 (conj LNH (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))))))))));
        [ split; [exact IL|]; split; [exact CR|]; split; [clear - IL I1 LnB; mlia|]; split; [clear - IL I1 LnB; mlia|]; right;
          exists p; split; [exact P0|]; split; [exact PER|]; split; [exact MIN|]; split; [exact NP|]; split; [exact I1|];
          split; [clear - BC0 I1 IL LnB; unfold msub in *; change (2^64) with 18446744073709551616 in *; lia | reflexivity]
        | rewrite !NV0 by lia; exact QI3
        | rewrite SV by exact GB; reflexivity
        | rewrite NV by lia; rewrite SV by (first [exact GB | lia | (unfold msub; apply N.mod_lt; discriminate)]); reflexivity
        | rewrite !NV by lia; rewrite SV by (first [exact GB | lia | (unfold msub; apply N.mod_lt; discriminate)]); reflexivity
        | first [exact H0 | exact (eq_sym H0)] | first [exact H0 | exact (eq_sym H0)]
        | first [reflexivity | exact D3] | first [reflexivity | exact D0] | first [reflexivity | exact D1] | first [reflexivity | exact D5] ]
    | _ =>
        apply N.eqb_eq in BC; assert (PP: prefix_per (X m n) Ln i p) by (rewrite <- PPI; exact BC);
        exists i, p, (Ln - p), 0, 0, 0;
        destruct (LS (s3 V_MEM64) 24 (Ln ⊖ p) F3 SL3 TB3 ltac:(lia)) as (F4 & S4 & T4);
        destruct (LS _ 8 (Ln .| 63) F4 S4 T4 ltac:(lia)) as (F6 & S6 & T6);
        unfold srch, twf; cb_reg;
        refine (conj (conj F6 (conj S6 (conj eq_refl OK))) (conj _ (conj (N.le_refl 0) (conj (N.le_0_l _) (conj ST0 (conj (or_introl eq_refl) (conj T6 (conj LNH (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))))))))));
        [ split; [exact IL|]; split; [exact CR|]; split; [exact P0|]; split; [lia|]; left;
          split; [exact (PER' PP)|]; split; [exact PI|]; split; [exact MIN | reflexivity]
        | rewrite !NV0 by lia; exact QI3
        | rewrite SV by exact GB; reflexivity
        | rewrite !NV by lia; exact QP3
        | rewrite NV by lia; rewrite SV by (first [exact GB | lia | (unfold msub; apply N.mod_lt; discriminate)]); clear - PI LnB; mlia
        | first [exact H0 | exact (eq_sym H0)] | first [exact H0 | exact (eq_sym H0)]
        | first [reflexivity | exact D3] | first [reflexivity | exact D0] | first [reflexivity | exact D1] | first [reflexivity | exact D5] ]
    end.
Qed.

