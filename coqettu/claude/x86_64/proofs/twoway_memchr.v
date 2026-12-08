(* twoway_strstr -- the memchr call (cases of twoway_proof.v).  Written by Claude Opus 5.5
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
               CoqEtTu.proofs.twoway_inv CoqEtTu.proofs.twoway_search CoqEtTu.proofs.twoway_mem
               CoqEtTu.proofs.twoway_calls CoqEtTu.proofs.twoway_lor.
Open Scope N.




(* where memchr(z, 0, l|63) stops: at the haystack's NUL, or nowhere before it *)
Lemma memchr_end: forall m (M:memory) h zo G Lh r, nilfree m h Lh -> m Ⓑ[h ⊕ Lh] = 0 -> zo <= Lh ->
  (forall j, j < G -> M Ⓑ[(h ⊕ zo) ⊕ j] = Y m h (zo + j)) ->
  memchr_result M (h ⊕ zo) (0 mod 2^8) G r ->
  (zo + G <= Lh /\ r = 0) \/ (Lh < zo + G /\ r = h ⊕ Lh).
Proof.
  intros m M h zo G Lh r NH ZH ZL YM [(K & KG & AB & Z & R)|(AB & R)].
  - right. rewrite YM in Z by exact KG. change (0 mod 2^8) with 0 in Z.
    assert (E: zo + K = Lh).
    { destruct (N.lt_trichotomy (zo + K) Lh) as [H|[H|H]]. exfalso. exact (NH _ H Z). exact H.
      exfalso. apply (AB (Lh - zo)). lia. rewrite YM by lia. replace (zo + (Lh - zo)) with Lh by lia. exact ZH. }
    split. lia. rewrite R, <- E. unfold Y. rewrite N.add_mod_idemp_l by discriminate. f_equal. lia.
  - left. split; [|exact R].
    destruct (N.le_gt_cases (zo + G) Lh) as [H|H]. exact H. exfalso.
    apply (AB (Lh - zo)). lia. rewrite YM by lia. replace (zo + (Lh - zo)) with Lh by lia. exact ZH.
Qed.

Lemma srch_upd16: forall s0 m h n Lh Ln i p mem0 a zo mem st a' zo' mem' (st':store),
  s0 R_RSP < 2^64 -> srch s0 m h n Lh Ln i p mem0 a zo mem st -> below16 (s0 R_RSP) (st V_MEM64) (st' V_MEM64) ->
  a' <= zo' -> zo' <= Lh -> (forall a'', a'' < a' -> ~ occ_at m h n Ln a'') -> memok m h n Ln i p mem0 a' mem' ->
  st' R_RSP = BASE (s0 R_RSP) -> st' R_R12 = h ⊕ zo' -> st' R_R14 = h ⊕ a' ->
  st' R_R13 = mem' -> st' R_RBX = n -> st' R_RBP = i -> st' R_R15 = Ln ->
  srch s0 m h n Lh Ln i p mem0 a' zo' mem' st'.
Proof.
  intros s0 m h n Lh Ln i p mem0 a zo mem st a' zo' mem' st' RB
    ((SF & SL & RSP & OK) & ST & _ & _ & _ & _ & TB & LNH & QI & QG & QP & QM & _) BL A1 A2 A3 A4 E2 E3 E4 E5 E6 E7 E8.
  assert (QI': st' V_MEM64 Ⓠ[BASE (s0 R_RSP)] = i ⊖ 1).
  { rewrite <- QI. replace (BASE (s0 R_RSP)) with (BASE (s0 R_RSP) ⊕ 0) by (clear - RB; unfold BASE; mlia).
    apply below16_local; [exact RB | exact BL | lia]. }
  unfold srch, twf.
  refine (conj (conj (below16_frame s0 m _ _ RB SF BL) (conj (below16_slots s0 _ _ RB SL BL) (conj E2 OK)))
    (conj ST (conj A1 (conj A2 (conj A3 (conj A4 (conj (below16_tbl s0 m _ _ n Ln RB BL TB) (conj LNH
    (conj QI' (conj _ (conj _ (conj _ (conj E3 (conj E4 (conj E5 (conj E6 (conj E7 E8))))))))))))))))).
  rewrite (below16_local s0 (st V_MEM64) (st' V_MEM64)) by (try assumption; lia). exact QG.
  rewrite (below16_local s0 (st V_MEM64) (st' V_MEM64)) by (try assumption; lia). exact QP.
  rewrite (below16_local s0 (st V_MEM64) (st' V_MEM64)) by (try assumption; lia). exact QM.
Qed.

Lemma tw_memchr: forall s0 m h n Lh Ln s2 t0, s0 R_RSP < 2^64 -> models x64typctx s2 -> h ⊕ Lh <> 0 ->
  PRE_AT s0 m h n Lh Ln 0x1247a7 s2 ->
  nextinv twoway_code (tw_invs s0 m h n Lh Ln) tw_exit false ((Addr 0x1247a7, s2) :: t0).
Proof.
  intros s0 m h n Lh Ln s2 t0 RB MDL1 HZ PRE. unfold PRE_AT, tw_invs in PRE.
  destruct PRE as (i & p & mem0 & a & zo & mem & SR & ZA & RDI & RSI & RDX).
  pose proof SR as ((SF & SL & RSP & OK) & ST & AZ & ZL & NO & MO & TB & LNH & QI & QG & QP & QM & R12 & R14 & R13 & RBX & RBP & R15).
  pose proof OK as (NH & ZH & NN & ZN & LN0 & LB & LnB & OVh & OVn).
  assert (GL: Ln <= Ln .| 63) by apply le_lor63.
  x64_step.
  match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s3 := S) end.
  apply (models_after_steps twoway_code _ _ _ _ s3 nil _ s2 t0 MDL1 tw_code_welltyped). intro MDL3.
  assert (S3R: s3 R_RSP = BASE (s0 R_RSP) ⊖ 8) by (unfold s3; cb_reg; first [reflexivity | rewrite RSP; reflexivity]).
  assert (S3M: s3 V_MEM64 = s2 V_MEM64 [Ⓠ BASE (s0 R_RSP) ⊖ 8 := 0x1247ac])
    by (unfold s3; cb_reg; first [reflexivity | rewrite RSP; reflexivity]).
  assert (BL3: below16 (s0 R_RSP) (s2 V_MEM64) (s3 V_MEM64)) by (rewrite S3M; apply below16_push, RB).
  pose proof (below16_frame s0 m _ _ RB SF BL3) as F3.
  assert (YM: forall j, j < Ln .| 63 -> s3 V_MEM64 Ⓑ[(h ⊕ zo) ⊕ j] = Y m h (zo + j)).
  { intros j J. apply (y_byte s0 m h n Lh Ln); try assumption. lia.
    rewrite N.mod_mod, N.add_mod_idemp_l by discriminate. f_equal. lia. }
  eapply (call_leaf_ni twoway_code memchr_amd64 _ _ (memchr_invs s3 (s3 V_MEM64) (h ⊕ zo) 0 (Ln .| 63)) memchr_exit).
  - exact memchr_in_tw.
  - intros a' st t' EXIT NOCODE. unfold memchr_invs.
    repeat first
    [ reflexivity | discriminate EXIT | discriminate NOCODE
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  - intros t' [x' s''] START.
    apply memchr_correct; [apply prog_subset_refl | exact START | exact MDL3 | reflexivity | unfold s3; cb_reg; assumption
                          | unfold s3; cb_reg; assumption | unfold s3; cb_reg; assumption |].
    rewrite S3R. intros [x [y [X1 [Y1 E]]]]. apply OVh. exists (zo + x), y. split. lia. split. unfold FR; lia.
    clear - E RB. unfold BASE, FR in *. mlia.
  - intros a' st t' NCD. unfold tw_invs, tw_exit.
    repeat first
    [ split | reflexivity | (exfalso; apply NCD; reflexivity)
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  - intros [[a'|i'] st] t'; reflexivity.
  - intros [[a'|i'] st] t'; reflexivity.
  - intros a' st t' X. unfold memchr_exit in X. addr_cases X; discriminate.
  - split; reflexivity.
  - intros. split; reflexivity.
  - intros a' s' t2 ENTRY' UT PRE.
    unfold get_postcondition in PRE.
    destruct (memchr_exit _) eqn:EX; [|destruct PRE].
    assert (POST: memchr_post s3 (s3 V_MEM64) (h ⊕ zo) 0 (Ln .| 63) s')
      by (unfold memchr_exit in EX; addr_cases EX; simpl in PRE; exact PRE).
    clear PRE.
    apply (models_after_steps _ _ _ _ _ s' t2 _ s2 t0 MDL1 tw_code_welltyped).
    intro MDL4.
    destruct POST as (RES & SFm & RSP' & CS').
    assert (RSP2: s' R_RSP = BASE (s0 R_RSP) ⊖ 8) by (rewrite RSP', S3R; reflexivity).
    assert (BL4: below16 (s0 R_RSP) (s3 V_MEM64) (s' V_MEM64)) by (apply below16_callee; [exact RB | rewrite <- S3R; exact SFm]).
    assert (BL: below16 (s0 R_RSP) (s2 V_MEM64) (s' V_MEM64)) by exact (below16_trans _ _ _ _ BL3 BL4).
    assert (RA: s' V_MEM64 Ⓠ[BASE (s0 R_RSP) ⊖ 8] = 0x1247ac).
    { rewrite <- S3R. rewrite (stack_frame_get8 _ _ _ 8 _ SFm) by (try lia; rewrite S3R; clear - RB; unfold BASE; mlia).
      rewrite S3M, S3R, getmem_setmem by lia. reflexivity. }
    destruct CS' as (D0 & D1 & D2 & D3 & D4 & D5).
    unfold s3 in D0, D1, D2, D3, D4, D5. rewrite !update_frame in D0, D1, D2, D3, D4, D5 by discriminate.
    rewrite RBX in D0; rewrite RBP in D1; rewrite R12 in D2; rewrite R13 in D3; rewrite R14 in D4; rewrite R15 in D5.
    assert (ZEND: (zo + (Ln .| 63) <= Lh /\ s' R_RAX = 0) \/ (Lh < zo + (Ln .| 63) /\ s' R_RAX = h ⊕ Lh))
      by exact (memchr_end m (s3 V_MEM64) h zo (Ln .| 63) Lh (s' R_RAX) NH ZH ZL YM RES).
    clear RES SFm YM MDL3 S3M BL3 BL4 F3.
    assert (QG4: s' V_MEM64 Ⓠ[8 + BASE (s0 R_RSP)] = Ln .| 63).
    { rewrite <- (getmem_mod_l _ _ _ _ (8 + BASE (s0 R_RSP))).
      replace ((8 + BASE (s0 R_RSP)) mod 2^64) with (BASE (s0 R_RSP) ⊕ 8) by (f_equal; lia).
      rewrite (below16_local s0 (s2 V_MEM64) (s' V_MEM64) 8 RB BL) by lia. exact QG. }
    assert (SL4: slots s0 (s' V_MEM64)) by exact (below16_slots s0 _ _ RB SL BL).
    assert (F4: stack_frame m (s' V_MEM64) (s0 R_RSP) FR) by exact (below16_frame s0 m _ _ RB SF BL).
    (* what happens after memchr returns, for any state with these facts *)
    assert (AFTER: forall (s'':store) tr, s'' V_MEM64 = s' V_MEM64 -> s'' R_RSP = BASE (s0 R_RSP) ->
              s'' R_RAX = s' R_RAX -> s'' R_R12 = h ⊕ zo -> s'' R_R13 = mem -> s'' R_R14 = h ⊕ a -> s'' R_R15 = Ln ->
              s'' R_RBX = n -> s'' R_RBP = i ->
              nextinv twoway_code (tw_invs s0 m h n Lh Ln) tw_exit true ((Addr 0x1247ac, s'') :: tr)).
    { intros s'' tr E1 E2 E3 E4 E5 E6 E7 E8 E9.
      assert (QG5: s'' V_MEM64 Ⓠ[8 + BASE (s0 R_RSP)] = Ln .| 63) by (rewrite E1; exact QG4).
      assert (SL5: slots s0 (s'' V_MEM64)) by (rewrite E1; exact SL4).
      assert (F5: stack_frame m (s'' V_MEM64) (s0 R_RSP) FR) by (rewrite E1; exact F4).
      assert (BL5: below16 (s0 R_RSP) (s2 V_MEM64) (s'' V_MEM64)) by (rewrite E1; exact BL).
      clear MDL1 MDL4.
      repeat x64_step.
      all: rewrite ?QG5, ?QG4.
      - (* nothing found: z += l|63 *)
        apply N.eqb_eq in BC.
        assert (ZG: zo + (Ln .| 63) <= Lh) by (destruct ZEND as [[Z _]|[_ Z]]; [exact Z | exfalso; apply HZ; rewrite <- Z; exact BC]).
        exists i, p, mem0, a, (zo + (Ln .| 63)), mem. split.
        + apply (srch_upd16 s0 m h n Lh Ln i p mem0 a zo mem s2 a (zo + (Ln .| 63)) mem _ RB SR).
          * cb_reg. first [exact BL | exact BL5].
          * clear - AZ. lia.
          * exact ZG.
          * exact NO.
          * exact MO.
          * cb_reg. first [reflexivity | exact E2].
          * cb_reg. rewrite ?E4. clear - LB. mlia.
          * cb_reg. first [reflexivity | exact E6].
          * cb_reg. first [reflexivity | exact E5].
          * cb_reg. first [reflexivity | exact E8].
          * cb_reg. first [reflexivity | exact E9].
          * cb_reg. first [reflexivity | exact E7].
        + clear - AZ GL. lia.
      - (* found the NUL less than l bytes after the window: no occurrence *)
        apply N.eqb_neq in BC. apply N.ltb_lt in BC0.
        assert (ZG: Lh < zo + (Ln .| 63) /\ s' R_RAX = h ⊕ Lh) by (destruct ZEND as [[_ Z]|Z]; [contradiction | exact Z]).
        destruct ZG as [ZG ZR]. rewrite ZR in BC0.
        assert (LA: Lh - a < Ln) by (clear - BC0 AZ ZL LB; mlia).
        split. right. split. reflexivity. intros a2 A2. destruct (N.lt_ge_cases a2 a) as [H'|H']. apply NO, H'. clear - A2 H' LA. lia.
        split. first [exact F4 | exact F5]. split. apply epi_rsp, RB. first [epi_cs RB SL4 | epi_cs RB SL5].
      - (* found the NUL at least l bytes after the window: z = h + Lh *)
        apply N.eqb_neq in BC. apply N.ltb_ge in BC0.
        assert (ZG: Lh < zo + (Ln .| 63) /\ s' R_RAX = h ⊕ Lh) by (destruct ZEND as [[_ Z]|Z]; [contradiction | exact Z]).
        destruct ZG as [ZG ZR]. rewrite ZR in BC0.
        assert (LA: a + Ln <= Lh) by (clear - BC0 AZ ZL LB; mlia).
        exists i, p, mem0, a, Lh, mem. split.
        + apply (srch_upd16 s0 m h n Lh Ln i p mem0 a zo mem s2 a Lh mem _ RB SR).
          * cb_reg. first [exact BL | exact BL5].
          * clear - LA. lia.
          * apply N.le_refl.
          * exact NO.
          * exact MO.
          * cb_reg. first [reflexivity | exact E2].
          * cb_reg. first [exact ZR | rewrite E3; exact ZR].
          * cb_reg. first [reflexivity | exact E6].
          * cb_reg. first [reflexivity | exact E5].
          * cb_reg. first [reflexivity | exact E8].
          * cb_reg. first [reflexivity | exact E9].
          * cb_reg. first [reflexivity | exact E7].
        + exact LA. }
    unfold memchr_exit in EX. addr_cases EX.
    all: x64_step; rewrite ?RA; apply AFTER; cb_reg; first [reflexivity | exact RSP2 | exact D2 | exact D3 | exact D4 | exact D5 | exact D0 | exact D1
                                                      | (rewrite ?RSP2; clear - RB; unfold BASE; mlia)].
Qed.
