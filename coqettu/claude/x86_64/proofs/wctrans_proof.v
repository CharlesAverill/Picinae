(* wctrans, wctrans_l -- wide character mapping descriptors (musl x86_64, C),
   composed with strcmp

   SEMANTICS
   ---------
   musl src/ctype/wctrans.c:

       wctrans_t wctrans(const char *class)
       {
           if (!strcmp(class, "toupper")) return (wctrans_t)1;
           if (!strcmp(class, "tolower")) return (wctrans_t)2;
           return 0;
       }
       wctrans_t __wctrans_l(const char *s, locale_t l) { return wctrans(s); }

   The literals are at 0x1a21ec and 0x1a21f4.  strcmp's contract
   (strcmp_proof.v) is used through call_leaf_ni; wctrans_l is a JMP to
   wctrans (tail_leaf_ni).

   SPECIFICATION (man 3 wctrans, Linux man-pages 6.9.1)
   ---------------------------------------------------
     The wctrans_t type represents a mapping [...]. The wctrans() function
     returns a mapping, given by its name.  The set of valid names depends on
     the LC_CTYPE category of the current locale, but the following names are
     valid in all locales: "tolower", "toupper".
     RETURN VALUE: The wctrans() function returns a mapping descriptor if the
     name is valid.  Otherwise, it returns (wctrans_t) 0.

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            wctrans at 0x41ab0, wctrans_l at 0x41b00, strcmp at 0x34880 (Ghidra
            image base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq (tools/ghidra-lifter) with
            --globalAddressing; see programs/wctrans_amd64.v etc.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = p (class); RSP = rsp; m = memory.  Precondition (wctrans_ok):
            p is a string lying, through its terminator, outside the 16 bytes
            below rsp; "toupper" and "tolower" (with terminators) are in m at
            0x1a21ec and 0x1a21f4, outside the 16 bytes below rsp.
   Output:  At the RET (0x141aca): RAX = 1 if the string at p is "toupper", 2
            if it is "tolower", 0 otherwise; nothing outside the 16 bytes
            below rsp changes; RSP = rsp; RBX, RBP, R12-R15 unchanged.
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.wctrans_amd64 CoqEtTu.programs.wctrans_l_amd64 CoqEtTu.programs.strcmp_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_compose CoqEtTu.lib.x64_tail CoqEtTu.lib.x64_strlit.
Require Import CoqEtTu.proofs.strlen_proof CoqEtTu.proofs.strcmp_proof.
Open Scope N.

Definition TOUPPER := [116; 111; 117; 112; 112; 101; 114].
Definition TOLOWER := [116; 111; 108; 111; 119; 101; 114].
Notation PU := 0x1a21ec.
Notation PL := 0x1a21f4.

Definition wctrans_program : program := updateall2 wctrans_amd64 strcmp_amd64.

Lemma wctrans_program_welltyped: welltyped_prog x64typctx wctrans_program.
Proof.
  intros s a. unfold wctrans_program, updateall2, updateall.
  destruct (strcmp_amd64 s a) as [[sz q]|] eqn:SC.
    pose proof (strcmp_welltyped s a) as WT. rewrite SC in WT. exact WT.
    apply wctrans_amd64.welltyped.
Qed.

Definition wctrans_ok (m p rsp:N) :=
  (exists L, nilfree m p L /\ m Ⓑ[p ⊕ L] = 0 /\ ~ overlap 64 p (L + 1) (rsp ⊖ 16) 16) /\
  isstr m PU TOUPPER /\ ~ overlap 64 PU 8 (rsp ⊖ 16) 16 /\
  isstr m PL TOLOWER /\ ~ overlap 64 PL 8 (rsp ⊖ 16) 16.

Definition wctrans_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x141aca => true
  | _ => false end | _ => false end.

Definition wctrans_post (s0:store) (m p:N) (st:store) :=
  ((isstr m p TOUPPER /\ st R_RAX = 1) \/
   (~ isstr m p TOUPPER /\ isstr m p TOLOWER /\ st R_RAX = 2) \/
   (~ isstr m p TOUPPER /\ ~ isstr m p TOLOWER /\ st R_RAX = 0)) /\
  stack_frame m (st V_MEM64) (s0 R_RSP) 16 /\ st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st.

Definition cs5 (s0 s:store) :=
  s R_RBP = s0 R_RBP /\ s R_R12 = s0 R_R12 /\ s R_R13 = s0 R_R13 /\ s R_R14 = s0 R_R14 /\ s R_R15 = s0 R_R15.

Definition wctrans_invs (s0:store) (m p:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0x141ab0 => Some (st V_MEM64 = m /\ st R_RDI = p /\ st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st)
  | 0x141abb => Some (stack_frame m (st V_MEM64) (s0 R_RSP) 16 /\ st V_MEM64 Ⓠ[s0 R_RSP ⊖ 8] = s0 R_RBX /\
                      st R_RDI = p /\ st R_RSI = PU /\ st R_RBX = p /\ st R_RSP = s0 R_RSP ⊖ 8 /\ cs5 s0 st)
  | 0x141ad5 => Some (~ isstr m p TOUPPER /\ stack_frame m (st V_MEM64) (s0 R_RSP) 16 /\
                      st V_MEM64 Ⓠ[s0 R_RSP ⊖ 8] = s0 R_RBX /\
                      st R_RDI = p /\ st R_RSI = PL /\ st R_RBX = p /\ st R_RSP = s0 R_RSP ⊖ 8 /\ cs5 s0 st)
  | 0x141aca => Some (wctrans_post s0 m p st)
  | _ => None
  end | _ => None end.

Lemma fr16_byte: forall (m M:memory) rsp x n i, stack_frame m M rsp 16 -> ~ overlap 64 x n (rsp ⊖ 16) 16 -> i < n ->
  M Ⓑ[x ⊕ i] = m Ⓑ[x ⊕ i].
Proof.
  intros m M rsp x n i F NOV I. apply F.
  destruct (N.le_gt_cases 16 (msub 64 (x ⊕ i) (rsp ⊖ 16))) as [H|H]. exact H. exfalso.
  apply NOV. exists i, (msub 64 (x ⊕ i) (rsp ⊖ 16)). split. exact I. split. exact H.
  clear. unfold msub. change (2^64) with 18446744073709551616. lia.
Qed.

Ltac reg := repeat first [rewrite update_updated | rewrite update_frame by discriminate].
Ltac sexact := match goal with H: ?T |- ?G => constr_eq T G; exact H end.

Theorem wctrans_correct:
  forall prog s0 t st' x' m p
         (WCTRANS: prog_subset wctrans_amd64 prog) (STRCMP: prog_subset strcmp_amd64 prog)
         (ENTRY: startof t (x',st') = (Addr 0x141ab0, s0))
         (MDL: models x64typctx s0)
         (MEM: s0 V_MEM64 = m) (P: s0 R_RDI = p) (OK: wctrans_ok m p (s0 R_RSP)),
  satisfies_all prog (wctrans_invs s0 m p) wctrans_exit ((x',st')::t).
Proof.
  intros prog s0 t st' x' m p WCTRANS STRCMP ENTRY MDL MEM P OK.
  assert (RB: s0 R_RSP < 2^64) by (apply (MDL R_RSP 64); reflexivity).
  assert (RBXB: s0 R_RBX < 2^64) by (apply (MDL R_RBX 64); reflexivity).
  eapply satisfies_all_pmono with (p1:=wctrans_program).
    unfold wctrans_program. apply updateall2_lub; assumption.
    intros a s1 t1 EXIT NOCODE. unfold wctrans_invs.
    unfold wctrans_program, updateall2, updateall in NOCODE.
    repeat first
    [ reflexivity | discriminate EXIT | discriminate NOCODE
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  intros [x1 s1] t1 START. rewrite ENTRY in START.
  clear - s0 m p MDL MEM P OK RB RBXB START.
  rename t1 into t. rename s1 into st'. rename x1 into x'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. x64_step. conj_tac. apply callee_saved_eq_refl.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply wctrans_program_welltyped. intro MDL1.
  clear - PRE MDL1 OK RB RBXB. rename t1 into t.
  destruct OK as ((L & NP & ZP & OVP) & IU & OVU & IL & OVL).
  destruct_inv 64 PRE.
  - destruct PRE as (MEM & RDI & RSP & CS).
    pose proof CS as (B0 & B1 & B2 & B3 & B4 & B5).
    repeat x64_step.
    split. apply stack_frame_store. lia. reflexivity. apply stack_frame_refl.
    split. rewrite ?getmem_setmem by discriminate. apply N.mod_small, RBXB.
    unfold cs5. reg. repeat split; first [reflexivity | sexact].
  - (* strcmp(p, "toupper") *)
    destruct PRE as (FR & Q8 & RDI & RSI & RBX & RSP & CS).
    x64_step.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s2 := S) end.
    apply (models_after_steps wctrans_program _ _ _ _ s2 nil _ s1 t MDL1 wctrans_program_welltyped).
    intro MDL2.
    assert (S2M: s2 V_MEM64 = s1 V_MEM64 [Ⓠs0 R_RSP ⊖ 16 := 0x141ac0]) by (unfold s2; reg; sreflexivity).
    assert (S2R: s2 R_RSP = s0 R_RSP ⊖ 16) by (unfold s2; reg; reflexivity).
    assert (F2: stack_frame m (s2 V_MEM64) (s0 R_RSP) 16) by (rewrite S2M; apply stack_frame_store; [lia | reflexivity | exact FR]).
    assert (AP: forall i, i <= L -> s2 V_MEM64 Ⓑ[p ⊕ i] = m Ⓑ[p ⊕ i]) by (intros i I; apply (fr16_byte _ _ _ _ (L + 1) _ F2 OVP); lia).
    assert (AU: forall i, i <= N.of_nat (length TOUPPER) -> s2 V_MEM64 Ⓑ[PU ⊕ i] = m Ⓑ[PU ⊕ i])
      by (intros i I; apply (fr16_byte _ _ _ _ 8 _ F2 OVU); cbn in I; lia).
    eapply (call_leaf_ni wctrans_program strcmp_amd64 _ _ (strcmp_invs s2 (s2 V_MEM64) p PU) strcmp_exit).
    + apply prog_subset_updateall2.
    + intros a st t' EXIT NOCODE. unfold strcmp_invs.
      repeat first
      [ reflexivity | discriminate EXIT | discriminate NOCODE
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    + intros t' [x' s''] START.
      apply strcmp_correct; [apply prog_subset_refl | exact START | exact MDL2 | reflexivity
                            | unfold s2; reg; exact RDI | unfold s2; reg; exact RSI].
    + intros a st t' NCD. unfold wctrans_invs, wctrans_exit.
      repeat first
      [ split | reflexivity | (exfalso; apply NCD; reflexivity)
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    + intros [[a|i] st] t'; reflexivity.
    + intros [[a|i] st] t'; reflexivity.
    + intros a st t' X. unfold strcmp_exit in X. addr_cases X; discriminate.
    + split; reflexivity.
    + intros. split; reflexivity.
    + intros a' s' t2 ENTRY' UT PRE.
      unfold get_postcondition in PRE.
      destruct (strcmp_exit _) eqn:EX; [|destruct PRE].
      unfold strcmp_exit in EX. addr_cases EX.
      simpl in PRE.
      apply (models_after_steps _ _ _ _ _ s' t2 _ s1 t MDL1 wctrans_program_welltyped).
      intro MDL3.
      destruct PRE as [[K [ST RAX]] [MEM' [RSP' CS']]].
      pose proof (stop_lit (s2 V_MEM64) m p PU TOUPPER L (nonul_check TOUPPER eq_refl) IU AP ZP AU K ST) as SL.
      assert (RZ: msub 32 (s2 V_MEM64 Ⓑ[p ⊕ K]) (s2 V_MEM64 Ⓑ[PU ⊕ K]) = 0 <-> isstr m p TOUPPER)
        by (rewrite msub32_byte by apply (getmem_bound 64 LittleE 1); exact SL).
      assert (RAXB: s' R_RAX < 2^32) by (rewrite RAX; apply msub_lt).
      rewrite <- RAX in RZ. clear SL RAX.
      assert (RA: s2 V_MEM64 Ⓠ[s0 R_RSP ⊖ 16] = 0x141ac0) by (rewrite S2M, getmem_setmem by discriminate; reflexivity).
      assert (Q8': s2 V_MEM64 Ⓠ[s0 R_RSP ⊖ 8] = s0 R_RBX)
        by (rewrite S2M, getmem_noverlap; [exact Q8 | intros [i [j [I [J E]]]]; clear - I J E RB; unfold msub in *; change (2^64) with 18446744073709551616 in *; lia]).
      destruct CS' as (D0 & D1 & D2 & D3 & D4 & D5).
      unfold s2 in D0, D1, D2, D3, D4, D5.
      rewrite !update_frame in D0, D1, D2, D3, D4, D5 by discriminate.
      destruct CS as (B1 & B2 & B3 & B4 & B5).
      x64_step; rewrite S2R, RA; repeat x64_step.
      all: rewrite ?N.mod_small in BC by exact RAXB; first [apply N.eqb_eq in BC | apply N.eqb_neq in BC].
      * split. left. split. apply RZ, BC. reflexivity.
        split. exact F2. split. apply N.mod_small, RB.
        unfold callee_saved_eq. reg. rewrite Q8', D1, D2, D3, D4, D5. repeat split; sexact.
      * split. intro IS. apply BC, RZ, IS.
        split. exact F2. split. exact Q8'. split. exact RBX. split. reflexivity. split. exact RBX. split. reflexivity.
        unfold cs5. reg. rewrite D1, D2, D3, D4, D5. repeat split; sexact.
  - (* strcmp(p, "tolower") *)
    destruct PRE as (NU & FR & Q8 & RDI & RSI & RBX & RSP & CS).
    x64_step.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s2 := S) end.
    apply (models_after_steps wctrans_program _ _ _ _ s2 nil _ s1 t MDL1 wctrans_program_welltyped).
    intro MDL2.
    assert (S2M: s2 V_MEM64 = s1 V_MEM64 [Ⓠs0 R_RSP ⊖ 16 := 0x141ada]) by (unfold s2; reg; sreflexivity).
    assert (S2R: s2 R_RSP = s0 R_RSP ⊖ 16) by (unfold s2; reg; reflexivity).
    assert (F2: stack_frame m (s2 V_MEM64) (s0 R_RSP) 16) by (rewrite S2M; apply stack_frame_store; [lia | reflexivity | exact FR]).
    assert (AP: forall i, i <= L -> s2 V_MEM64 Ⓑ[p ⊕ i] = m Ⓑ[p ⊕ i]) by (intros i I; apply (fr16_byte _ _ _ _ (L + 1) _ F2 OVP); lia).
    assert (AU: forall i, i <= N.of_nat (length TOLOWER) -> s2 V_MEM64 Ⓑ[PL ⊕ i] = m Ⓑ[PL ⊕ i])
      by (intros i I; apply (fr16_byte _ _ _ _ 8 _ F2 OVL); cbn in I; lia).
    eapply (call_leaf_ni wctrans_program strcmp_amd64 _ _ (strcmp_invs s2 (s2 V_MEM64) p PL) strcmp_exit).
    + apply prog_subset_updateall2.
    + intros a st t' EXIT NOCODE. unfold strcmp_invs.
      repeat first
      [ reflexivity | discriminate EXIT | discriminate NOCODE
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    + intros t' [x' s''] START.
      apply strcmp_correct; [apply prog_subset_refl | exact START | exact MDL2 | reflexivity
                            | unfold s2; reg; exact RDI | unfold s2; reg; exact RSI].
    + intros a st t' NCD. unfold wctrans_invs, wctrans_exit.
      repeat first
      [ split | reflexivity | (exfalso; apply NCD; reflexivity)
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    + intros [[a|i] st] t'; reflexivity.
    + intros [[a|i] st] t'; reflexivity.
    + intros a st t' X. unfold strcmp_exit in X. addr_cases X; discriminate.
    + split; reflexivity.
    + intros. split; reflexivity.
    + intros a' s' t2 ENTRY' UT PRE.
      unfold get_postcondition in PRE.
      destruct (strcmp_exit _) eqn:EX; [|destruct PRE].
      unfold strcmp_exit in EX. addr_cases EX.
      simpl in PRE.
      apply (models_after_steps _ _ _ _ _ s' t2 _ s1 t MDL1 wctrans_program_welltyped).
      intro MDL3.
      destruct PRE as [[K [ST RAX]] [MEM' [RSP' CS']]].
      pose proof (stop_lit (s2 V_MEM64) m p PL TOLOWER L (nonul_check TOLOWER eq_refl) IL AP ZP AU K ST) as SL.
      assert (RZ: msub 32 (s2 V_MEM64 Ⓑ[p ⊕ K]) (s2 V_MEM64 Ⓑ[PL ⊕ K]) = 0 <-> isstr m p TOLOWER)
        by (rewrite msub32_byte by apply (getmem_bound 64 LittleE 1); exact SL).
      assert (RAXB: s' R_RAX < 2^32) by (rewrite RAX; apply msub_lt).
      rewrite <- RAX in RZ. clear SL RAX.
      assert (RA: s2 V_MEM64 Ⓠ[s0 R_RSP ⊖ 16] = 0x141ada) by (rewrite S2M, getmem_setmem by discriminate; reflexivity).
      assert (Q8': s2 V_MEM64 Ⓠ[s0 R_RSP ⊖ 8] = s0 R_RBX)
        by (rewrite S2M, getmem_noverlap; [exact Q8 | intros [i [j [I [J E]]]]; clear - I J E RB; unfold msub in *; change (2^64) with 18446744073709551616 in *; lia]).
      destruct CS' as (D0 & D1 & D2 & D3 & D4 & D5).
      unfold s2 in D0, D1, D2, D3, D4, D5.
      rewrite !update_frame in D0, D1, D2, D3, D4, D5 by discriminate.
      destruct CS as (B1 & B2 & B3 & B4 & B5).
      x64_step; rewrite S2R, RA; repeat x64_step.
      rewrite ?(N.mod_small (s' R_RAX)) by exact RAXB.
      split.
      { destruct (N.eqb_spec (s' R_RAX) 0) as [Z|NZ].
        - right. left. split. exact NU. split. apply RZ, Z. reflexivity.
        - right. right. split. exact NU. split. intro IS. apply NZ, RZ, IS. reflexivity. }
      split. exact F2. split. apply N.mod_small, RB.
      unfold callee_saved_eq. reg. rewrite Q8', D1, D2, D3, D4, D5. repeat split; sexact.
Qed.

(* ---- wctrans_l ---- *)

Definition wctrans_l_program : program := updateall2 wctrans_l_amd64 wctrans_program.

Lemma wctrans_l_program_welltyped: welltyped_prog x64typctx wctrans_l_program.
Proof.
  intros s a. unfold wctrans_l_program, updateall2 at 1, updateall.
  destruct (wctrans_program s a) as [[sz q]|] eqn:SL.
    pose proof (wctrans_program_welltyped s a) as WT. rewrite SL in WT. exact WT.
    apply wctrans_l_amd64.welltyped.
Qed.

Lemma wctrans_in: prog_subset wctrans_amd64 wctrans_program.
Proof.
  intros s a insn SC. unfold wctrans_program, updateall2, updateall.
  destruct (strcmp_amd64 s a) eqn:T; [|exact SC].
  exfalso. revert SC T. unfold wctrans_amd64, strcmp_amd64.
  repeat first
  [ discriminate
  | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
Qed.

Definition wctrans_l_invs (s0:store) (m p:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0x141b00 => Some (st V_MEM64 = m /\ st R_RDI = p /\ st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st)
  | 0x141aca => Some (wctrans_post s0 m p st)
  | _ => None
  end | _ => None end.

Theorem wctrans_l_correct:
  forall prog s0 t st' x' m p
         (WCTRANS_L: prog_subset wctrans_l_amd64 prog)
         (WCTRANS: prog_subset wctrans_amd64 prog) (STRCMP: prog_subset strcmp_amd64 prog)
         (ENTRY: startof t (x',st') = (Addr 0x141b00, s0))
         (MDL: models x64typctx s0)
         (MEM: s0 V_MEM64 = m) (P: s0 R_RDI = p) (OK: wctrans_ok m p (s0 R_RSP)),
  satisfies_all prog (wctrans_l_invs s0 m p) wctrans_exit ((x',st')::t).
Proof.
  intros prog s0 t st' x' m p WCTRANS_L WCTRANS STRCMP ENTRY MDL MEM P OK.
  eapply satisfies_all_pmono with (p1:=wctrans_l_program).
    unfold wctrans_l_program, wctrans_program. repeat apply updateall2_lub; assumption.
    intros a s1 t1 EXIT NOCODE. unfold wctrans_l_invs.
    unfold wctrans_l_program, wctrans_program, updateall2, updateall in NOCODE.
    repeat first
    [ reflexivity | discriminate EXIT | discriminate NOCODE
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  intros [x1 s1] t1 START. rewrite ENTRY in START.
  clear - s0 m p MDL MEM P OK START.
  rename t1 into t. rename s1 into st'. rename x1 into x'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. x64_step. conj_tac. apply callee_saved_eq_refl.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply wctrans_l_program_welltyped. intro MDL1.
  clear - PRE MDL1 OK. rename t1 into t.
  destruct_inv 64 PRE.
  destruct PRE as (MEM & RDI & RSP & CS).
  x64_step.
  match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s2 := S) end.
  apply (models_after_steps wctrans_l_program _ _ _ _ s2 nil _ s1 t MDL1 wctrans_l_program_welltyped).
  intro MDL2.
  eapply (tail_leaf_ni wctrans_l_program wctrans_program _ _ (wctrans_invs s2 (s2 V_MEM64) p) wctrans_exit).
  - apply prog_subset_updateall2.
  - intros a s t' EXIT NOCODE. unfold wctrans_invs.
    unfold wctrans_program, updateall2, updateall in NOCODE.
    repeat first
    [ reflexivity | discriminate EXIT | discriminate NOCODE
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  - intros t' [x' s'] START. apply wctrans_correct; first
      [ apply wctrans_in | (unfold wctrans_program; apply prog_subset_updateall2) | assumption | reflexivity
      | (unfold s2; reg; assumption) | idtac ].
    unfold s2. reg. rewrite ?RSP, ?MEM. exact OK.
  - intros a s t' NC X2. unfold wctrans_l_invs, wctrans_exit. unfold wctrans_exit in X2.
    unfold wctrans_program, updateall2, updateall in NC.
    repeat first
    [ split | reflexivity | (exfalso; apply NC; reflexivity) | discriminate X2
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  - intros a s t' X2. unfold wctrans_exit, wctrans_l_invs, wctrans_invs. unfold wctrans_exit in X2.
    repeat first
    [ discriminate X2
    | (split; [reflexivity|]; unfold post_or_true, true_inv; intro POST)
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    all: destruct CS as (B0 & B1 & B2 & B3 & B4 & B5).
    all: unfold wctrans_post, callee_saved_eq in POST |- *; unfold s2 in POST.
    all: rewrite ?update_frame in POST by discriminate.
    all: rewrite MEM, RSP, B0, B1, B2, B3, B4, B5 in POST.
    all: exact POST.
  - intros [[a|i] s] t'; reflexivity.
  - intros [[a|i] s] t'; reflexivity.
  - intros a s t' X. unfold wctrans_exit in X. addr_cases X; discriminate.
  - split; reflexivity.
  - intros. split; reflexivity.
Qed.
