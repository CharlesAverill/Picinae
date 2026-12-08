(* wctype, wctype_l -- wide character class descriptors (musl
   x86_64, C), composed with strcmp

   SEMANTICS
   ---------
   musl src/ctype/iswctype.c:

       wctype_t wctype(const char *s)
       {
           int i;
           const char *p;
           /* order must match! */
           static const char names[] =
               "alnum\0" "alpha\0" "blank\0" "cntrl\0" "digit\0" "graph\0"
               "lower\0" "print\0" "punct\0" "space\0" "upper\0" "xdigit";
           for (i=1, p=names; *p; i++, p+=6)
               if ( *s == *p && !strcmp(s, p))
                   return i;
           return 0;
       }
       wctype_t __wctype_l(const char *s, locale_t l) { return wctype(s); }

   The table is at 0x172360 (the 13th step finds xdigit's terminator).
   strcmp's contract (strcmp_proof.v) is used through call_leaf_ni; wctype_l
   is a JMP to wctype (tail_leaf_ni).

   SPECIFICATION (man 3 wctype, Linux man-pages 6.9.1)
   --------------------------------------------------
     The wctype() function returns a property [class descriptor] given by its
     name.  The set of valid names depends on the LC_CTYPE category of the
     current locale, but the following names are valid in all locales:
     "alnum", "alpha", "blank", "cntrl", "digit", "graph", "lower", "print",
     "punct", "space", "upper", "xdigit".
     RETURN VALUE: The wctype() function returns a property descriptor if the
     name is valid.  Otherwise, it returns (wctype_t) 0.

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            wctype at 0x28140, wctype_l at 0x417a0, strcmp at 0x34880 (Ghidra
            image base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq (tools/ghidra-lifter) with
            --globalAddressing; see programs/wctype_amd64.v etc.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = p (s); RSP = rsp; m = memory.  Precondition (wctype_ok): p is
            a string lying, through its terminator, outside the 32 bytes below
            rsp; the 12 names (with terminators) are in m at 0x172360 + 6*i,
            and the 73-byte table lies outside the 32 bytes below rsp.
   Output:  At the RET (0x12818e): RAX = i + 1 if the string at p is the i-th
            name (i < 12), and 0 if it is none of them; nothing outside the 32
            bytes below rsp changes; RSP = rsp; RBX, RBP, R12-R15 unchanged.
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.wctype_amd64 CoqEtTu.programs.wctype_l_amd64 CoqEtTu.programs.strcmp_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_compose CoqEtTu.lib.x64_tail CoqEtTu.lib.x64_strlit.
Require Import CoqEtTu.proofs.strlen_proof CoqEtTu.proofs.strcmp_proof.
Open Scope N.

Definition NAMES : list (list N) :=
  [[97; 108; 110; 117; 109];
   [97; 108; 112; 104; 97];
   [98; 108; 97; 110; 107];
   [99; 110; 116; 114; 108];
   [100; 105; 103; 105; 116];
   [103; 114; 97; 112; 104];
   [108; 111; 119; 101; 114];
   [112; 114; 105; 110; 116];
   [112; 117; 110; 99; 116];
   [115; 112; 97; 99; 101];
   [117; 112; 112; 101; 114];
   [120; 100; 105; 103; 105; 116]].
Definition name (i:N) : list N := nth (N.to_nat i) NAMES [].
Notation T := 0x172360.

Definition wctype_program : program := updateall2 wctype_amd64 strcmp_amd64.

Lemma wctype_program_welltyped: welltyped_prog x64typctx wctype_program.
Proof.
  intros s a. unfold wctype_program, updateall2, updateall.
  destruct (strcmp_amd64 s a) as [[sz q]|] eqn:SC.
    pose proof (strcmp_welltyped s a) as WT. rewrite SC in WT. exact WT.
    apply wctype_amd64.welltyped.
Qed.

Definition wctype_ok (m p rsp:N) :=
  (exists L, nilfree m p L /\ m Ⓑ[p ⊕ L] = 0 /\ ~ overlap 64 p (L + 1) (rsp ⊖ 32) 32) /\
  (forall i, i < 12 -> isstr m (T + 6 * i) (name i)) /\ ~ overlap 64 T 73 (rsp ⊖ 32) 32.

Definition wctype_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x12818e => true
  | _ => false end | _ => false end.

Definition wctype_post (s0:store) (m p:N) (st:store) :=
  ((exists i, i < 12 /\ isstr m p (name i) /\ st R_RAX = i + 1) \/
   ((forall i, i < 12 -> ~ isstr m p (name i)) /\ st R_RAX = 0)) /\
  stack_frame m (st V_MEM64) (s0 R_RSP) 32 /\ st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st.

(* the state inside the loop, before entry i *)
Definition lst (s0:store) (m p i:N) (st:store) :=
  (forall j, j < i -> ~ isstr m p (name j)) /\ stack_frame m (st V_MEM64) (s0 R_RSP) 32 /\
  st V_MEM64 Ⓠ[s0 R_RSP ⊖ 8] = s0 R_R12 /\ st V_MEM64 Ⓠ[s0 R_RSP ⊖ 16] = s0 R_RBP /\
  st V_MEM64 Ⓠ[s0 R_RSP ⊖ 24] = s0 R_RBX /\
  st R_RBX = T + 6 * i /\ st R_RBP = i + 1 /\ st R_R12 = p /\ st R_RSP = s0 R_RSP ⊖ 24 /\
  st R_R13 = s0 R_R13 /\ st R_R14 = s0 R_R14 /\ st R_R15 = s0 R_R15.

Definition wctype_invs (s0:store) (m p:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0x128140 => Some (st V_MEM64 = m /\ st R_RDI = p /\ st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st)
  | 0x128167 => Some (exists i, i <= 12 /\ lst s0 m p i st)
  | 0x12817a => Some (exists i, i < 12 /\ lst s0 m p i st /\ st R_RDI = p /\ st R_RSI = T + 6 * i)
  | 0x12818e => Some (wctype_post s0 m p st)
  | _ => None
  end | _ => None end.

(* ---- facts about the 12 names ---- *)
Lemma idx_check: forall f : N -> bool, forallb f (map N.of_nat (seq 0 12)) = true -> forall i, i < 12 -> f i = true.
Proof.
  intros f H i I. rewrite forallb_forall in H. apply H. apply in_map_iff.
  exists (N.to_nat i). split. apply N2Nat.id. apply in_seq. lia.
Qed.

Lemma name_nonul: forall i, i < 12 -> nonul (name i).
Proof.
  intros i I. apply nonul_check.
  exact (idx_check (fun i => forallb (fun b => negb (b =? 0)) (name i)) ltac:(vm_compute; reflexivity) i I).
Qed.

Lemma name_len: forall i, i < 12 -> 1 <= N.of_nat (length (name i)) <= 6.
Proof.
  intros i I.
  pose proof (idx_check (fun i => (1 <=? N.of_nat (length (name i))) && (N.of_nat (length (name i)) <=? 6))%bool ltac:(vm_compute; reflexivity) i I) as H.
  apply andb_prop in H. destruct H as [H1 H2]. apply N.leb_le in H1, H2. split; assumption.
Qed.

(* the whole table as bytes outside the frame *)
Lemma fr32_byte: forall (m M:memory) rsp x n i, stack_frame m M rsp 32 -> ~ overlap 64 x n (rsp ⊖ 32) 32 -> i < n ->
  M Ⓑ[x ⊕ i] = m Ⓑ[x ⊕ i].
Proof.
  intros m M rsp x n i F NOV I. apply F.
  destruct (N.le_gt_cases 32 (msub 64 (x ⊕ i) (rsp ⊖ 32))) as [H|H]. exact H. exfalso.
  apply NOV. exists i, (msub 64 (x ⊕ i) (rsp ⊖ 32)). split. exact I. split. exact H.
  clear. unfold msub. change (2^64) with 18446744073709551616. lia.
Qed.

Lemma tab_byte: forall (m M:memory) rsp i j, stack_frame m M rsp 32 -> ~ overlap 64 T 73 (rsp ⊖ 32) 32 -> 6 * i + j < 73 ->
  M Ⓑ[(T + 6 * i) ⊕ j] = m Ⓑ[(T + 6 * i) ⊕ j].
Proof.
  intros m M rsp i j F NOV I. rewrite <- N.add_assoc. apply (fr32_byte _ _ _ _ 73 _ F NOV I).
Qed.

Ltac reg := repeat first [rewrite update_updated | rewrite update_frame by discriminate].
Ltac sexact := match goal with H: ?T |- ?G => constr_eq T G; exact H end.

(* a table byte, at an address that does not wrap *)
Lemma tab_small: forall (m:memory) i j, i <= 12 -> j <= 6 -> m Ⓑ[(T + 6 * i) ⊕ j] = m Ⓑ[T + 6 * i + j].
Proof. intros. apply getmem_mod_l. Qed.

Ltac rs := first [sreflexivity | sexact].
Ltac lst_tac := unfold lst; refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))));
  reg; try rs.

Theorem wctype_correct:
  forall prog s0 t st' x' m p
         (WCTYPE: prog_subset wctype_amd64 prog) (STRCMP: prog_subset strcmp_amd64 prog)
         (ENTRY: startof t (x',st') = (Addr 0x128140, s0))
         (MDL: models x64typctx s0)
         (MEM: s0 V_MEM64 = m) (P: s0 R_RDI = p) (OK: wctype_ok m p (s0 R_RSP)),
  satisfies_all prog (wctype_invs s0 m p) wctype_exit ((x',st')::t).
Proof.
  intros prog s0 t st' x' m p WCTYPE STRCMP ENTRY MDL MEM P OK.
  assert (RB: s0 R_RSP < 2^64) by (apply (MDL R_RSP 64); reflexivity).
  assert (RBXB: s0 R_RBX < 2^64) by (apply (MDL R_RBX 64); reflexivity).
  assert (RBPB: s0 R_RBP < 2^64) by (apply (MDL R_RBP 64); reflexivity).
  assert (R12B: s0 R_R12 < 2^64) by (apply (MDL R_R12 64); reflexivity).
  assert (PB: p < 2^64) by (rewrite <- P; apply (MDL R_RDI 64); reflexivity).
  eapply satisfies_all_pmono with (p1:=wctype_program).
    unfold wctype_program. apply updateall2_lub; assumption.
    intros a s1 t1 EXIT NOCODE. unfold wctype_invs.
    unfold wctype_program, updateall2, updateall in NOCODE.
    repeat first
    [ reflexivity | discriminate EXIT | discriminate NOCODE
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  intros [x1 s1] t1 START. rewrite ENTRY in START.
  clear - s0 m p MDL MEM P OK RB RBXB RBPB R12B PB START.
  rename t1 into t. rename s1 into st'. rename x1 into x'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. x64_step. conj_tac. apply callee_saved_eq_refl.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply wctype_program_welltyped. intro MDL1.
  clear - PRE MDL1 OK RB RBXB RBPB R12B PB. rename t1 into t.
  destruct OK as ((L & NP & ZP & OVP) & TAB & OVT).
  assert (SEP: forall i j, 8 <= i -> i < 64 -> 8 <= j -> j < 64 -> i <> j -> i mod 8 = 0 -> j mod 8 = 0 ->
                ~ overlap 64 (s0 R_RSP ⊖ i) 8 (s0 R_RSP ⊖ j) 8).
  { intros i j I1 I J1 J NE I8 J8 [x [y [X [Y E]]]]. clear - I1 I J1 J NE I8 J8 X Y E RB. unfold msub in *. change (2^64) with 18446744073709551616 in *. lia. }
  destruct_inv 64 PRE.
  - destruct PRE as (MEM & RDI & RSP & CS).
    pose proof CS as (B0 & B1 & B2 & B3 & B4 & B5).
    repeat x64_step.
    exists 0. split. apply N.le_0_l. lst_tac.
    + intros j J. exfalso. clear - J; lia.
    + repeat (apply stack_frame_store; [lia | reflexivity |]). apply stack_frame_refl.
    + rewrite !getmem_noverlap, ?getmem_setmem by (first [discriminate | apply SEP; first [reflexivity | discriminate]]).
      rewrite ?N.mod_small by assumption. reflexivity.
    + rewrite !getmem_noverlap, ?getmem_setmem by (first [discriminate | apply SEP; first [reflexivity | discriminate]]).
      rewrite ?N.mod_small by assumption. reflexivity.
    + rewrite ?getmem_setmem by discriminate. rewrite ?N.mod_small by assumption. reflexivity.
    + reflexivity.
    + reflexivity.
  - (* loop head *)
    destruct PRE as (i & I12 & (NO & FR & Q8 & Q16 & Q24 & RBX & RBP & R12 & RSP & C3 & C4 & C5)).
    assert (TB: s1 V_MEM64 Ⓑ[T + 6 * i] = m Ⓑ[T + 6 * i]).
    { rewrite <- (N.add_0_r (T + 6 * i)), <- !(getmem_mod_l 64 LittleE 1 _ (T + 6 * i + 0)).
      apply (tab_byte _ _ _ _ _ FR OVT). clear - I12; lia. }
    assert (PB0: s1 V_MEM64 Ⓑ[p] = m Ⓑ[p ⊕ 0]).
    { rewrite <- (fr32_byte _ _ _ p (L + 1) 0 FR OVP) by (clear; lia). rewrite N.add_0_r, N.mod_small by exact PB. reflexivity. }
    assert (Z12: m Ⓑ[T + 6 * 12] = 0)
      by (pose proof (TAB 11 eq_refl 6 ltac:(discriminate)) as Z; rewrite getmem_mod_l in Z; exact Z).
    assert (TN: i < 12 -> m Ⓑ[T + 6 * i] = lit (name i) 0).
    { intro H. rewrite <- (TAB i H 0 (N.le_0_l _)), N.add_0_r. symmetry. apply getmem_mod_l. }
    repeat x64_step.
    all: rewrite TB in BC.
    all: first [apply N.eqb_eq in BC | apply N.eqb_neq in BC].
    + (* end of the table *)
      assert (IE: i = 12).
      { destruct (N.lt_ge_cases i 12) as [H|H]; [|clear - H I12; lia]. exfalso.
        apply (name_nonul i H 0). pose proof (name_len i H). clear - H0; lia. rewrite <- (TN H). exact BC. }
      subst i. split. right. split. exact NO. reflexivity. split. exact FR. split. apply N.mod_small, RB.
      unfold callee_saved_eq. reg. rewrite Q8, Q16, Q24. repeat split; sexact.
    + assert (IL: i < 12).
      { destruct (N.eq_dec i 12) as [->|NE]; [|clear - NE I12; lia]. exfalso. apply BC. exact Z12. }
      exists i. split. exact IL. split. lst_tac. split; reflexivity.
    + assert (IL: i < 12).
      { destruct (N.eq_dec i 12) as [->|NE]; [|clear - NE I12; lia]. exfalso. apply BC. exact Z12. }
      rewrite TB, PB0, (TN IL) in BC0. apply N.eqb_neq in BC0.
      exists (i + 1). split. clear - IL; lia. lst_tac.
      * intros j J. destruct (N.eq_dec j i) as [->|NE]; [|apply NO; clear - J NE; lia].
        intro IS. apply BC0. apply (IS 0 (N.le_0_l _)).
      * rewrite N.mod_small by (clear - IL; change (2^64) with 18446744073709551616; lia). clear; lia.
      * rewrite N.mod_small by (clear - IL; change (2^32) with 4294967296; lia). clear; lia.
  - (* call strcmp *)
    destruct PRE as (i & I12 & (NO & FR & Q8 & Q16 & Q24 & RBX & RBP & R12 & RSP & C3 & C4 & C5) & RDI & RSI).
    pose proof (TAB i I12) as TABi.
    pose proof (name_len i I12) as NLEN.
    assert (TBY: forall (M:memory) j, stack_frame m M (s0 R_RSP) 32 -> j <= N.of_nat (length (name i)) ->
                   M Ⓑ[(T + 6 * i) ⊕ j] = m Ⓑ[(T + 6 * i) ⊕ j])
      by (intros M j F J; apply (tab_byte _ _ _ _ _ F OVT); clear - J NLEN I12; lia).
    remember (T + 6 * i) as u eqn:UE.
    x64_step.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s2 := S) end.
    apply (models_after_steps wctype_program _ _ _ _ s2 nil _ s1 t MDL1 wctype_program_welltyped).
    intro MDL2.
    assert (S2M: s2 V_MEM64 = s1 V_MEM64 [Ⓠs0 R_RSP ⊖ 32 := 0x12817f]) by (unfold s2; reg; sreflexivity).
    assert (S2R: s2 R_RSP = s0 R_RSP ⊖ 32) by (unfold s2; reg; reflexivity).
    assert (F2: stack_frame m (s2 V_MEM64) (s0 R_RSP) 32) by (rewrite S2M; apply stack_frame_store; [lia | reflexivity | exact FR]).
    assert (AP: forall j, j <= L -> s2 V_MEM64 Ⓑ[p ⊕ j] = m Ⓑ[p ⊕ j]) by (intros j J; apply (fr32_byte _ _ _ _ (L + 1) _ F2 OVP); lia).
    assert (AU: forall j, j <= N.of_nat (length (name i)) -> s2 V_MEM64 Ⓑ[u ⊕ j] = m Ⓑ[u ⊕ j])
      by (intros j J; exact (TBY _ j F2 J)).
    eapply (call_leaf_ni wctype_program strcmp_amd64 _ _ (strcmp_invs s2 (s2 V_MEM64) p u) strcmp_exit).
    + apply prog_subset_updateall2.
    + intros a st t' EXIT NOCODE. unfold strcmp_invs.
      repeat first
      [ reflexivity | discriminate EXIT | discriminate NOCODE
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    + intros t' [x' s''] START.
      apply strcmp_correct; [apply prog_subset_refl | exact START | exact MDL2 | reflexivity
                            | unfold s2; reg; exact RDI | unfold s2; reg; exact RSI].
    + intros a st t' NCD. unfold wctype_invs, wctype_exit.
      repeat first
      [ split | reflexivity | (exfalso; apply NCD; reflexivity)
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    + intros [[a|k] st] t'; reflexivity.
    + intros [[a|k] st] t'; reflexivity.
    + intros a st t' X. unfold strcmp_exit in X. addr_cases X; discriminate.
    + split; reflexivity.
    + intros. split; reflexivity.
    + intros a' s' t2 ENTRY' UT PRE.
      unfold get_postcondition in PRE.
      destruct (strcmp_exit _) eqn:EX; [|destruct PRE].
      unfold strcmp_exit in EX. addr_cases EX.
      simpl in PRE.
      apply (models_after_steps _ _ _ _ _ s' t2 _ s1 t MDL1 wctype_program_welltyped).
      intro MDL3.
      destruct PRE as [[K [ST RAX]] [MEM' [RSP' CS']]].
      pose proof (stop_lit (s2 V_MEM64) m p u (name i) L (name_nonul i I12) TABi AP ZP AU K ST) as SL.
      assert (RZ: msub 32 (s2 V_MEM64 Ⓑ[p ⊕ K]) (s2 V_MEM64 Ⓑ[u ⊕ K]) = 0 <-> isstr m p (name i))
        by (rewrite msub32_byte by apply (getmem_bound 64 LittleE 1); exact SL).
      assert (RAXB: s' R_RAX < 2^32) by (rewrite RAX; apply msub_lt).
      rewrite <- RAX in RZ. clear SL RAX.
      assert (RA: s2 V_MEM64 Ⓠ[s0 R_RSP ⊖ 32] = 0x12817f) by (rewrite S2M, getmem_setmem by discriminate; reflexivity).
      assert (Q8': s2 V_MEM64 Ⓠ[s0 R_RSP ⊖ 8] = s0 R_R12)
        by (rewrite S2M, getmem_noverlap by (apply SEP; first [reflexivity | discriminate]); exact Q8).
      assert (Q16': s2 V_MEM64 Ⓠ[s0 R_RSP ⊖ 16] = s0 R_RBP)
        by (rewrite S2M, getmem_noverlap by (apply SEP; first [reflexivity | discriminate]); exact Q16).
      assert (Q24': s2 V_MEM64 Ⓠ[s0 R_RSP ⊖ 24] = s0 R_RBX)
        by (rewrite S2M, getmem_noverlap by (apply SEP; first [reflexivity | discriminate]); exact Q24).
      destruct CS' as (D0 & D1 & D2 & D3 & D4 & D5).
      unfold s2 in D0, D1, D2, D3, D4, D5.
      rewrite !update_frame in D0, D1, D2, D3, D4, D5 by discriminate.
      x64_step; rewrite S2R, RA; repeat x64_step.
      all: rewrite ?(N.mod_small (s' R_RAX)) in BC by exact RAXB; first [apply N.eqb_eq in BC | apply N.eqb_neq in BC].
      * (* found *)
        split. left. exists i. split. exact I12. split. apply RZ, BC.
          rewrite RBP, N.shiftr_0_r, (N.mod_small (i + 1)) by (clear - I12; change (2^32) with 4294967296; lia).
          apply scast_32_64_small. clear - I12; change (2^31) with 2147483648; lia.
        split. exact F2. split. apply N.mod_small, RB.
        unfold callee_saved_eq. reg. rewrite Q8', Q16', Q24', D3, D4, D5. repeat split; sexact.
      * (* next entry *)
        exists (i + 1). split. clear - I12; lia. lst_tac.
        -- intros j J. destruct (N.eq_dec j i) as [->|NE]; [|apply NO; clear - J NE; lia].
           intro IS. apply BC, RZ, IS.
        -- rewrite RBX, UE. rewrite N.mod_small by (clear - I12; change (2^64) with 18446744073709551616; lia). clear; lia.
        -- rewrite RBP. rewrite N.mod_small by (clear - I12; change (2^32) with 4294967296; lia). clear; lia.
        -- rewrite D2. exact R12.
        -- rewrite D3. exact C3.
        -- rewrite D4. exact C4.
        -- rewrite D5. exact C5.
Qed.

(* ---- wctype_l ---- *)

Definition wctype_l_program : program := updateall2 wctype_l_amd64 wctype_program.

Lemma wctype_l_program_welltyped: welltyped_prog x64typctx wctype_l_program.
Proof.
  intros s a. unfold wctype_l_program, updateall2 at 1, updateall.
  destruct (wctype_program s a) as [[sz q]|] eqn:SL.
    pose proof (wctype_program_welltyped s a) as WT. rewrite SL in WT. exact WT.
    apply wctype_l_amd64.welltyped.
Qed.

Lemma wctype_in: prog_subset wctype_amd64 wctype_program.
Proof.
  intros s a insn SC. unfold wctype_program, updateall2, updateall.
  destruct (strcmp_amd64 s a) eqn:T; [|exact SC].
  exfalso. revert SC T. unfold wctype_amd64, strcmp_amd64.
  repeat first
  [ discriminate
  | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
Qed.

Definition wctype_l_invs (s0:store) (m p:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0x1417a0 => Some (st V_MEM64 = m /\ st R_RDI = p /\ st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st)
  | 0x12818e => Some (wctype_post s0 m p st)
  | _ => None
  end | _ => None end.

Theorem wctype_l_correct:
  forall prog s0 t st' x' m p
         (WCTYPE_L: prog_subset wctype_l_amd64 prog)
         (WCTYPE: prog_subset wctype_amd64 prog) (STRCMP: prog_subset strcmp_amd64 prog)
         (ENTRY: startof t (x',st') = (Addr 0x1417a0, s0))
         (MDL: models x64typctx s0)
         (MEM: s0 V_MEM64 = m) (P: s0 R_RDI = p) (OK: wctype_ok m p (s0 R_RSP)),
  satisfies_all prog (wctype_l_invs s0 m p) wctype_exit ((x',st')::t).
Proof.
  intros prog s0 t st' x' m p WCTYPE_L WCTYPE STRCMP ENTRY MDL MEM P OK.
  eapply satisfies_all_pmono with (p1:=wctype_l_program).
    unfold wctype_l_program, wctype_program. repeat apply updateall2_lub; assumption.
    intros a s1 t1 EXIT NOCODE. unfold wctype_l_invs.
    unfold wctype_l_program, wctype_program, updateall2, updateall in NOCODE.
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
  eapply models_at_invariant; try eassumption. apply wctype_l_program_welltyped. intro MDL1.
  clear - PRE MDL1 OK. rename t1 into t.
  destruct_inv 64 PRE.
  destruct PRE as (MEM & RDI & RSP & CS).
  x64_step.
  match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s2 := S) end.
  apply (models_after_steps wctype_l_program _ _ _ _ s2 nil _ s1 t MDL1 wctype_l_program_welltyped).
  intro MDL2.
  eapply (tail_leaf_ni wctype_l_program wctype_program _ _ (wctype_invs s2 (s2 V_MEM64) p) wctype_exit).
  - apply prog_subset_updateall2.
  - intros a s t' EXIT NOCODE. unfold wctype_invs.
    unfold wctype_program, updateall2, updateall in NOCODE.
    repeat first
    [ reflexivity | discriminate EXIT | discriminate NOCODE
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  - intros t' [x' s'] START. apply wctype_correct; first
      [ apply wctype_in | (unfold wctype_program; apply prog_subset_updateall2) | assumption | reflexivity
      | (unfold s2; reg; assumption) | idtac ].
    unfold s2. reg. rewrite ?RSP, ?MEM. exact OK.
  - intros a s t' NC X2. unfold wctype_l_invs, wctype_exit. unfold wctype_exit in X2.
    unfold wctype_program, updateall2, updateall in NC.
    repeat first
    [ split | reflexivity | (exfalso; apply NC; reflexivity) | discriminate X2
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  - intros a s t' X2. unfold wctype_exit, wctype_l_invs, wctype_invs. unfold wctype_exit in X2.
    repeat first
    [ discriminate X2
    | (split; [reflexivity|]; unfold post_or_true, true_inv; intro POST)
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    all: destruct CS as (B0 & B1 & B2 & B3 & B4 & B5).
    all: unfold wctype_post, callee_saved_eq in POST |- *; unfold s2 in POST.
    all: rewrite ?update_frame in POST by discriminate.
    all: rewrite MEM, RSP, B0, B1, B2, B3, B4, B5 in POST.
    all: exact POST.
  - intros [[a|i] s] t'; reflexivity.
  - intros [[a|i] s] t'; reflexivity.
  - intros a s t' X. unfold wctype_exit in X. addr_cases X; discriminate.
  - split; reflexivity.
  - intros. split; reflexivity.
Qed.
