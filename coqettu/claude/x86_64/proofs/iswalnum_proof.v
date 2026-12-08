(* iswalnum -- wide alphanumeric test (musl x86_64, C), composed with iswalpha

   SEMANTICS
   ---------
   musl src/ctype/iswalnum.c:

       int iswalnum(wint_t wc)
       {
           return iswdigit(wc) || iswalpha(wc);
       }

   iswdigit is inlined ((unsigned)wc-'0' < 10); iswalpha is CALLed (its
   contract, a two-level bitmap lookup, is iswalpha_correct in
   stubs_misc_proof.v) and used through call_leaf_ni.

   SPECIFICATION (man 3 iswalnum, Linux man-pages 6.9.1)
   ----------------------------------------------------
     The iswalnum() function is the wide-character equivalent of the
     isalnum(3) function.  It tests whether wc is a wide character belonging
     to the wide-character class "alnum".
     RETURN VALUE: nonzero if wc is a wide character belonging to the
     wide-character class "alnum"; otherwise, zero.

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            iswalnum at 0x4168e, iswalpha at 0x416b7 (Ghidra image base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq (tools/ghidra-lifter) with
            --globalAddressing; see programs/iswalnum_amd64.v, iswalpha_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = x (wc in its low 32 bits); RSP = rsp; m = memory.
   Output:  At a RET (0x14169b, 0x1416b1): RAX = 1 if (wc - '0') mod 2^32 <= 9,
            else 1 if alpha_val m x <> 0 (iswalpha's result), else 0;
            nothing outside the 16 bytes below rsp changes; RSP = rsp; RBX,
            RBP, R12-R15 unchanged.
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.iswalnum_amd64 CoqEtTu.programs.iswalpha_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia Bool List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_compose.
Require Import CoqEtTu.proofs.pthread_misc_proof CoqEtTu.proofs.stubs_misc_proof.
Open Scope N.

(* iswalpha's result, as stated by iswalpha_correct *)
Definition iswalpha_f : memory -> N -> N -> N -> N := fun m x y z =>
  if (x mod 2^32) <=? 131071
  then (m Ⓑ[0x171420 + (m Ⓑ[0x171420 + ((x mod 2^32) >> 8)] * 32 + (((x mod 2^32) >> 3) .& 31))] >> ((x mod 2^32) .& 7)) .& 1
  else if (x mod 2^32) <=? 196605 then 1 else 0.
Definition alpha_val (m x:N) := iswalpha_f m x 0 0.

Lemma alpha_lt2: forall m x y z, iswalpha_f m x y z < 2.
Proof.
  intros. assert (L: forall a, a .& 1 < 2)
    by (intro a; change (a .& 1) with (a .& N.ones 1); rewrite N.land_ones; apply N.mod_lt; discriminate).
  unfold iswalpha_f. destruct (_ <=? 131071).
  - apply L.
  - destruct (_ <=? 196605); reflexivity.
Qed.

(* the table bytes iswalpha reads lie in [0x171420, 0x171420 + 8192) *)
Lemma alpha_frame: forall (m:memory) v rsp x y z y' z', ~ overlap 64 0x171420 8192 (rsp ⊖ 16) 16 ->
  iswalpha_f (m [Ⓠrsp ⊖ 16 := v]) x y z = iswalpha_f m x y' z'.
Proof.
  intros m v rsp x y z y' z' NOV.
  assert (RD: forall i, i < 8192 -> (m [Ⓠrsp ⊖ 16 := v]) Ⓑ[0x171420 + i] = m Ⓑ[0x171420 + i]).
  { intros i I. apply getmem_noverlap. intros [a [b [A [B E]]]]. apply NOV. exists i, b.
    split. exact I. split. lia. clear - E A. mlia64. }
  unfold iswalpha_f. destruct (x mod 2^32 <=? 131071) eqn:W; [|reflexivity].
  apply N.leb_le in W.
  assert (I1: x mod 2^32 >> 8 < 512).
  { rewrite N.shiftr_div_pow2. apply N.Div0.div_lt_upper_bound. change (2^8 * 512) with 131072. lia. }
  rewrite (RD (x mod 2^32 >> 8)) by lia.
  assert (B: m Ⓑ[0x171420 + (x mod 2^32 >> 8)] < 256) by apply (getmem_bound 64 LittleE 1).
  assert (I2: (x mod 2^32 >> 3) .& 31 < 32).
  { change 31 with (N.ones 5). rewrite N.land_ones. apply N.mod_lt. discriminate. }
  rewrite RD by lia. reflexivity.
Qed.

Definition iswalnum_program : program := updateall2 iswalnum_amd64 iswalpha_amd64.

Lemma iswalnum_program_welltyped: welltyped_prog x64typctx iswalnum_program.
Proof.
  intros s a. unfold iswalnum_program, updateall2, updateall.
  destruct (iswalpha_amd64 s a) as [[sz q]|] eqn:SC.
    pose proof (iswalpha_amd64.welltyped s a) as WT. rewrite SC in WT. exact WT.
    apply iswalnum_amd64.welltyped.
Qed.

Definition iswalnum_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x14169b | 0x1416b1 => true
  | _ => false end | _ => false end.

Definition iswalnum_post (s0:store) (m x:N) (s:store) :=
  s R_RAX = (if msub 32 x 48 <=? 9 then 1 else if alpha_val m x =? 0 then 0 else 1) /\
  stack_frame m (s V_MEM64) (s0 R_RSP) 16 /\ s R_RSP = s0 R_RSP /\ callee_saved_eq s0 s.

Definition iswalnum_invs (s0:store) (m x:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0x14168e => Some (s V_MEM64 = m /\ s R_RDI = x /\ s R_RSP = s0 R_RSP /\ callee_saved_eq s0 s)
  | 0x1416a0 => Some (s V_MEM64 = m /\ s R_RDI = x /\ s R_RSP = s0 R_RSP ⊖ 8 /\ callee_saved_eq s0 s /\
                      9 < msub 32 x 48)
  | 0x14169b | 0x1416b1 => Some (iswalnum_post s0 m x s)
  | _ => None
  end | _ => None end.

Ltac reg := repeat first [rewrite update_updated | rewrite update_frame by discriminate].
Ltac bnorm :=
  repeat match goal with
  | H: (_ <? _) = true |- _ => apply N.ltb_lt in H
  | H: (_ <? _) = false |- _ => apply N.ltb_ge in H
  | H: (_ =? _) = true |- _ => apply N.eqb_eq in H
  | H: (_ =? _) = false |- _ => apply N.eqb_neq in H
  end.
Ltac sexact := match goal with H: ?T |- ?G => constr_eq T G; exact H end.

Theorem iswalnum_correct:
  forall prog s t s' x' m x
         (ISWALNUM: prog_subset iswalnum_amd64 prog) (ISWALPHA: prog_subset iswalpha_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x14168e, s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (X: s R_RDI = x)
         (NOV: ~ overlap 64 0x171420 8192 (s R_RSP ⊖ 16) 16),
  satisfies_all prog (iswalnum_invs s m x) iswalnum_exit ((x',s')::t).
Proof.
  intros prog s0 t s' x' m x ISWALNUM ISWALPHA ENTRY MDL MEM X NOV.
  assert (RB: s0 R_RSP < 2^64) by (apply (MDL R_RSP 64); reflexivity).
  eapply satisfies_all_pmono with (p1:=iswalnum_program).
    unfold iswalnum_program. apply updateall2_lub; assumption.
    intros a s1 t1 EXIT NOCODE. unfold iswalnum_invs.
    unfold iswalnum_program, updateall2, updateall in NOCODE.
    repeat first
    [ reflexivity | discriminate EXIT | discriminate NOCODE
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  intros [x1 s1] t1 START. rewrite ENTRY in START.
  clear - s0 m x MDL MEM X RB NOV START.
  rename t1 into t. rename s1 into s'. rename x1 into x'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. x64_step. conj_tac. apply callee_saved_eq_refl.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply iswalnum_program_welltyped. intro MDL1.
  clear - PRE MDL1 RB NOV. rename t1 into t.
  destruct_inv 64 PRE.
  - destruct PRE as [MEM [X [RSP CS]]].
    assert (M57: msub 32 x 48 = 9 <-> x mod 2^32 = 57)
      by (unfold msub; change (2^32) with 4294967296; split; intro H; [| rewrite <- N.add_mod_idemp_l, H by discriminate; reflexivity]; lia).
    repeat x64_step.
    all: destruct (msub 32 x 48 <? 9) eqn:E1; destruct (x mod 2^32 =? 57) eqn:E2; cbn in BC;
         try discriminate BC; try (exfalso; apply BC; reflexivity).
    all: bnorm.
    all: try (rewrite (proj2 (N.leb_le (msub 32 x 48) 9)) by (first [lia | rewrite (proj2 M57) by assumption; lia]);
              split; [reflexivity|]; split; [rewrite MEM; apply stack_frame_refl|]; conj_tac).
    conj_tac. assert (msub 32 x 48 <> 9) by (intro H; apply E2, M57, H). lia.
  - destruct PRE as [MEM [X [RSP [CS NB]]]].
    x64_step.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s2 := S) end.
    apply (models_after_steps iswalnum_program _ _ _ _ s2 nil _ s1 t MDL1 iswalnum_program_welltyped).
    intro MDL2.
    assert (S2M: s2 V_MEM64 = m [Ⓠs0 R_RSP ⊖ 16 := 0x1416a5]) by (unfold s2; reg; rewrite ?MEM; sreflexivity).
    eapply (call_leaf_ni iswalnum_program iswalpha_amd64 _ _
              (pm_invs 0x1416b7 [0x1416ca; 0x1416f8] (Some iswalpha_f) (fun m x y z => m)
                       s2 (s2 V_MEM64) x (s2 R_RSI) (s2 R_RDX))
              (pm_exit [0x1416ca; 0x1416f8])).
    + apply prog_subset_updateall2.
    + intros a st t' EXIT NOCODE. unfold pm_invs, pm_exit in *. cbn [existsb orb] in *.
      repeat match goal with |- context [a =? ?e] => destruct (N.eqb_spec a e) as [->|_] end;
      first [discriminate NOCODE | discriminate EXIT | reflexivity].
    + intros t' [x' s''] START.
      apply iswalpha_correct; [apply prog_subset_refl | exact START | exact MDL2 | reflexivity
                              | unfold s2; reg; exact X | reflexivity | reflexivity].
    + intros a st t' NCD. unfold iswalnum_invs, iswalnum_exit.
      repeat first
      [ split | reflexivity | (exfalso; apply NCD; reflexivity)
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    + intros [[a|i] st] t'; reflexivity.
    + intros [[a|i] st] t'; reflexivity.
    + intros a st t' XX. unfold pm_exit in XX. cbn [existsb orb] in XX.
      repeat match type of XX with context [a =? ?e] => destruct (N.eqb_spec a e) as [->|_] end;
      first [discriminate XX | discriminate].
    + split; reflexivity.
    + intros. split; reflexivity.
    + intros a' s' t2 ENTRY' UT PRE.
      unfold get_postcondition in PRE.
      destruct (pm_exit _ _) eqn:EX; [|destruct PRE].
      unfold pm_exit in EX. cbn [existsb orb] in EX.
      destruct (N.eqb_spec a' 0x1416ca) as [->|N1]; [|destruct (N.eqb_spec a' 0x1416f8) as [->|N2]; [|discriminate EX]].
      all: simpl in PRE.
      all: apply (models_after_steps _ _ _ _ _ s' t2 _ s1 t MDL1 iswalnum_program_welltyped).
      all: intro MDL3.
      all: destruct PRE as [RAX [MEM' [RSP' CS']]].
      all: assert (RA: s' V_MEM64 Ⓠ[s0 R_RSP ⊖ 16] = 0x1416a5)
             by (rewrite MEM', S2M, getmem_setmem by discriminate; reflexivity).
      all: rewrite MEM' in RA.
      all: assert (S2R: s2 R_RSP = s0 R_RSP ⊖ 16) by (unfold s2; reg; reflexivity).
      all: x64_step; rewrite S2R, RA; repeat x64_step.
      all: rewrite S2M, (alpha_frame _ _ _ _ _ _ 0 0 NOV).
      all: rewrite N.mod_small by (pose proof (alpha_lt2 m x 0 0); change (2^32) with 4294967296; lia).
      all: rewrite (proj2 (N.leb_gt (msub 32 x 48) 9) NB).
      all: split; [reflexivity|].
      all: split; [apply stack_frame_store; [lia | reflexivity | apply stack_frame_refl]|].
      all: split; [apply N.mod_small, RB|].
      all: destruct CS as (B0 & B1 & B2 & B3 & B4 & B5); destruct CS' as (C0 & C1 & C2 & C3 & C4 & C5).
      all: unfold s2 in C0, C1, C2, C3, C4, C5; rewrite !update_frame in C0, C1, C2, C3, C4, C5 by discriminate.
      all: unfold callee_saved_eq; reg; rewrite C0, C1, C2, C3, C4, C5; repeat split; sexact.
Qed.
