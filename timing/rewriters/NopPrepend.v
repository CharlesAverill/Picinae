(* Timing preservation for a NOP-prepending binary rewriter (RISC-V / NEORV32).

   Rewriter.  Following the shape of the ARM CFI rewriters (Examples/arm7_cfi.v,
   caandt/kotori), the rewriter consumes the original code words [code] that live
   at base address [bi] and emits a list of blocks, one per original instruction,
   to be laid out at a new base address [bi'].  This rewriter's only change is
   that the first block is [NOP; code[0]]:

       nop_prepend [z0; z1; ...; zn] = [[NOP; z0]; [z1]; ...; [zn]]

   so in the rewritten program every original instruction at bi+4k now lives at
   bi'+4+4k, and the NOP is at bi'.  bi' may equal bi (an in-place insertion at the
   head of the function) or be a fresh code section, as in arm7_cfi.

   Theorem.  Given any timing proof (satisfies_all over invariants that mention
   cycle_count_of_trace) of the original program from bi, we obtain a proof for
   the rewritten program from bi' with no re-stepping.  The cycle count of every
   rewritten trace is the old cycle count plus [taddi], the time of the NOP
   (addi x0,x0,0).

   Scope (Phase 1, "PC-free").  Every instruction that the old proof can step is
   checked by a boolean function, decided by computation for a concrete program, to
   be one of the following:
     - an instruction whose IL does not depend on its own address (everything
       except branches, jal, jalr, auipc);
     - a conditional branch or a [jal x0] whose target lies inside the code
       (or at the end of the code if that address is an exit), and whose
       re-execution at the shifted address lands on the shifted target.
   Instructions at user-declared exit addresses (e.g. a final [ret]) are never
   stepped by a timing proof, so they are unrestricted.  Linking jumps and
   auipc, which write code addresses into registers, are out of scope here.

   The statement is made inside a functor over the CPU, the original program, and
   the code layout, so that it can be instantiated next to any existing
   RISCVTiming-based proof without modifying it. *)

Require Import RISCVTiming.
Require Import FunctionalExtensionality.
Require Import ZArith.
Import ListNotations.

Open Scope N_scope.

(* ---------------------------------------------------------------------- *)
(* The rewriter (ISA-level, independent of any particular program).        *)

Definition nop_word : N := 0x00000013. (* addi x0,x0,0 *)

Definition nop_prepend (code : list N) : list (list N) :=
  match code with
  | [] => [[nop_word]]
  | z :: zs => [nop_word; z] :: map (fun z => [z]) zs
  end.

Lemma concat_nop_prepend :
  forall code, concat (nop_prepend code) = nop_word :: code.
Proof.
  destruct code as [|z zs]. reflexivity.
  simpl. f_equal. f_equal. induction zs. reflexivity. simpl. now rewrite IHzs.
Qed.

(* Lay out a list of words starting at [base]; outside it, fall back to [dflt]. *)
Definition layout (base : addr) (ws : list N) (dflt : addr -> N) (a : addr) : N :=
  if (base <=? a) && (a <? base + 4 * N.of_nat (length ws)) && ((a - base) mod 4 =? 0)
  then nth (N.to_nat ((a - base) / 4)) ws 0
  else dflt a.

Lemma layout_nth :
  forall base ws dflt k, (k < length ws)%nat ->
  layout base ws dflt (base + 4 * N.of_nat k) = nth k ws 0.
Proof.
  intros. unfold layout.
  replace (base + 4 * N.of_nat k - base) with (N.of_nat k * 4) by lia.
  rewrite N.mod_mul, N.div_mul by discriminate. rewrite Nat2N.id.
  replace ((base <=? base + 4 * N.of_nat k) && (base + 4 * N.of_nat k <? base + 4 * N.of_nat (length ws))
           && (0 =? 0)) with true. reflexivity.
  symmetry. apply andb_true_intro; split; [apply andb_true_intro; split|]; try apply N.eqb_refl.
  apply N.leb_le. lia. apply N.ltb_lt. lia.
Qed.

(* The exact jump targets computed by the RISC-V lifter. *)
Definition branch_target (a : addr) (off : Z) : N := (Z.to_N (Z.of_N a + off)) mod 2^32.
Definition jal_target (a : addr) (off : Z) : N := N.land (Z.to_N (Z.of_N a + off)) (N.ones 32 - 1).

(* ---------------------------------------------------------------------- *)
(* Layout of the original code.                                            *)

Module Type CodeInfo.
  Parameter bi : addr.          (* base of the original code *)
  Parameter bi' : addr.         (* base of the rewritten code *)
  Parameter code : list N.      (* original instruction words, at bi, bi+4, ... *)
  Parameter xaddrs : list addr. (* exit addresses (never stepped by the timing proof) *)
End CodeInfo.

Module NopPrepend (cpu : RVCPUTimingBehavior) (P : ProgramInformation) (C : CodeInfo).

Import C.

Definition n : N := N.of_nat (length code).
Definition cend : addr := bi + 4 * n.   (* first address after the code *)

Definition memb (a : addr) (l : list addr) : bool := existsb (N.eqb a) l.
Definition endx : bool := memb cend xaddrs.

(* Old-code addresses that a trace may visit: aligned, in the code, or at the end of
   the code if that is an exit address. *)
Definition good_addr (a : addr) : bool :=
  (bi <=? a) && ((a - bi) mod 4 =? 0) && ((a <? cend) || (endx && (a =? cend))).

(* Address translation: old code (including its end) -> new code. *)
Definition shift (a : addr) : addr :=
  if (bi <=? a) && (a <=? cend) then a - bi + bi' + 4 else a.
Definition unshift (a : addr) : addr :=
  if (bi' + 4 <=? a) && (a <=? bi' + 4 + 4 * n) then a - (bi' + 4) + bi else a.

Definition shift_exit (x : exit) : exit :=
  match x with Addr a => Addr (shift a) | Raise i => Raise i end.
Definition unshift_exit (x : exit) : exit :=
  match x with Addr a => Addr (unshift a) | Raise i => Raise i end.
Definition shift_entry (xs : exit * store) : exit * store := (shift_exit (fst xs), snd xs).
Definition unshift_entry (xs : exit * store) : exit * store := (unshift_exit (fst xs), snd xs).

(* An old trace t, started from store s0, corresponds to this new trace: the same
   steps at shifted addresses, preceded (at the start) by the NOP at bi'. *)
Definition tr (s0 : store) (t : trace) : trace := map shift_entry t ++ [(Addr bi', s0)].
Definition untr (t : trace) : trace := map unshift_entry (removelast t).

(* ---------------------------------------------------------------------- *)
(* The rewritten program.                                                  *)

Module P' <: ProgramInformation.
  Definition entry_addr : addr := bi'.
  Definition binary : addr -> N := layout bi' (concat (nop_prepend code)) P.binary.
  Definition exits (t : trace) : bool :=
    match t with [] | [_] => false | _ => P.exits (untr t) end.
End P'.

Module T  := RISCVTiming cpu P.
Module A  := RISCVTimingAutomation T.
Module T' := RISCVTiming cpu P'.
Module A' := RISCVTimingAutomation T'.

(* Invariants of the old proof, read through the translation.  There is no
   invariant at the NOP itself. *)
Definition shift_invs (invs : trace -> option Prop) (t : trace) : option Prop :=
  match t with [] | [_] => None | _ => invs (untr t) end.

(* ---------------------------------------------------------------------- *)
(* The PC-freedom check.                                                   *)

Definition target_ok (tgt tgt' : addr) : bool := good_addr tgt && (tgt' =? shift tgt).

(* [last] says whether this is the final instruction of the code, whose
   fall-through leaves the code. *)
Definition pcf_inst (a : addr) (w : N) (last : bool) : bool :=
  match rv_decode w with
  | R5_Beq _ _ off | R5_Bne _ _ off | R5_Blt _ _ off
  | R5_Bge _ _ off | R5_Bltu _ _ off | R5_Bgeu _ _ off =>
      target_ok (branch_target a off) (branch_target (shift a) off) && (negb last || endx)
  | R5_Jal 0 off => target_ok (jal_target a off) (jal_target (shift a) off)
  | R5_Jal _ _ | R5_Jalr _ _ _ | R5_Auipc _ _ => false
  | _ => negb last || endx
  end.

Fixpoint pcf_list (a : addr) (ws : list N) : bool :=
  match ws with
  | [] => true
  | w :: ws' => (memb a xaddrs || pcf_inst a w (match ws' with [] => true | _ => false end))
                && pcf_list (a + 4) ws'
  end.

Fixpoint code_ok (a : addr) (ws : list N) : bool :=
  match ws with
  | [] => true
  | w :: ws' => (P.binary a =? w) && code_ok (a + 4) ws'
  end.

(* Everything the theorem assumes about the program. *)
Record Assumptions : Prop := {
  A_code  : code_ok bi code = true;
  A_pcf   : pcf_list bi code = true;
  A_exits : Forall (fun a => forall s t, P.exits ((Addr a, s) :: t) = true) xaddrs;
  A_nil   : P.exits [] = false;
  A_entry : good_addr bi = true    (* the code is non-empty, or its end is an exit *)
}.

(* ---------------------------------------------------------------------- *)
(* Bookkeeping lemmas.                                                     *)

Lemma code_ok_nth :
  forall ws a, code_ok a ws = true ->
  forall k, (k < length ws)%nat -> P.binary (a + 4 * N.of_nat k) = nth k ws 0.
Proof.
  induction ws as [|w ws IH]; intros a OK k LT. simpl in LT; lia.
  simpl in OK. apply andb_prop in OK as [B OK]. destruct k as [|k].
    rewrite N.add_0_r. now apply N.eqb_eq.
    simpl. rewrite <- (IH (a+4) OK k) by (simpl in LT; lia). f_equal. lia.
Qed.

Lemma pcf_list_nth :
  forall ws a, pcf_list a ws = true ->
  forall k, (k < length ws)%nat ->
  memb (a + 4 * N.of_nat k) xaddrs = true \/
  pcf_inst (a + 4 * N.of_nat k) (nth k ws 0) (Nat.eqb (S k) (length ws)) = true.
Proof.
  induction ws as [|w ws IH]; intros a OK k LT. simpl in LT; lia.
  simpl in OK. apply andb_prop in OK as [B OK]. destruct k as [|k].
    rewrite N.add_0_r. apply orb_prop in B. destruct ws; assumption.
    simpl in LT. destruct (IH (a+4) OK k ltac:(lia)) as [M|M];
      replace (a + 4 + 4 * N.of_nat k) with (a + 4 * N.of_nat (S k)) in M by lia; auto.
Qed.

Lemma memb_In : forall a l, memb a l = true -> In a l.
Proof.
  unfold memb. intros. apply existsb_exists in H as [x [IN EQ]].
  apply N.eqb_eq in EQ. now subst.
Qed.

Section WithAssumptions.
Variable HYP : Assumptions.

Lemma memb_exit : forall a s t, memb a xaddrs = true -> P.exits ((Addr a, s) :: t) = true.
Proof.
  intros. apply memb_In in H. pose proof (A_exits HYP) as XS.
  rewrite Forall_forall in XS. now apply XS.
Qed.

(* A visited old address that is not an exit is the address of a code word. *)
Lemma good_index :
  forall a s t, good_addr a = true -> P.exits ((Addr a, s) :: t) = false ->
  exists k, (k < length code)%nat /\ a = bi + 4 * N.of_nat k.
Proof.
  unfold good_addr. intros a s t G X.
  apply andb_prop in G as [G LT]. apply andb_prop in G as [LE AL].
  apply N.leb_le in LE. apply N.eqb_eq in AL.
  apply orb_prop in LT as [LT|EQ].
  - apply N.ltb_lt in LT. unfold cend, n in LT.
    pose proof (N.div_mod (a - bi) 4 ltac:(discriminate)) as DM. rewrite AL in DM.
    exists (N.to_nat ((a - bi) / 4)). rewrite N2Nat.id. split; [|lia].
    enough ((a - bi) / 4 < N.of_nat (length code)) by lia. lia.
  - apply andb_prop in EQ as [E EQ]. apply N.eqb_eq in EQ. subst a.
    unfold endx in E. rewrite (memb_exit _ s t E) in X. discriminate.
Qed.

End WithAssumptions.

Lemma shift_code :
  forall k, (k <= length code)%nat -> shift (bi + 4 * N.of_nat k) = bi' + 4 + 4 * N.of_nat k.
Proof.
  intros. unfold shift, cend, n.
  replace ((bi <=? bi + 4 * N.of_nat k) && (bi + 4 * N.of_nat k <=? bi + 4 * N.of_nat (length code)))
    with true. lia.
  symmetry. apply andb_true_intro. split; apply N.leb_le; lia.
Qed.

Lemma shift_succ :
  forall a, bi <= a -> a + 4 <= cend -> shift (a + 4) = shift a + 4.
Proof.
  intros. unfold shift.
  replace ((bi <=? a + 4) && (a + 4 <=? cend)) with true by (symmetry; apply andb_true_intro; split; apply N.leb_le; lia).
  replace ((bi <=? a) && (a <=? cend)) with true by (symmetry; apply andb_true_intro; split; apply N.leb_le; lia).
  lia.
Qed.

Lemma good_bounds : forall a, good_addr a = true -> bi <= a <= cend.
Proof.
  unfold good_addr. intros. apply andb_prop in H as [G LT]. apply andb_prop in G as [LE _].
  apply N.leb_le in LE. apply orb_prop in LT as [LT|EQ].
    apply N.ltb_lt in LT. lia.
    apply andb_prop in EQ as [_ EQ]. apply N.eqb_eq in EQ. lia.
Qed.

Lemma unshift_shift : forall a, good_addr a = true -> unshift (shift a) = a.
Proof.
  intros a G. apply good_bounds in G. unfold shift, unshift.
  replace ((bi <=? a) && (a <=? cend)) with true by (symmetry; apply andb_true_intro; split; apply N.leb_le; lia).
  replace ((bi' + 4 <=? a - bi + bi' + 4) && (a - bi + bi' + 4 <=? bi' + 4 + 4 * n)) with true.
    lia.
  symmetry. apply andb_true_intro. split; apply N.leb_le; unfold cend in G; lia.
Qed.

Lemma binary'_nop : P'.binary bi' = nop_word.
Proof.
  assert (L := layout_nth bi' (concat (nop_prepend code)) P.binary 0%nat).
  change (N.of_nat 0) with 0 in L. rewrite N.mul_0_r, N.add_0_r in L.
  unfold P'.binary. rewrite L. now rewrite concat_nop_prepend.
  rewrite concat_nop_prepend. simpl. lia.
Qed.

Lemma binary'_code :
  forall k, (k < length code)%nat -> P'.binary (shift (bi + 4 * N.of_nat k)) = nth k code 0.
Proof.
  intros. rewrite shift_code by lia. unfold P'.binary.
  replace (bi' + 4 + 4 * N.of_nat k) with (bi' + 4 * N.of_nat (S k)) by lia.
  rewrite layout_nth. now rewrite concat_nop_prepend.
  rewrite concat_nop_prepend. simpl. lia.
Qed.

Lemma lifted_old : forall s a, T.lifted_prog s a = Some (4, rv2il a (rv_decode (P.binary a))).
Proof. reflexivity. Qed.

Lemma lifted_new : forall s a, T'.lifted_prog s a = Some (4, rv2il a (rv_decode (P'.binary a))).
Proof. reflexivity. Qed.

(* ---------------------------------------------------------------------- *)
(* One instruction, executed at its new address, behaves like the original. *)

Definition pcdep (i : rv_asm) : bool :=
  match i with
  | R5_Beq _ _ _ | R5_Bne _ _ _ | R5_Blt _ _ _ | R5_Bge _ _ _ | R5_Bltu _ _ _ | R5_Bgeu _ _ _
  | R5_Jal _ _ | R5_Jalr _ _ _ | R5_Auipc _ _ => true
  | _ => false
  end.

Fixpoint has_jmp (q : stmt) : bool :=
  match q with
  | Jmp _ => true
  | Seq q1 q2 | If _ q1 q2 => has_jmp q1 || has_jmp q2
  | Rep _ q1 => has_jmp q1
  | _ => false
  end.

Lemma has_jmp_iter : forall q k, has_jmp q = false -> has_jmp (N.iter k (Seq q) Nop) = false.
Proof.
  intros q k H. induction k using N.peano_ind. reflexivity.
  rewrite N.iter_succ. simpl. now rewrite H, IHk.
Qed.

Lemma exec_nojmp :
  forall c s q c' s' x, exec_stmt c s q c' s' x -> has_jmp q = false ->
  x = None \/ exists i, x = Some (Raise i).
Proof.
  intros c s q c' s' x XS. induction XS; intro NJ; simpl in NJ;
    try (apply orb_false_iff in NJ as [NJ1 NJ2]); eauto; try discriminate.
  apply IHXS. destruct b; assumption.
  apply IHXS. now apply has_jmp_iter.
Qed.

Lemma has_jmp_r5mov : forall r e, has_jmp (r5mov r e) = false.
Proof. destruct r; reflexivity. Qed.

Lemma straight_line :
  forall i a a', pcdep i = false ->
  rv2il a i = rv2il a' i /\ has_jmp (rv2il a i) = false.
Proof.
  intros. destruct i; try discriminate; split; try reflexivity;
    simpl; try apply has_jmp_r5mov; reflexivity.
Qed.

Lemma pcf_straight :
  forall a w last, pcdep (rv_decode w) = false -> pcf_inst a w last = negb last || endx.
Proof. intros. unfold pcf_inst. destruct (rv_decode w); try reflexivity; discriminate. Qed.

Lemma r5branch_back :
  forall c s e a a' off c' s1 x',
  exec_stmt c s (r5branch e a' off) c' s1 x' ->
  (x' = None /\ exec_stmt c s (r5branch e a off) c' s1 None) \/
  (x' = Some (Addr (branch_target a' off)) /\
   exec_stmt c s (r5branch e a off) c' s1 (Some (Addr (branch_target a off)))).
Proof.
  unfold r5branch, branch_target. intros. inversion H; subst. destruct b.
  - inversion XS; subst. left. split. reflexivity. eapply XIf. exact E. apply XNop.
  - inversion XS; subst. inversion E0; subst. right. split. reflexivity.
    eapply XIf. exact E. apply XJmp with (w := 32). apply EWord.
Qed.

Lemma jal0_back :
  forall c s a a' off c' s1 x',
  exec_stmt c s (rv2il a' (R5_Jal 0 off)) c' s1 x' ->
  x' = Some (Addr (jal_target a' off)) /\
  exec_stmt c s (rv2il a (R5_Jal 0 off)) c' s1 (Some (Addr (jal_target a off))).
Proof.
  unfold jal_target. simpl. intros. inversion H; subst.
  - inversion XS.
  - inversion XS1; subst. inversion XS0; subst. inversion E; subst. split. reflexivity.
    eapply XSeq2. apply XNop. apply XJmp with (w := 32). apply EWord.
Qed.

Definition good_exit (x : exit) : bool :=
  match x with Addr a => good_addr a | Raise _ => true end.

Lemma fallthru_good :
  forall k, (k < length code)%nat -> (negb (Nat.eqb (S k) (length code)) || endx) = true ->
  good_addr (bi + 4 * N.of_nat k + 4) = true.
Proof.
  intros k LT FT. unfold good_addr, cend, n.
  replace (bi + 4 * N.of_nat k + 4 - bi) with (N.of_nat (S k) * 4) by lia.
  rewrite N.Div0.mod_mul. simpl (_ =? 0).
  replace (bi <=? bi + 4 * N.of_nat k + 4) with true by (symmetry; apply N.leb_le; lia).
  simpl. destruct (Nat.eqb_spec (S k) (length code)) as [EQ|NE].
  - simpl in FT. rewrite FT. replace (bi + 4 * N.of_nat k + 4 =? bi + 4 * N.of_nat (length code)) with true
      by (symmetry; apply N.eqb_eq; lia). apply orb_true_r.
  - replace (bi + 4 * N.of_nat k + 4 <? bi + 4 * N.of_nat (length code)) with true
      by (symmetry; apply N.ltb_lt; lia). reflexivity.
Qed.

Lemma step_back :
  forall k w c s c' s1 x', (k < length code)%nat ->
  let a := bi + 4 * N.of_nat k in
  pcf_inst a w (Nat.eqb (S k) (length code)) = true ->
  exec_stmt c s (rv2il (shift a) (rv_decode w)) c' s1 x' ->
  exists x, exec_stmt c s (rv2il a (rv_decode w)) c' s1 x /\
    exitof (shift a + 4) x' = shift_exit (exitof (a + 4) x) /\
    good_exit (exitof (a + 4) x) = true.
Proof.
  intros k w c s c' s1 x' LT a PCF XS.
  assert (SA: shift a + 4 = shift (a + 4)).
    subst a. rewrite shift_succ. reflexivity. lia. unfold cend, n. lia.
  destruct (pcdep (rv_decode w)) eqn:PD.
  2: { (* straight-line instruction *)
    destruct (straight_line (rv_decode w) a (shift a) PD) as [EQ NJ].
    rewrite pcf_straight in PCF by assumption.
    rewrite <- EQ in XS. exists x'. split. exact XS.
    destruct (exec_nojmp _ _ _ _ _ _ XS NJ) as [->|[i ->]].
      simpl. rewrite SA. split. reflexivity. now apply fallthru_good.
      split; reflexivity. }
  unfold pcf_inst in PCF.
  destruct (rv_decode w) eqn:D; try discriminate PD; try discriminate PCF;
  (* conditional branches *)
  try (simpl in XS |- *; apply andb_prop in PCF as [TG FT];
       unfold target_ok in TG; apply andb_prop in TG as [G EQ]; apply N.eqb_eq in EQ;
       apply (r5branch_back _ _ _ a) in XS as [[-> XS]|[-> XS]];
       [ eexists; split; [exact XS|]; simpl; rewrite SA; split; [reflexivity|]; now apply fallthru_good
       | eexists; split; [exact XS|]; simpl; rewrite EQ; split; [reflexivity|exact G] ]).
  (* jal *)
  - lazymatch type of D with _ = R5_Jal ?r _ => destruct r; try discriminate PCF end.
    unfold target_ok in PCF. apply andb_prop in PCF as [G EQ]. apply N.eqb_eq in EQ.
    apply (jal0_back _ _ a) in XS as [-> XS].
    eexists. split. exact XS. simpl. rewrite EQ. split. reflexivity. exact G.
Qed.

(* ---------------------------------------------------------------------- *)
(* Traces.                                                                 *)

(* Every exit in an old trace is at a visitable address. *)
Definition Good (t : trace) : Prop := Forall (fun xs => good_exit (fst xs) = true) t.

Lemma untr_tr : forall s0 t, Good t -> untr (tr s0 t) = t.
Proof.
  unfold untr, tr. intros s0 t G. rewrite removelast_last, map_map.
  induction G as [|[x s] t GX G IH]. reflexivity.
  cbn [map]. rewrite IH. f_equal. unfold unshift_entry, shift_entry.
  destruct x; cbn [fst snd unshift_exit shift_exit good_exit] in *.
    now rewrite unshift_shift. reflexivity.
Qed.

Lemma tr_cons : forall s0 xs t, tr s0 (xs :: t) = shift_entry xs :: tr s0 t.
Proof. reflexivity. Qed.

Lemma tr_long : forall s0 xs t, exists y l, tr s0 (xs :: t) = shift_entry xs :: y :: l.
Proof. intros. unfold tr. destruct t; cbn [map app]; eauto. Qed.

Lemma exits_tr : forall s0 t, t <> [] -> Good t -> P'.exits (tr s0 t) = P.exits t.
Proof.
  intros s0 [|xs t] NE G. contradiction.
  destruct (tr_long s0 xs t) as [y [l E]]. unfold P'.exits. rewrite E, <- E.
  now rewrite untr_tr.
Qed.

Lemma shift_invs_tr :
  forall invs s0 t, t <> [] -> Good t -> shift_invs invs (tr s0 t) = invs t.
Proof.
  intros invs s0 [|xs t] NE G. contradiction.
  destruct (tr_long s0 xs t) as [y [l E]]. unfold shift_invs. rewrite E, <- E.
  now rewrite untr_tr.
Qed.

(* Addresses that can be the source of a step: inside the code proper. *)
Definition open_exit (x : exit) : bool :=
  match x with
  | Addr a => (bi <=? a) && ((a - bi) mod 4 =? 0) && (a <? cend)
  | Raise _ => true
  end.

(* The shape of every old trace the theorem translates: all exits at visitable
   addresses, and all non-final states inside the code. *)
Definition Visited (t : trace) : Prop :=
  Good t /\ Forall (fun xs => open_exit (fst xs) = true) (tl t).

Lemma open_code : forall k, (k < length code)%nat -> open_exit (Addr (bi + 4 * N.of_nat k)) = true.
Proof.
  intros. unfold open_exit, cend, n.
  replace (bi + 4 * N.of_nat k - bi) with (N.of_nat k * 4) by lia. rewrite N.Div0.mod_mul.
  apply andb_true_intro. split. apply andb_true_intro. split.
  apply N.leb_le. lia. reflexivity. apply N.ltb_lt. lia.
Qed.

(* Relating an old invariant to a new one: both absent, or old implies new. *)
Definition option_impl (o o' : option Prop) : Prop :=
  match o, o' with
  | None, None => True
  | Some P, Some Q => P -> Q
  | _, _ => False
  end.

Lemma option_impl_true : forall o o', option_impl o o' -> true_inv o -> true_inv o'.
Proof. destruct o, o'; simpl; tauto. Qed.

Lemma option_impl_None : forall o', option_impl None o' -> o' = None.
Proof. destruct o'; simpl; tauto. Qed.

Lemma effinv_None_noexit :
  forall b p I xp t, effinv b p I xp t = None -> xp t = false.
Proof.
  unfold effinv, effinv'. intros. destruct (I t), b, (xp t); try discriminate; reflexivity.
Qed.

Section Simulation.
Variable HYP : Assumptions.
Variable invs Inew : trace -> option Prop.
Variable s0 : store.
Hypothesis COMPAT :
  forall t, t <> [] -> Visited t -> option_impl (invs t) (Inew (tr s0 t)).

Lemma effinv'_rel :
  forall t P Q, t <> [] -> Good t -> (P -> Q) ->
  option_impl (effinv' T.lifted_prog P.exits t P) (effinv' T'.lifted_prog P'.exits (tr s0 t) Q).
Proof.
  intros t P Q NE G PQ. unfold effinv'. rewrite exits_tr by assumption.
  destruct (P.exits t). exact PQ.
  destruct t as [|[x s] t]. contradiction.
  rewrite tr_cons. destruct x; simpl. exact I. exact PQ.
Qed.

Lemma effinv_rel :
  forall b t, t <> [] -> Visited t ->
  option_impl (effinv b T.lifted_prog invs P.exits t) (effinv b T'.lifted_prog Inew P'.exits (tr s0 t)).
Proof.
  intros b t NE V. specialize (COMPAT t NE V). unfold effinv.
  destruct (invs t), (Inew (tr s0 t)); simpl in COMPAT; try contradiction.
  - destruct b. exact COMPAT. apply effinv'_rel; try apply V; assumption.
  - apply effinv'_rel; try apply V; auto.
Qed.

(* The old program's next step from a non-exit, visitable address. *)
Lemma old_index :
  forall a s t, good_addr a = true -> P.exits ((Addr a, s) :: t) = false ->
  exists k, (k < length code)%nat /\ a = bi + 4 * N.of_nat k /\
    P.binary a = nth k code 0 /\
    P'.binary (shift a) = nth k code 0 /\
    pcf_inst a (nth k code 0) (Nat.eqb (S k) (length code)) = true.
Proof.
  intros a s t G X. destruct (good_index HYP a s t G X) as [k [LT ->]].
  exists k. repeat split; try assumption.
  - exact (code_ok_nth code bi (A_code HYP) k LT).
  - now apply binary'_code.
  - destruct (pcf_list_nth code bi (A_pcf HYP) k LT) as [M|M]. 2: exact M.
    rewrite (memb_exit HYP _ s t M) in X. discriminate.
Qed.

(* Core coinductive simulation: the old proof's "next invariant" property for an
   old trace gives the same property, for the translated invariants, on the
   translated trace. *)
Lemma sim :
  forall b t t', t' = tr s0 t -> t <> [] -> Visited t ->
  nextinv' T.lifted_prog invs P.exits b t ->
  nextinv' T'.lifted_prog Inew P'.exits b t'.
Proof.
  cofix CIH. intros b t t' EQt NE G NI. destruct NI as [b t TRU | b a s t sz q NOI IL STEP].
  - subst t'. apply NIHere'. eapply option_impl_true. apply effinv_rel; assumption. exact TRU.
  - assert (NOI' := effinv_rel b _ NE G). rewrite NOI in NOI'. apply option_impl_None in NOI'.
    apply effinv_None_noexit in NOI as X.
    assert (GA: good_addr a = true) by (destruct G as [G _]; inversion G; assumption).
    destruct (old_index a s t GA X) as [k [LT [EA [B [B' PCF]]]]].
    rewrite lifted_old, B in IL. injection IL as <- <-. subst a.
    subst t'. rewrite tr_cons in NOI' |- *. simpl shift_entry in NOI' |- *.
    eapply NIStep'.
      exact NOI'.
      rewrite lifted_new, B'. reflexivity.
    intros c1 s1 x1' XS'. cbn [snd] in XS'.
    destruct (step_back k (nth k code 0) _ _ _ _ _ LT PCF XS') as [x1 [XS [EX GE]]].
    apply (CIH true ((exitof (bi + 4 * N.of_nat k + 4) x1, reset_temps s s1)
                     :: (Addr (bi + 4 * N.of_nat k), s) :: t)).
      rewrite tr_cons. simpl shift_entry. rewrite EX. reflexivity.
      discriminate.
      split. constructor. exact GE. apply G.
        constructor. now apply open_code. apply G.
      exact (STEP _ _ _ XS).
Qed.

End Simulation.

Lemma reset_temps_same : forall s, reset_temps s s = s.
Proof.
  intro s. extensionality v. unfold reset_temps, reset_vars. now destruct (archtyps v).
Qed.

Lemma exec_prog_cons2 :
  forall p xs xs1 l, exec_prog p (xs :: xs1 :: l) <-> can_step p (xs, xs1) /\ exec_prog p (xs1 :: l).
Proof.
  intros. unfold exec_prog. cbn [stepsof combine tl]. split.
    intro H. inversion H. now split.
    intros [H1 H2]. now constructor.
Qed.

Lemma shift_bi : shift bi = bi' + 4.
Proof.
  assert (H := shift_code 0 ltac:(lia)). change (N.of_nat 0) with 0 in H.
  rewrite N.mul_0_r, !N.add_0_r in H. exact H.
Qed.

Lemma tr_entry : forall s0, tr s0 [(Addr bi, s0)] = [(Addr (bi' + 4), s0); (Addr bi', s0)].
Proof. intros. unfold tr, shift_entry, shift_exit. simpl. now rewrite shift_bi. Qed.

Lemma can_step_inv :
  forall p xs xs1, can_step p (xs, xs1) ->
  exists a s sz q c' s' x, xs1 = (Addr a, s) /\ p s a = Some (sz, q) /\
    exec_stmt archtyps s q c' s' x /\ xs = (exitof (a + sz) x, reset_temps s s').
Proof. intros. inversion H; subst. eauto 12. Qed.

Lemma nop_stmt : rv2il bi' (rv_decode nop_word) = Nop.
Proof. reflexivity. Qed.

Section Main.
Variable HYP : Assumptions.

(* Every execution of the new program from bi' is either the NOP alone, or the
   translation of an execution of the old program from bi. *)
Lemma decompose :
  forall l xs s0,
  exec_prog T'.lifted_prog (xs :: l) ->
  startof l xs = (Addr bi', s0) ->
  unterminated P'.exits l ->
  xs :: l = [(Addr bi', s0)] \/
  exists xo t0, xs :: l = tr s0 (xo :: t0) /\
    startof t0 xo = (Addr bi, s0) /\
    exec_prog T.lifted_prog (xo :: t0) /\
    unterminated P.exits t0 /\
    Visited (xo :: t0).
Proof.
  induction l as [|xs1 l IH]; intros xs s0 XP ST UT.
  - left. simpl in ST. now subst.
  - right. apply exec_prog_cons2 in XP as [CS XP].
    rewrite startof_cons in ST. inversion UT as [|? ? X1 UT']; subst.
    destruct (IH xs1 s0 XP ST UT') as [E | [xo [t0 [E [ST0 [XPo [UTo V]]]]]]].
    + (* the previous state was the NOP at bi' *)
      injection E as -> ->.
      destruct (can_step_inv _ _ _ CS) as [a [s [sz [q [c' [s' [x [EQ1 [LU [XS EQ2]]]]]]]]]].
      injection EQ1 as <- <-. subst xs.
      rewrite lifted_new, binary'_nop, nop_stmt in LU. injection LU as <- <-.
      assert (s' = s0 /\ x = None) as [-> ->] by (inversion XS; auto).
      rewrite reset_temps_same.
      exists (Addr bi, s0), []. repeat split.
      * symmetry. apply tr_entry.
      * apply Forall_nil.
      * constructor. apply (A_nil HYP).
      * constructor. cbn [fst good_exit]. apply (A_entry HYP). constructor.
      * constructor.
    + (* the previous state was the translation of an old state *)
      destruct xo as [xo so].
      assert (E1 := E). rewrite tr_cons in E1. injection E1 as E1 E2.
      destruct (can_step_inv _ _ _ CS) as [a [s [sz [q [c' [s' [x [EQ1 [LU [XS EQ2]]]]]]]]]].
      rewrite EQ1 in E1. subst xs.
      destruct xo as [ao|io]; cbn [shift_entry fst snd shift_exit] in E1; [|discriminate].
      injection E1 as EA ES. subst s.
      assert (X : P.exits ((Addr ao, so) :: t0) = false).
        rewrite <- (exits_tr s0) by (discriminate || apply V). rewrite <- E. exact X1.
      assert (GA : good_addr ao = true) by (destruct V as [V _]; inversion V; assumption).
      destruct (old_index HYP ao so t0 GA X) as [k [LT [EAo [B [B' PCF]]]]].
      subst a. rewrite lifted_new, B' in LU. injection LU as <- <-.
      subst ao.
      destruct (step_back k (nth k code 0) _ _ _ _ _ LT PCF XS) as [x1 [XSo [EX GE]]].
      exists (exitof (bi + 4 * N.of_nat k + 4) x1, reset_temps so s'),
             ((Addr (bi + 4 * N.of_nat k), so) :: t0).
      repeat split.
      * rewrite tr_cons, <- E. cbn [shift_entry fst snd]. now rewrite EX.
      * now rewrite startof_cons.
      * apply exec_prog_cons2. split; [|exact XPo].
        eapply CanStep. rewrite lifted_old, B. reflexivity. exact XSo.
      * constructor. exact X. exact UTo.
      * constructor. exact GE. apply V.
      * cbn [tl]. constructor. now apply open_code. apply V.
Qed.

(* Main theorem.  Any timing proof of the old program from bi (with precondition
   Pre on the starting store and invariants invs) yields a timing proof of the
   rewritten program from bi' with invariants Inew, provided that wherever an
   old trace has an invariant, the translated trace has one too, implied by it.
   The default choice Inew := shift_invs invs always qualifies (see
   nop_prepend_timing_default below). *)
Theorem nop_prepend_timing :
  forall (Pre : store -> Prop) (invs Inew : store -> trace -> option Prop)
    (COMPAT : forall s0, Pre s0 -> forall t, t <> [] -> Visited t ->
              option_impl (invs s0 t) (Inew s0 (tr s0 t)))
    (NOP : forall s0 s, Inew s0 [(Addr bi', s)] = None)
    (OLD : forall s0 t x' s', startof t (x', s') = (Addr bi, s0) -> Pre s0 ->
           satisfies_all T.lifted_prog (invs s0) P.exits ((x', s') :: t)),
  forall s0 t x' s', startof t (x', s') = (Addr bi', s0) -> Pre s0 ->
  satisfies_all T'.lifted_prog (Inew s0) P'.exits ((x', s') :: t).
Proof.
  intros Pre invs Inew COMPAT NOP OLD s0 t x' s' ENTRY PRE XP UT b.
  destruct (decompose t (x', s') s0 XP ENTRY UT) as [E | [xo [t0 [E [ST0 [XPo [UTo V]]]]]]];
    rewrite E.
  - (* only the NOP so far: step over it *)
    eapply NIStep'.
      unfold effinv. rewrite NOP. reflexivity.
      rewrite lifted_new, binary'_nop, nop_stmt. reflexivity.
    intros c1 s1 x1 XS. assert (s1 = s0 /\ x1 = None) as [-> ->] by (inversion XS; auto).
    rewrite reset_temps_same.
    assert (OLD1 := OLD s0 [] (Addr bi) s0 eq_refl PRE).
    apply (sim HYP (invs s0) (Inew s0) s0 (COMPAT s0 PRE) true [(Addr bi, s0)]).
    + symmetry. apply tr_entry.
    + discriminate.
    + split. constructor. apply (A_entry HYP). constructor. constructor.
    + apply OLD1. apply Forall_nil. constructor. apply (A_nil HYP).
  - destruct xo as [xo so].
    apply (sim HYP (invs s0) (Inew s0) s0 (COMPAT s0 PRE) b ((xo, so) :: t0)).
      reflexivity. discriminate. exact V.
      now apply (OLD s0 t0 xo so ST0 PRE).
Qed.

(* With the translated invariants, the side conditions hold automatically. *)
Corollary nop_prepend_timing_default :
  forall (Pre : store -> Prop) (invs : store -> trace -> option Prop)
    (OLD : forall s0 t x' s', startof t (x', s') = (Addr bi, s0) -> Pre s0 ->
           satisfies_all T.lifted_prog (invs s0) P.exits ((x', s') :: t)),
  forall s0 t x' s', startof t (x', s') = (Addr bi', s0) -> Pre s0 ->
  satisfies_all T'.lifted_prog (shift_invs (invs s0)) P'.exits ((x', s') :: t).
Proof.
  intros. eapply (nop_prepend_timing Pre invs (fun s0 => shift_invs (invs s0))); try eassumption.
  - intros. rewrite shift_invs_tr by (assumption || apply H3). destruct (invs s1 t0); simpl; auto.
  - reflexivity.
Qed.

(* ---------------------------------------------------------------------- *)
(* Cycle counts: the translated trace costs exactly one NOP more.           *)

Lemma time_shift :
  forall s k, (k < length code)%nat ->
  T'.time_of_addr s (shift (bi + 4 * N.of_nat k)) = T.time_of_addr s (bi + 4 * N.of_nat k).
Proof.
  intros. unfold T'.time_of_addr, T.time_of_addr.
  rewrite binary'_code, (code_ok_nth code bi (A_code HYP) k) by assumption. reflexivity.
Qed.

Lemma time_nop : forall s, T'.time_of_addr s bi' = cpu.taddi.
Proof. intros. unfold T'.time_of_addr. now rewrite binary'_nop. Qed.

Lemma open_index :
  forall a, open_exit (Addr a) = true -> exists k, (k < length code)%nat /\ a = bi + 4 * N.of_nat k.
Proof.
  unfold open_exit, cend, n. intros a G.
  apply andb_prop in G as [G LT]. apply andb_prop in G as [LE AL].
  apply N.leb_le in LE. apply N.eqb_eq in AL. apply N.ltb_lt in LT.
  pose proof (N.div_mod (a - bi) 4 ltac:(discriminate)) as DM. rewrite AL in DM.
  exists (N.to_nat ((a - bi) / 4)). rewrite N2Nat.id. split; [|lia].
  enough ((a - bi) / 4 < N.of_nat (length code)) by lia. lia.
Qed.

Theorem cycle_count_tr :
  forall s0 t, Forall (fun xs => open_exit (fst xs) = true) t ->
  A'.cycle_count_of_trace (tr s0 t) = A.cycle_count_of_trace t + cpu.taddi.
Proof.
  intros s0 t OP. unfold tr.
  rewrite (A'.cycle_count_of_trace_app (map shift_entry t) [(Addr bi', s0)] (Addr bi') s0),
    (A'.cycle_count_of_trace_single_addr bi' s0), time_nop. f_equal.
  induction OP as [|[x s] t OX OP IH]. reflexivity.
  change (map shift_entry ((x, s) :: t)) with ((shift_exit x, s) :: map shift_entry t).
  rewrite (A'.cycle_count_of_trace_cons (map shift_entry t) (shift_exit x) s),
    (A.cycle_count_of_trace_cons t x s), IH.
  f_equal. rewrite (A'.cycle_count_of_trace_single (shift_exit x) s), (A.cycle_count_of_trace_single x s).
  destruct x as [a|i]; cbn [shift_exit fst] in *.
    destruct (open_index a OX) as [k [LT ->]]. now apply time_shift.
    reflexivity.
Qed.

(* The form used inside invariants: the cycle count of the tail of a translated
   trace (everything but its newest state) is the old one plus one NOP. *)
Corollary cycle_count_tail :
  forall s0 xs t, Visited (xs :: t) ->
  A'.cycle_count_of_trace (tr s0 t) = A.cycle_count_of_trace t + cpu.taddi.
Proof. intros s0 xs t V. apply cycle_count_tr, V. Qed.

(* Every run of the rewritten program (past the NOP) is the translation of a run
   of the old program, recovered by untr, and costs exactly one NOP more:
   both for the steps taken so far (the tail) and, when the current state is
   inside the code, for the whole trace including it. *)
Theorem nop_prepend_cycles :
  forall s0 xs t,
  exec_prog T'.lifted_prog (xs :: t) ->
  startof t xs = (Addr bi', s0) ->
  unterminated P'.exits t ->
  t <> [] ->
  exists xo t0,
    untr (xs :: t) = xo :: t0 /\
    xs :: t = tr s0 (xo :: t0) /\
    startof t0 xo = (Addr bi, s0) /\
    exec_prog T.lifted_prog (xo :: t0) /\
    Visited (xo :: t0) /\
    A'.cycle_count_of_trace t = A.cycle_count_of_trace t0 + cpu.taddi /\
    (open_exit (fst xo) = true ->
     A'.cycle_count_of_trace (xs :: t) = A.cycle_count_of_trace (xo :: t0) + cpu.taddi).
Proof.
  intros s0 xs t XP ST UT NE.
  destruct (decompose t xs s0 XP ST UT) as [E | [xo [t0 [E [ST0 [XPo [UTo V]]]]]]].
    injection E as _ ->. contradiction.
  exists xo, t0. repeat split; try assumption; try apply V.
  - rewrite E. apply untr_tr. exact (proj1 V).
  - rewrite tr_cons in E. injection E as _ ->. apply (cycle_count_tail s0 xo t0 V).
  - intro OX. rewrite E. apply cycle_count_tr. constructor. exact OX. apply V.
Qed.

End Main.

End NopPrepend.
