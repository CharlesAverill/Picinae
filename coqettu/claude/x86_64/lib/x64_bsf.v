(* The search loop of a lifted BSF (tools/lifter/pcode2coq_private.py emits Ghidra's p-code loop as
   Rep 64): when the source is nonzero it leaves the index of the lowest set bit. *)
Require Import Picinae_amd64.
From Stdlib Require Import NArith ZArith Lia FunctionalExtensionality.
Open Scope N.

(* j is the index of the lowest set bit of v *)
Definition lowbit (v j:N) := N.testbit v j = true /\ forall i, i < j -> N.testbit v i = false.

Lemma lowbit_lt: forall v j, v < 2^64 -> lowbit v j -> j < 64.
Proof.
  intros v j V [T _]. destruct (N.lt_ge_cases j 64) as [H|H]. exact H. exfalso.
  rewrite <- (N.mod_small v (2^64)), N.mod_pow2_bits_high in T by assumption. discriminate T.
Qed.

Definition bsf_body (R idx t1 t2 t3:var) : stmt :=
  Seq (Move t1 (BinOp OP_RSHIFT (Var R) (Var idx)))
  (Seq (Move t2 (BinOp OP_AND (Var t1) (Word 1 64)))
  (Seq (Move t3 (BinOp OP_NEQ (Var t2) (Word 0 64)))
  (If (Cast CAST_LOW 1 (Var t3)) Nop (Move idx (BinOp OP_PLUS (Var idx) (Word 1 64)))))).

Ltac inv H := inversion H; subst; clear H.

Lemma testbit_neq: forall a k,
  N.land (N.shiftr a k) 1 = if N.testbit a k then 1 else 0.
Proof.
  intros a k. change 1 with (N.ones 1) at 1. rewrite N.land_ones. change (2^1) with 2.
  rewrite <- N.bit0_mod, N.shiftr_spec, N.add_0_l by apply N.le_0_l. destruct (N.testbit a k); reflexivity.
Qed.

Section Bsf.
Variables (R idx t1 t2 t3:var).
Hypotheses (R1: R <> t1) (R2: R <> t2) (R3: R <> t3) (RI: R <> idx)
           (I1: idx <> t1) (I2: idx <> t2) (I3: idx <> t3) (T12: t1 <> t2) (T13: t1 <> t3) (T23: t2 <> t3).

Ltac upd := repeat first [rewrite update_updated in * | rewrite update_frame in * by congruence].

Lemma bsf_step: forall c s c' s' x,
  exec_stmt c s (bsf_body R idx t1 t2 t3) c' s' x -> c R = Some 64 -> c idx = Some 64 -> s idx < 2^64 - 1 ->
  x = None /\ c' R = Some 64 /\ c' idx = Some 64 /\
  (forall v, v <> idx -> v <> t1 -> v <> t2 -> v <> t3 -> s' v = s v) /\
  s' idx = if N.testbit (s R) (s idx) then s idx else s idx + 1.
Proof.
  intros c s c' s' x XS CR CI IB. unfold bsf_body in XS.
  inv XS; [inv XS0|]. inv XS1; inv XS0; [inv XS|]. inv XS1; inv XS2; [inv XS|].
  inv XS1. upd.
  repeat match goal with
  | H: eval_exp _ _ (BinOp _ _ _) _ _ |- _ => inv H
  | H: eval_exp _ _ (Var _) _ _ |- _ => inv H; upd
  | H: eval_exp _ _ (Word _ _) _ _ |- _ => inv H
  | H: Some _ = Some _ |- _ => inv H
  end.
  inv XS0.
  match goal with H: eval_exp _ _ (Cast _ _ _) _ _ |- _ => inv H end.
  match goal with H: eval_exp _ _ (Var _) _ _ |- _ => inv H end. upd.
  match goal with H: Some _ = Some _ |- _ => inv H end.
  cbn [eval_binop] in *. rewrite testbit_neq in *.
  destruct (N.testbit (s R) (s idx)) eqn:TB.
  - cbn in XS. inv XS. split. reflexivity. upd.
    split. exact CR. split. exact CI. split.
    + intros v V1 V2 V3 V4. rewrite !update_frame by congruence. reflexivity.
    + reflexivity.
  - cbn in XS. inv XS. inv E. inv E1. inv E2. upd.
    match goal with H: c idx = Some ?w |- _ => rewrite CI in H; try inv H end.
    split. reflexivity. split. exact CR. split. reflexivity. split.
    + intros v V1 V2 V3 V4. rewrite !update_frame by congruence. reflexivity.
    + cbn [eval_binop]. apply N.mod_small. lia.
Qed.

(* the whole loop, started at index s idx *)
Lemma bsf_loop: forall n c s c' s' x,
  exec_stmt c s (N.iter n (Seq (bsf_body R idx t1 t2 t3)) Nop) c' s' x ->
  c R = Some 64 -> c idx = Some 64 -> s idx + n < 2^64 - 1 ->
  x = None /\ c' R = Some 64 /\ c' idx = Some 64 /\
  (forall v, v <> idx -> v <> t1 -> v <> t2 -> v <> t3 -> s' v = s v) /\
  s idx <= s' idx /\ (forall i, s idx <= i < s' idx -> N.testbit (s R) i = false) /\
  (s' idx = s idx + n \/ N.testbit (s R) (s' idx) = true).
Proof.
  induction n as [|n IH] using N.peano_ind; intros c s c' s' x XS CR CI IB.
  - cbn in XS. inv XS. repeat split; try assumption. lia. intros; lia. left. lia.
  - rewrite N.iter_succ in XS. inv XS.
    + match goal with H: exec_stmt _ _ (bsf_body _ _ _ _ _) _ _ (Some _) |- _ => apply bsf_step in H; try assumption; try lia end.
      match goal with H: Some _ = None /\ _ |- _ => destruct H as [H _]; discriminate H end.
    + match goal with H: exec_stmt _ _ (bsf_body _ _ _ _ _) _ _ None |- _ =>
        apply bsf_step in H; [destruct H as (_ & CR2 & CI2 & FR & IX) | assumption | assumption | lia] end.
      assert (SR: s2 R = s R) by (apply FR; assumption).
      match goal with H: exec_stmt _ _ (N.iter _ _ _) _ _ _ |- _ =>
        apply IH in H; [destruct H as (X & CR3 & CI3 & FR3 & LE & ZS & EN) | assumption | assumption
                       | rewrite IX; destruct (N.testbit (s R) (s idx)); lia] end.
      rewrite SR in *. subst x.
      split. reflexivity. split. exact CR3. split. exact CI3.
      split. intros v V1 V2 V3 V4. rewrite FR3, FR by assumption. reflexivity.
      destruct (N.testbit (s R) (s idx)) eqn:TB; rewrite IX in *.
      * (* already at a set bit: the remaining iterations stay there *)
        assert (S: s' idx = s idx).
        { destruct (N.eq_dec (s' idx) (s idx)) as [E|NE]. exact E. exfalso.
          rewrite (ZS (s idx)) in TB by lia. discriminate TB. }
        split. lia. split. intros i I. lia. right. rewrite S. exact TB.
      * split. lia. split.
        -- intros i I. destruct (N.eq_dec i (s idx)) as [->|NE]. exact TB. apply ZS. lia.
        -- destruct EN as [EN|EN]. left. lia. right. exact EN.
Qed.

Theorem bsf_rep: forall c s c' s' x,
  exec_stmt c s (Rep (Word 64 64) (bsf_body R idx t1 t2 t3)) c' s' x ->
  c R = Some 64 -> c idx = Some 64 -> s idx = 0 -> s R <> 0 -> s R < 2^64 ->
  x = None /\ c' idx = Some 64 /\
  (forall v, v <> idx -> v <> t1 -> v <> t2 -> v <> t3 -> s' v = s v) /\ lowbit (s R) (s' idx).
Proof.
  intros c s c' s' x XS CR CI I0 NZ B. inv XS. inv E.
  match goal with H: exec_stmt _ _ (N.iter _ _ _) _ _ _ |- _ =>
    apply bsf_loop in H; [destruct H as (X & _ & CI' & FR & _ & ZS & EN) | assumption | assumption
                         | rewrite I0; reflexivity] end.
  rewrite I0 in *. split. exact X. split. exact CI'. split. exact FR.
  split.
  - destruct EN as [EN|EN]; [|exact EN]. exfalso. apply NZ. apply N.bits_inj. intro i. rewrite N.bits_0.
    destruct (N.lt_ge_cases i 64) as [L|L]. apply ZS. rewrite EN. lia.
    rewrite <- (N.mod_small (s R) (2^64)) by exact B. apply N.mod_pow2_bits_high, L.
  - intros i I. apply ZS. lia.
Qed.
End Bsf.

(* The lifted 64-bit BSF R,R with a nonzero source (after its zero test). *)
Theorem bsf_insn: forall R s1 c s2 y,
  exec_stmt (archtyps[V_TEMP 0x34480 := Some 64][V_TEMP 0x34580 := Some 1])
            (s1[V_TEMP 0x34480 := 0][R_ZF := 0][V_TEMP 0x34580 := 0])
            (Seq (Rep (Word 64 64) (bsf_body R (V_TEMP 0x34480) (V_TEMP 0x34600) (V_TEMP 0x34680) (V_TEMP 0x34700)))
                 (Move R (Var (V_TEMP 0x34480)))) c s2 y ->
  archtyps R = Some 64 -> s1 R <> 0 -> s1 R < 2^64 ->
  exists j, lowbit (s1 R) j /\ y = None /\ reset_temps s1 s2 = s1[R_ZF := 0][R := j].
Proof.
  intros R s1 c s2 y XS TR NZ B.
  assert (RT: forall n, R <> V_TEMP n) by (intros n E; subst R; vm_compute in TR; discriminate TR).
  assert (RZ: R <> R_ZF) by (intro E; subst R; vm_compute in TR; discriminate TR).
  assert (VN: forall a b, a <> b -> V_TEMP a <> V_TEMP b) by (intros a b N E; apply N; inversion E; reflexivity).
  assert (BR: forall c0 s0 c' s' x,
    exec_stmt c0 s0 (Rep (Word 64 64) (bsf_body R (V_TEMP 0x34480) (V_TEMP 0x34600) (V_TEMP 0x34680) (V_TEMP 0x34700))) c' s' x ->
    c0 R = Some 64 -> c0 (V_TEMP 0x34480) = Some 64 -> s0 (V_TEMP 0x34480) = 0 -> s0 R <> 0 -> s0 R < 2^64 ->
    x = None /\ c' (V_TEMP 0x34480) = Some 64 /\
    (forall v, v <> V_TEMP 0x34480 -> v <> V_TEMP 0x34600 -> v <> V_TEMP 0x34680 -> v <> V_TEMP 0x34700 -> s' v = s0 v) /\
    lowbit (s0 R) (s' (V_TEMP 0x34480))).
  { intros c0 s0 c' s' x. apply bsf_rep; first [apply RT | apply VN; discriminate]. }
  inversion XS; subst; clear XS;
    match goal with H: exec_stmt _ _ (Rep _ _) _ _ _ |- _ => apply BR in H; clear BR end;
    try (rewrite !update_frame by (first [apply RT | exact RZ | discriminate]); first [exact TR | exact NZ | exact B]);
    try (rewrite ?update_frame by discriminate; rewrite update_updated; reflexivity).
  - destruct XS0 as [X _]. discriminate X.
  - match goal with H: None = None /\ _ |- _ => destruct H as (_ & CI & FR & LB) end.
    rewrite !update_frame in LB by (first [apply RT | exact RZ | discriminate]).
    match goal with H: exec_stmt _ _ (Move _ _) _ _ _ |- _ => inv H end.
    match goal with H: eval_exp _ _ (Var _) _ _ |- _ => inv H end.
    match goal with H: lowbit _ ?j |- _ => exists j end. split. exact LB. split. reflexivity.
    extensionality v. unfold reset_temps, reset_vars.
    destruct (iseq v R) as [->|VR].
    { change X64Arch.archtyps with archtyps. rewrite TR, !update_updated. reflexivity. }
    destruct (archtyps v) eqn:TV.
    + assert (VT: forall n, v <> V_TEMP n) by (intros n E; subst v; vm_compute in TV; discriminate TV).
      rewrite update_frame by exact VR. rewrite FR by apply VT.
      destruct (iseq v R_ZF) as [->|VZ].
      * rewrite (update_frame (s1[R_ZF:=0])) by exact VR. rewrite update_frame by discriminate.
        rewrite !update_updated. reflexivity.
      * rewrite !update_frame by (first [apply VT | exact VZ | exact VR]). reflexivity.
    + rewrite update_frame by exact VR. rewrite update_frame. reflexivity.
      intro E. subst v. vm_compute in TV. discriminate TV.
Qed.
