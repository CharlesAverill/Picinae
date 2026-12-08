(* GrokPilOpt -- certified Picinae IL (PIL) optimisation passes.

   GENERIC INTERFACE
   -----------------
   A statement pass is any Gallina function f : stmt -> stmt.  It is *sound* when
   every statement it produces has exactly the executions of its input:
     Class SoundStmtOpt (f: stmt -> stmt) : Prop :=
       sso_sound: forall q, stmt_equiv (f q) q
   where stmt_equiv q q' := forall c s c' s' x,
     exec_stmt c s q c' s' x <-> exec_stmt c s q' c' s' x   (same final context,
   store and exit, both directions).  opt_prog f p applies f to every
   instruction of the program p.  For every sound f:
   * exec_prog_opt:     exec_prog (opt_prog f p) t <-> exec_prog p t
                        (same traces, hence the same set of reachable states);
   * satisfies_all_opt: satisfies_all (opt_prog f p) I xp t <-> satisfies_all p I xp t
                        (a partial-correctness proof about the optimised program is
                        one about p and conversely).
   For every f, sound or not (they only ask where p has an instruction):
   * GrokPilOptInv.make_invs_opt_fun / make_exits_opt_fun.
   So a proof may step opt_prog f p while its theorem is stated about the unmodified
   lifted program; a pass adds nothing to the trusted base, it only has to be an
   instance of SoundStmtOpt.  Instances provided here:
   * opt_id (the identity) and opt_comp f g (fun q => f (g q), sound if f and g are;
     opt_prog_comp: opt_prog (opt_comp f g) p = opt_prog f (opt_prog g p) pointwise),
     so certified passes can be stacked;
   * orr_fuse, the ORR byte-move fusion below (instance orr_fuse_sound).
   Everything else in this file (bit lemmas, templates, merge/fuse soundness,
   the per-step lemmas behind satisfies_all_opt) is local.

   THE ORR FUSION PASS (orr_fuse)
   ------------------------------
   Ghidra's AArch64 sleigh spec lifts vector ORR (register, 16B/8B) to 16 (or 8)
   byte moves that update the destination in place:
     Rd := (zext(Rn[8i+7:8i] | Rm[8i+7:8i]) << 8i) | (Rd & ~(0xff << 8i))     i = 0..15
   Each move reads Rd twice, so symbolic execution of the instruction duplicates
   the Rd term 2^16 times.  orr_fuse rewrites every maximal run of such moves
   (same Rd, Rn, Rm; contiguous bit ranges lo..hi, in increasing order) into one
   move of the same shape over the whole range, e.g. for 16B:
     Rd := (zext(Rn[127:0] | Rm[127:0]) << 0) | (Rd & ~(2^128-1)).
   It is a plain Gallina function (`tmplq` recognises a move of that shape,
   `merge` joins two adjacent ones, `fuse` walks a Seq chain, `orr_fuse` a
   statement); nothing is hand-rewritten per address.  Rd may alias Rn and/or Rm:
   `merge` is proved correct for all aliasings.

   Axioms: generic theorems none; orr_fuse_sound funext_dep only.

   Model:   Written by Grok Bot (agent coqettu) and machine-checked by Rocq.
 *)
From Stdlib Require Import NArith Bool Lia List.
Require Import Picinae_armv8.
Open Scope N.

(* ---------- the generic interface ---------- *)
Definition stmt_equiv (q q': stmt) : Prop :=
  forall c s c' s' x, exec_stmt c s q c' s' x <-> exec_stmt c s q' c' s' x.

(* A statement pass that preserves the executions of every statement. *)
Class SoundStmtOpt (f: stmt -> stmt) : Prop :=
  sso_sound: forall q, stmt_equiv (f q) q.
(* Never guess a pass: resolution only runs once f is known. *)
#[export] Hint Mode SoundStmtOpt ! : typeclass_instances.

Definition opt_id (q: stmt) : stmt := q.
Definition opt_comp (f g: stmt -> stmt) (q: stmt) : stmt := f (g q).

#[export] Instance opt_id_sound: SoundStmtOpt opt_id.
Proof. intros q c s c' s' x. reflexivity. Qed.

#[export] Instance opt_comp_sound f g {SF: SoundStmtOpt f} {SG: SoundStmtOpt g}:
  SoundStmtOpt (opt_comp f g).
Proof.
  intros q c s c' s' x. unfold opt_comp. split; intro X.
  - apply (proj1 (SG q c s c' s' x)), (proj1 (SF (g q) c s c' s' x)), X.
  - apply (proj2 (SF (g q) c s c' s' x)), (proj2 (SG q c s c' s' x)), X.
Qed.


(* Create a W-bit mask to mask out bits [lo,hi1). *)
Definition msk (W lo hi1: N) := N.lxor (N.ones W) (N.shiftl (N.ones (hi1 - lo)) lo).
(* Replace [lo,hi1) of X with the logical-or of those bits from A and B (W-bit). *)
Definition tv (W lo hi1 X A B: N) :=
  N.lor ((N.shiftl (N.lor (xbits A lo hi1) (xbits B lo hi1)) lo) mod 2^W) (N.land X (msk W lo hi1)).

#[local] Lemma testbit_mod a n m: N.testbit (a mod 2^n) m = (m <? n) && N.testbit a m.
Proof. destruct (N.ltb_spec m n). now apply N.mod_pow2_bits_low. now apply N.mod_pow2_bits_high. Qed.

#[local] Lemma testbit_ones n m: N.testbit (N.ones n) m = (m <? n).
Proof. destruct (N.ltb_spec m n); [apply N.ones_spec_low|apply N.ones_spec_high]; lia. Qed.

#[local] Lemma testbit_shiftl a k j: N.testbit (N.shiftl a k) j = if k <=? j then N.testbit a (j - k) else false.
Proof. destruct (N.leb_spec k j). now apply N.shiftl_spec_high'. apply N.shiftl_spec_low; lia. Qed.

#[local] Lemma testbit_xbits n lo hi j: N.testbit (xbits n lo hi) j = (j <? hi - lo) && N.testbit n (j + lo).
Proof. unfold xbits. rewrite testbit_mod, N.shiftr_spec'. reflexivity. Qed.

Local Ltac bsplit := repeat match goal with
  | |- context [?a <? ?b] => destruct (N.ltb_spec a b)
  | |- context [?a <=? ?b] => destruct (N.leb_spec a b) end.

#[local] Lemma tv_bits W lo hi1 X A B j: lo <= hi1 -> hi1 <= W ->
  N.testbit (tv W lo hi1 X A B) j =
  if j <? W then (if (lo <=? j) && (j <? hi1) then N.testbit A j || N.testbit B j else N.testbit X j)
  else false.
Proof.
  intros LE LE2. unfold tv, msk.
  rewrite N.lor_spec, testbit_mod, N.land_spec, N.lxor_spec, testbit_ones, testbit_shiftl,
    testbit_shiftl, testbit_ones, N.lor_spec, !testbit_xbits.
  bsplit; simpl; try lia; rewrite ?N.sub_add by lia;
  try (replace (j - lo + lo) with j by lia); try reflexivity; try lia;
  repeat rewrite ?andb_true_r, ?andb_false_r, ?orb_false_r, ?orb_false_l; try reflexivity.
Qed.

#[local] Lemma tv_merge W lo m hi X A B A' B':
  lo <= m -> m <= hi -> hi <= W ->
  (forall j, m <= j < hi -> N.testbit A' j = N.testbit A j) ->
  (forall j, m <= j < hi -> N.testbit B' j = N.testbit B j) ->
  tv W m hi (tv W lo m X A B) A' B' = tv W lo hi X A B.
Proof.
  intros L1 L2 L3 HA HB. apply N.bits_inj; intro j. rewrite !tv_bits by lia.
  bsplit; simpl; try reflexivity; try lia;
  rewrite ?tv_bits by lia; bsplit; simpl; try reflexivity; try lia;
  rewrite HA, HB by lia; reflexivity.
Qed.

(* ---------- templates ---------- *)
Definition tmpl (W:N) (d a b: var) (lo hi: N) : stmt :=
  Move d (BinOp OP_OR
    (BinOp OP_LSHIFT (Cast CAST_UNSIGNED W (BinOp OP_OR (Extract hi lo (Var a)) (Extract hi lo (Var b)))) (Word lo W))
    (BinOp OP_AND (Var d) (Word (msk W lo (N.succ hi)) W))).

Definition tmplq (q: stmt) : option (N * var * var * var * N * N) :=
  match q with
  | Move d (BinOp OP_OR
      (BinOp OP_LSHIFT (Cast CAST_UNSIGNED W (BinOp OP_OR (Extract hi lo (Var a)) (Extract hi' lo' (Var b)))) (Word sh W2))
      (BinOp OP_AND (Var d') (Word m W3))) =>
      if vareqb d d' && (W2 =? W) && (W3 =? W) && (hi' =? hi) && (lo' =? lo) && (sh =? lo)
         && (lo <=? hi) && (hi <? W) && (m =? msk W lo (N.succ hi))
      then Some (W,d,a,b,lo,hi) else None
  | _ => None
  end.

#[local] Lemma vareqb_true v1 v2: vareqb v1 v2 = true -> v1 = v2.
Proof. unfold vareqb. destruct (vareq v1 v2); congruence. Qed.

#[local] Lemma tmplq_sound q W d a b lo hi:
  tmplq q = Some (W,d,a,b,lo,hi) -> q = tmpl W d a b lo hi /\ lo <= hi /\ hi < W.
Proof.
  unfold tmplq. intro H.
  repeat match type of H with context [match ?x with _ => _ end] => destruct x eqn:?; try discriminate end.
  inversion H; subst; clear H.
  repeat match goal with E: _ && _ = true |- _ => apply andb_prop in E; destruct E end.
  repeat match goal with
  | E: vareqb _ _ = true |- _ => apply vareqb_true in E
  | E: (_ =? _) = true |- _ => apply N.eqb_eq in E
  | E: (_ <=? _) = true |- _ => apply N.leb_le in E
  | E: (_ <? _) = true |- _ => apply N.ltb_lt in E end.
  subst. split; [reflexivity|lia].
Qed.

#[local] Lemma eval_exp_eq c s e n w n' w': eval_exp c s e n w -> n = n' -> w = w' -> eval_exp c s e n' w'.
Proof. intros; subst; assumption. Qed.

Local Ltac inv_evals := repeat match goal with H: eval_exp _ _ _ _ _ |- _ => inversion H; subst; clear H end.

#[local] Lemma tmpl_exec W d a b lo hi c s c' s' x: lo <= hi -> hi < W ->
  exec_stmt c s (tmpl W d a b lo hi) c' s' x <->
  (x = None /\ c d = Some W /\ (exists wa, c a = Some wa) /\ (exists wb, c b = Some wb) /\
   c' = update c d (Some W) /\ s' = update s d (tv W lo (N.succ hi) (s d) (s a) (s b))).
Proof.
  intros L1 L2. split.
  - intro XS. inversion XS; subst; clear XS. inv_evals.
    repeat split; eauto.
  - intros (-> & Hd & [wa Ha] & [wb Hb] & -> & ->).
    eapply (XMove c s d _ _ W).
    eapply eval_exp_eq; [| reflexivity | reflexivity].
    exact (EBinOp _ _ OP_OR _ _ _ _ W
      (EBinOp _ _ OP_LSHIFT _ _ _ _ W
        (ECast _ _ CAST_UNSIGNED _ W _ _
          (EBinOp _ _ OP_OR _ _ _ _ _ (EExtract _ _ _ _ _ _ _ (EVar _ _ a wa Ha)) (EExtract _ _ _ _ _ _ _ (EVar _ _ b wb Hb))))
        (EWord _ _ lo W))
      (EBinOp _ _ OP_AND _ _ _ _ W (EVar _ _ d W Hd) (EWord _ _ _ W))).
Qed.

(* ---------- merging two adjacent templates ---------- *)
Definition merge (q1 q2: stmt) : option stmt :=
  match tmplq q1, tmplq q2 with
  | Some (W,d,a,b,lo,hi), Some (W',d',a',b',lo',hi') =>
      if (W' =? W) && vareqb d' d && vareqb a' a && vareqb b' b && (lo' =? N.succ hi)
      then Some (tmpl W d a b lo hi') else None
  | _, _ => None
  end.

#[local] Lemma merge_val W d a b lo hi hi' (s: store): lo <= hi -> N.succ hi <= hi' -> hi' < W ->
  let v1 := tv W lo (N.succ hi) (s d) (s a) (s b) in
  let s2 := update s d v1 in
  update s2 d (tv W (N.succ hi) (N.succ hi') (s2 d) (s2 a) (s2 b)) =
  update s d (tv W lo (N.succ hi') (s d) (s a) (s b)).
Proof.
  intros L1 L2 L3 v1 s2. subst s2. rewrite update_cancel, update_updated. f_equal.
  apply tv_merge; try lia.
  - intros j J. destruct (vareq a d) as [->|NE].
    + subst v1. rewrite update_updated, tv_bits by lia. bsplit; simpl; try reflexivity; lia.
    + rewrite update_frame by exact NE. reflexivity.
  - intros j J. destruct (vareq b d) as [->|NE].
    + subst v1. rewrite update_updated, tv_bits by lia. bsplit; simpl; try reflexivity; lia.
    + rewrite update_frame by exact NE. reflexivity.
Qed.

#[local] Lemma merge_sound q1 q2 m: merge q1 q2 = Some m ->
  forall c s c' s' x, exec_stmt c s (Seq q1 q2) c' s' x <-> exec_stmt c s m c' s' x.
Proof.
  unfold merge. intro H.
  destruct (tmplq q1) as [[[[[[W d] a] b] lo] hi]|] eqn:T1; [|discriminate].
  destruct (tmplq q2) as [[[[[[W' d'] a'] b'] lo'] hi']|] eqn:T2; [|discriminate].
  destruct (_ && _) eqn:E; [|discriminate]. inversion H; subst m; clear H.
  repeat match goal with E: _ && _ = true |- _ => apply andb_prop in E; destruct E end.
  repeat match goal with
  | E: vareqb _ _ = true |- _ => apply vareqb_true in E
  | E: (_ =? _) = true |- _ => apply N.eqb_eq in E end. subst.
  apply tmplq_sound in T1. destruct T1 as [-> [L1 L2]].
  apply tmplq_sound in T2. destruct T2 as [-> [L3 L4]].
  intros c s c' s' x. rewrite tmpl_exec by lia. split.
  - intro XS. inversion XS; subst; clear XS.
    + match goal with H: exec_stmt _ _ (tmpl _ _ _ _ _ _) _ _ _ |- _ =>
        apply tmpl_exec in H; [destruct H; discriminate|lia|lia] end.
    + match goal with H: exec_stmt _ _ (tmpl _ _ _ _ lo _) _ _ _ |- _ =>
        apply tmpl_exec in H; [destruct H as (_ & Hd & Ha & Hb & -> & ->)|lia|lia] end.
      match goal with H: exec_stmt _ _ (tmpl _ _ _ _ (N.succ hi) _) _ _ _ |- _ =>
        apply tmpl_exec in H; [destruct H as (-> & _ & _ & _ & -> & ->)|lia|lia] end.
      repeat split; auto. apply update_cancel. apply merge_val; lia.
  - intros (-> & Hd & [wa Ha] & [wb Hb] & -> & ->).
    eapply XSeq2; apply tmpl_exec; try lia.
    + repeat split; eauto.
    + repeat split.
      * apply update_updated.
      * unfold update. destruct (iseq a d); eauto.
      * unfold update. destruct (iseq b d); eauto.
      * symmetry. apply update_cancel.
      * symmetry. apply merge_val; lia.
Qed.

(* ---------- statement-level pass ---------- *)
#[local] Lemma seq_assoc a b r c s c' s' x:
  exec_stmt c s (Seq (Seq a b) r) c' s' x <-> exec_stmt c s (Seq a (Seq b r)) c' s' x.
Proof.
  split; intro XS;
  repeat match goal with H: exec_stmt _ _ (Seq _ _) _ _ _ |- _ => inversion H; subst; clear H end;
  eauto 6 using XSeq1, XSeq2.
Qed.

#[local] Lemma seq_cong a a' b b'
  (HA: forall c s c' s' x, exec_stmt c s a c' s' x <-> exec_stmt c s a' c' s' x)
  (HB: forall c s c' s' x, exec_stmt c s b c' s' x <-> exec_stmt c s b' c' s' x):
  forall c s c' s' x, exec_stmt c s (Seq a b) c' s' x <-> exec_stmt c s (Seq a' b') c' s' x.
Proof.
  intros. split; intro XS; inversion XS; subst; clear XS.
  - apply XSeq1. now apply HA.
  - eapply XSeq2. apply HA; eassumption. apply HB; eassumption.
  - apply XSeq1. now apply HA.
  - eapply XSeq2. apply HA; eassumption. apply HB; eassumption.
Qed.

(* ---------- the ORR fusion pass ---------- *)
Fixpoint fuse (acc q: stmt) : stmt :=
  match q with
  | Seq q1 q2 => match merge acc q1 with Some m => fuse m q2 | None => Seq acc (fuse q1 q2) end
  | _ => match merge acc q with Some m => m | None => Seq acc q end
  end.

#[local] Lemma fuse_sound q: forall acc c s c' s' x,
  exec_stmt c s (fuse acc q) c' s' x <-> exec_stmt c s (Seq acc q) c' s' x.
Proof.
  induction q; intros acc; simpl fuse;
    try (destruct (merge acc _) eqn:M; [intros; symmetry; now apply merge_sound | intros; reflexivity]).
  destruct (merge acc q1) eqn:M; intros c0 s0 c1 s1 x0.
  - rewrite IHq2. rewrite <- seq_assoc. apply seq_cong; [|reflexivity].
    intros. symmetry. now apply merge_sound.
  - apply seq_cong; [reflexivity|]. intros. apply IHq2.
Qed.

Fixpoint orr_fuse (q: stmt) : stmt :=
  match q with
  | Seq q1 q2 => fuse q1 q2
  | If e q1 q2 => If e (orr_fuse q1) (orr_fuse q2)
  | _ => q
  end.

#[export] Instance orr_fuse_sound: SoundStmtOpt orr_fuse.
Proof.
  intro q. unfold stmt_equiv. induction q; intros; simpl orr_fuse; try reflexivity.
  - apply fuse_sound.
  - split; intro XS; inversion XS; subst; clear XS; eapply XIf; try eassumption;
      destruct b; first [apply IHq1 | apply IHq2]; assumption.
Qed.

(* ---------- program-level pass, generic in the statement pass ---------- *)
Definition opt_prog (f: stmt -> stmt) (p: program) : program := fun s a =>
  match p s a with Some (sz, q) => Some (sz, f q) | None => None end.

Lemma opt_prog_comp f g p s a: opt_prog (opt_comp f g) p s a = opt_prog f (opt_prog g p) s a.
Proof. unfold opt_prog, opt_comp. destruct (p s a) as [[]|]; reflexivity. Qed.

Print exp.
(* e is constant in the type context ctyps of constant vars. *)
Inductive const_exp (ctyps:var -> option N) : exp -> Prop :=
  | KVar v w (K: ctyps v = Some w) : const_exp ctyps (Var v)
  | KWord n w : const_exp ctyps (Word n w)
  | KLoad e w e1 e2 (Ke1: const_exp ctyps e1) (Ke2: const_exp ctyps e2) : const_exp ctyps (Load e1 e2 e w)
  | KStore e w e1 e2 e3 (Ke1: const_exp ctyps e1) (Ke2: const_exp ctyps e2) (Ke3: const_exp ctyps e3) : const_exp ctyps (Store e1 e2 e3 e w)
  | KBinOp bop e1 e2 (Ke1: const_exp ctyps e1) (Ke2: const_exp ctyps e2) : const_exp ctyps (BinOp bop e1 e2)
  | KUnOp uop e1 (Ke1: const_exp ctyps e1) : const_exp ctyps (UnOp uop e1)
  | KCast ct w e1 (Ke1: const_exp ctyps e1) : const_exp ctyps (Cast ct w e1)
  | KLet1 v e1 e2 (Ke2: const_exp ctyps e2) : const_exp ctyps (Let v e1 e2).
  | KLet2 v e1 e2 (Ke1: const_exp ctyps e1) (T1:hastyp_exp ctyps  ) (Ke2: const_exp (update ctyps v (Some w)) e2) : const_exp ctyps (Let v e1 e2).
  | Let : ARM8Arch.var -> exp -> exp -> exp
  | Unknown : bitwidth -> exp
  | Ite : exp -> exp -> exp -> exp
  | Extract : N -> N -> exp -> exp
  | Concat : exp -> exp -> exp.

Section Generic.
Context (f: stmt -> stmt) {SF: SoundStmtOpt f}.

#[local] Lemma can_step_opt p st: can_step (opt_prog f p) st <-> can_step p st.
Proof.
  split; intro CS; inversion CS; subst; clear CS.
  - unfold opt_prog in LU. destruct (p s a) as [[sz0 q0]|] eqn:P; inversion LU; subst.
    econstructor. exact P. apply (SF _). exact XS.
  - econstructor. unfold opt_prog. rewrite LU. reflexivity. apply (SF _). exact XS.
Qed.

(* The optimized program has exactly the same traces (hence reachable states). *)
Theorem exec_prog_opt p t: exec_prog (opt_prog f p) t <-> exec_prog p t.
Proof.
  unfold exec_prog. split; apply List.Forall_impl; intros; apply can_step_opt; assumption.
Qed.

#[local] Lemma effinv_opt b p I xp t: effinv b (opt_prog f p) I xp t = effinv b p I xp t.
Proof.
  unfold effinv, effexit. destruct t as [|[[a|i] s] t]; try reflexivity.
  unfold opt_prog. destruct (p s a) as [[]|]; reflexivity.
Qed.

#[local] Lemma nextinv'_opt_orig p I xp: forall b t, nextinv' (opt_prog f p) I xp b t -> nextinv' p I xp b t.
Proof.
  cofix IH. intros b t NI. inversion NI; subst.
  - apply NIHere'. rewrite <- effinv_opt. exact TRU.
  - unfold opt_prog in IL. destruct (p s a) as [[sz0 q0]|] eqn:P; inversion IL; subst.
    eapply NIStep'; [rewrite <- effinv_opt; exact NOI | exact P |].
    intros. apply IH. eapply STEP. apply (SF _). exact XS.
Qed.

#[local] Lemma nextinv'_orig_opt p I xp: forall b t, nextinv' p I xp b t -> nextinv' (opt_prog f p) I xp b t.
Proof.
  cofix IH. intros b t NI. inversion NI; subst.
  - apply NIHere'. rewrite effinv_opt. exact TRU.
  - eapply NIStep'; [rewrite effinv_opt; exact NOI | unfold opt_prog; rewrite IL; reflexivity |].
    intros. apply IH. eapply STEP. apply (SF _). exact XS.
Qed.

(* Partial correctness transfers both ways between p and opt_prog f p. *)
Theorem satisfies_all_opt p I xp t: satisfies_all (opt_prog f p) I xp t <-> satisfies_all p I xp t.
Proof.
  unfold satisfies_all. split; intros SA XP UT b.
  - apply nextinv'_opt_orig, SA; [apply exec_prog_opt|]; assumption.
  - apply nextinv'_orig_opt, SA; [apply exec_prog_opt|]; assumption.
Qed.
End Generic.


