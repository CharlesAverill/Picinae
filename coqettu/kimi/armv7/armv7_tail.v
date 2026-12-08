From Stdlib Require Import NArith FunctionalExtensionality.
Require Import Picinae_armv7.
Open Scope N.

Lemma can_step_direct_jmp :
  forall prog entry target s0 pred
         (IL : prog s0 entry = Some (4, Jmp (Word target 32)))
         (CS : can_step prog (pred, (Addr entry, s0))),
    pred = (Addr target, s0).
Proof.
  intros prog entry target s0 pred IL CS.
  inversion CS; subst.
  rewrite IL in LU. injection LU as SZ Q. subst sz q.
  inversion XS; subst. inversion E; subst.
  simpl. f_equal. extensionality v.
  unfold reset_temps, reset_vars. destruct (archtyps v); reflexivity.
Qed.

Lemma unterminated_app {A : Type} :
  forall (xp : list A -> bool) t1 t2,
    (forall xs t, xp (xs :: t) = xp (xs :: nil)) ->
    xp nil = false -> unterminated xp (t1 ++ t2) -> unterminated xp t1.
Proof.
  intros xp t1. induction t1 as [|x t1 IH]; intros t2 CX XNIL UT.
  - constructor. exact XNIL.
  - inversion UT as [|? ? Hhead Hall]; subst. constructor.
    + rewrite (CX x t1). rewrite (CX x (t1 ++ t2)) in Hhead. exact Hhead.
    + exact (IH t2 CX XNIL Hall).
Qed.

Theorem tail_jmp_correct :
  forall prog pjump entry target invs xp s0 t xs
         (EXT : prog_subset pjump prog)
         (JMP : forall s, pjump s entry = Some (4, Jmp (Word target 32)))
         (CI : forall xs t, invs (xs :: t) = invs (xs :: nil))
         (CX : forall xs t, xp (xs :: t) = xp (xs :: nil))
         (XNIL : xp nil = false)
         (WINV : invs ((Addr entry, s0) :: nil) = None)
         (WEXIT : xp ((Addr entry, s0) :: nil) = false)
         (ENTRY : startof t xs = (Addr entry, s0))
         (MDL : models arm7typctx s0)
         (BASE : forall t xs, startof t xs = (Addr target, s0) ->
                   satisfies_all prog invs xp (xs :: t)),
    satisfies_all prog invs xp (xs :: t).
Proof.
  intros prog pjump entry target invs xp s0 t xs
    EXT JMP CI CX XNIL WINV WEXIT ENTRY MDL BASE XP UT b.
  destruct (rev_destruct (xs :: t)) as [NIL | (prefix & last & EQ)];
    [discriminate|].
  assert (OST : ostartof (xs :: t) = Some (Addr entry, s0)).
  { rewrite ostartof_cons, ENTRY. reflexivity. }
  rewrite EQ, ostartof_niltail in OST. injection OST as LAST. subst last.
  destruct prefix as [|xbase tbase].
  - simpl in EQ. injection EQ as XS TS. subst xs t.
    assert (NI : nextinv prog invs xp b ((Addr entry, s0) :: nil)).
    { eapply NIStep.
      - unfold effinv, effexit. rewrite WINV, WEXIT.
        rewrite (EXT _ _ _ (JMP s0)). reflexivity.
      - apply EXT, JMP.
      - ISA_symbolic_interp. intro XP2.
        apply (nextinv_apptrace prog invs xp true
          ((Addr entry, s0) :: nil) nil (Addr target, s0)).
        + intros xs0 t0. etransitivity; [apply CX|symmetry; apply CX].
        + match goal with |- nextinv' _ ?f _ _ _ => replace f with invs end.
          * apply BASE; [reflexivity|apply exec_prog_none|constructor; exact XNIL].
          * extensionality tr. destruct tr; [reflexivity|].
          etransitivity; [apply CI|symmetry; apply CI].
    }
    apply NI, XP.
  - rewrite EQ in XP, UT |- *.
    apply exec_prog_split in XP. destruct XP as (XPold & CS & XPbase).
    unfold can_step_between in CS. simpl in CS.
    assert (IL : prog s0 entry = Some (4, Jmp (Word target 32)))
      by (apply EXT, JMP).
    pose proof (can_step_direct_jmp prog entry target s0
      (startof tbase xbase) IL CS) as PREDE.
    simpl in UT.
    apply (unterminated_app xp tbase ((Addr entry, s0) :: nil) CX XNIL) in UT.
    apply (nextinv_apptrace prog invs xp b
      ((Addr entry, s0) :: nil) tbase xbase).
    + intros xs0 t0. etransitivity; [apply CX|symmetry; apply CX].
    + match goal with |- nextinv' _ ?f _ _ _ => replace f with invs end.
      * apply BASE; assumption.
      * extensionality tr. destruct tr; [reflexivity|].
          etransitivity; [apply CI|symmetry; apply CI].
Qed.
