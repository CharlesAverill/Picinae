(* lk_compose: calling an independently proved function from a caller.

   Copied, unchanged except for this header, from coqettu/claude/x86_64/lib
   (x64_prog_subset.v, x64_compose.v: satisfies_all_pmono_ext, close_invs,
   call_leaf, call_leaf_ni, addr_cases, updateall2_lub; x64_callback.v:
   cb_subset, cb_welltyped), so that the lin_kernel proofs build against the
   Picinae tree alone.  Those files were written by Claude Opus 5.5
   (claude-opus-5-5) and machine-checked by Rocq.

   A caller proof states its contract for the union program
   updateall2 caller callee and uses call_leaf_ni at the CALL: the callee's
   own contract (proved for its code alone) is transported into the union and
   its postcondition, at the callee's RET, continues the caller's proof. *)

Require Import Picinae_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List FunctionalExtensionality.
Open Scope N.

(* The compiled Picinae_theory in this tree predates prog_subset (it states
   program inclusion as pf2sub, written ⊆2); this is the current source's
   definition, with the bridge to pf2sub. *)
Definition prog_subset {A B C:Type} (p1 p2: A -> B -> option C) : Prop :=
  forall s, p1 s ⊆ p2 s.

Lemma prog_subset_pf2sub {A B C}: forall (p1 p2: A -> B -> option C), prog_subset p1 p2 -> p1 ⊆2 p2.
Proof. intros p1 p2 H x y z E. exact (H x y z E). Qed.

Theorem prog_subset_refl {A B C}:
  forall (p: A -> B -> option C), prog_subset p p.
Proof. intros p s. apply pfsub_refl. Qed.

Theorem prog_subset_trans {A B C}:
  forall (p1 p2 p3: A -> B -> option C),
  prog_subset p1 p2 -> prog_subset p2 p3 -> prog_subset p1 p3.
Proof. intros p1 p2 p3 H12 H23 s. exact (pfsub_trans _ _ _ (H12 s) (H23 s)). Qed.

(* The base program is contained in any overlay of it (cf. subset_updateall). *)
Theorem prog_subset_updateall2 {A B C}:
  forall (f g: A -> B -> option C), prog_subset f (updateall2 g f).
Proof. intros f g s. apply subset_updateall. Qed.

(* Overlaying a program with one of its subsets changes nothing
   (cf. updateall_subset). *)
Theorem updateall2_prog_subset {A B C}:
  forall (f g: A -> B -> option C), prog_subset f g -> updateall2 g f = g.
Proof.
  intros f g SS. apply functional_extensionality. intro s.
  unfold updateall2. apply updateall_subset, SS.
Qed.

(* Overlays are monotone in the underlying program (cf. updateall_mono). *)
Theorem updateall2_prog_mono {A B C}:
  forall (f1 f2 g: A -> B -> option C), prog_subset f1 f2 ->
  prog_subset (updateall2 f1 g) (updateall2 f2 g).
Proof. intros f1 f2 g SS s. unfold updateall2. apply updateall_mono, SS. Qed.

(* Invs' agrees with Invs wherever the trace is at an exit or in p1's code
   (and at exceptions). *)
Definition invs_agree (p1:program) (Invs Invs':trace -> option Prop) (xp:trace -> bool) :=
  forall t, match t with
            | (Addr a,s)::_ => xp t = true \/ p1 s a <> None
            | _ => True end -> Invs' t = Invs t.

Theorem nextinv'_pmono_ext:
  forall p1 p2 Invs Invs' xp (PS: prog_subset p1 p2)
    (SUP: forall a s t, xp ((Addr a,s)::t) = false -> p1 s a = None ->
          Invs ((Addr a,s)::t) = None)
    (AG: invs_agree p1 Invs Invs' xp)
    b t (NI: nextinv' p1 Invs xp b t),
  nextinv' p2 Invs' xp b t.
Proof.
  intros p1 p2 Invs Invs' xp PS SUP AG. cofix IH. intros b t NI. inversion NI; subst.
  - apply NIHere'. unfold effinv, effexit in *.
    destruct t as [|[[a|i] s] t].
    + rewrite (AG nil I). exact TRU.
    + destruct (xp ((Addr a,s)::t)) eqn:EXIT.
      * rewrite (AG ((Addr a,s)::t)) by (left; exact EXIT). exact TRU.
      * destruct (p1 s a) as [insn|] eqn:IL.
        -- rewrite (AG ((Addr a,s)::t)) by (right; rewrite IL; discriminate).
           rewrite (PS _ _ _ IL). exact TRU.
        -- rewrite (SUP _ _ _ EXIT IL) in TRU. contradiction.
    + rewrite (AG ((Raise i,s)::t) I). exact TRU.
  - eapply NIStep'; [|apply PS; exact IL|].
    + unfold effinv, effexit in *. rewrite IL in NOI. rewrite (PS _ _ _ IL).
      rewrite AG by (right; rewrite IL; discriminate). exact NOI.
    + intros. apply IH. eapply STEP. eassumption.
Qed.

Theorem satisfies_all_pmono_ext:
  forall p1 p2 Invs Invs' xp xs t (PS: prog_subset p1 p2)
    (SUP: forall a s t, xp ((Addr a,s)::t) = false -> p1 s a = None ->
          Invs ((Addr a,s)::t) = None)
    (AG: invs_agree p1 Invs Invs' xp)
    (SA: forall xs' t', startof t' xs' = startof t xs ->
         satisfies_all p1 Invs xp (xs'::t')),
  satisfies_all p2 Invs' xp (xs::t).
Proof.
  intros p1 p2 Invs Invs' xp xs t PS SUP AG SA.
  assert (RESTRICT: forall t' xs', startof t' xs' = startof t xs ->
            exec_prog p2 (xs'::t') -> unterminated xp t' -> exec_prog p1 (xs'::t')).
  { induction t' as [|xs1 t' IH]; intros xs' START XP UT.
      apply exec_prog_none.
      rewrite startof_cons in START.
      assert (UT1: unterminated xp t') by (eapply unterminated_tl; exact UT).
      assert (XP1: exec_prog p1 (xs1::t')).
        apply IH; [exact START|eapply exec_prog_tail; exact XP|exact UT1].
      assert (NI: nextinv' p1 Invs xp false (xs1::t')) by (apply SA; assumption).
      assert (EXIT: xp (xs1::t') = false) by (inversion UT; assumption).
      assert (CS: can_step p2 (xs',xs1)) by (eapply exec_prog_final; exact XP).
      inversion CS; subst.
      inversion NI; subst.
        unfold effinv, effexit in TRU. rewrite EXIT in TRU.
        destruct (p1 s a) as [insn|] eqn:IL.
          destruct (Invs _); contradiction.
          rewrite (SUP _ _ _ EXIT IL) in TRU. contradiction.
        apply exec_prog_step. exact XP1.
        assert (LOOK := PS _ _ _ IL). rewrite LU in LOOK. inversion LOOK; subst.
        eapply CanStep; eassumption.
  }
  intros XP UT b. eapply nextinv'_pmono_ext; [exact PS|exact SUP|exact AG|].
  apply SA; [reflexivity|apply RESTRICT; [reflexivity|exact XP|exact UT]|exact UT].
Qed.

(* The callee's invariant set, closed off: False at every point outside the
   callee's code p1. *)
Definition close_invs (p1:program) (Invs:trace -> option Prop) (t:trace) : option Prop :=
  match t with
  | (Addr a,s)::_ => if p1 s a then Invs t else Some False
  | _ => Invs t
  end.

(* Call a leaf function whose contract (Invs2, xp2) was proved for its own code
   p1 (and hence, by satisfies_all_pmono_ext, for any larger program p).
   Side conditions: the caller has no invariant and no exit inside p1; the
   callee's invariants and exits depend only on the head of the trace, its
   exits are inside its code, and it has no invariant at exceptions. *)
Theorem call_leaf:
  forall p p1 Invs1 xp1 Invs2 xp2 a1 s1 t1
    (PS: prog_subset p1 p)
    (SUP: forall a s t, xp2 ((Addr a,s)::t) = false -> p1 s a = None ->
          Invs2 ((Addr a,s)::t) = None)
    (CALLEE: forall t xs', startof t xs' = (Addr a1, s1) ->
             satisfies_all p1 Invs2 xp2 (xs'::t))
    (CALLER: forall a s t, p1 s a <> None ->
             Invs1 ((Addr a,s)::t) = None /\ xp1 ((Addr a,s)::t) = false)
    (IH2: forall xs t, Invs2 (xs::t) = Invs2 (xs::nil))
    (XH2: forall xs t, xp2 (xs::t) = xp2 (xs::nil))
    (XC2: forall a s t, xp2 ((Addr a,s)::t) = true -> p1 s a <> None)
    (NIL2: Invs2 nil = None /\ xp2 nil = false)
    (RAISE2: forall i s t, Invs2 ((Raise i,s)::t) = None /\ xp2 ((Raise i,s)::t) = false)
    (POST: forall a' s' t2
             (ENTRY: startof t2 (Addr a', s') = (Addr a1, s1))
             (XP: exec_prog p ((Addr a',s')::t2))
             (UT: unterminated xp2 t2)
             (PRE: true_inv (get_postcondition p (close_invs p1 Invs2) xp2 a' s' (t2++t1))),
           nextinv' p Invs1 xp1 true ((Addr a',s')::t2++t1)),
  nextinv' p Invs1 xp1 true ((Addr a1,s1)::t1).
Proof.
  intros. eapply exec_subroutine; [|split; [|split]|exact POST].
  - intros t xs' START. eapply satisfies_all_pmono_ext; [exact PS|exact SUP| |].
    + intros [|[[a|i] s] t'] H; try reflexivity.
      unfold close_invs. destruct (p1 s a) eqn:IL. reflexivity.
      destruct H as [H|H]. apply XC2 in H. contradiction. contradiction.
    + intros xs'' t'' START'. apply CALLEE. rewrite START'. exact START.
  - intros [|[[a|i] s] t].
    + unfold close_invs. destruct NIL2 as [N1 N2]. simpl. rewrite N1, N2. split; [|reflexivity].
      destruct (Invs1 nil); destruct (xp1 nil); cbv [effinv_impl orb]; tauto.
    + unfold effinv, effexit, close_invs.
      destruct (p1 s a) as [insn|] eqn:IL.
      * destruct (CALLER a s t) as [I1 X1]. rewrite IL. discriminate.
        rewrite I1, X1, (PS _ _ _ IL).
        split. destruct (Invs2 ((Addr a,s)::t)); destruct (xp2 ((Addr a,s)::t)); cbv [effinv_impl orb]; tauto. reflexivity.
      * split. destruct (Invs1 ((Addr a,s)::t)); destruct (xp1 ((Addr a,s)::t)); destruct (p s a); cbv [effinv_impl orb]; tauto.
        destruct (p s a). reflexivity.
        destruct (xp2 ((Addr a,s)::t)) eqn:X. apply XC2 in X. contradiction. reflexivity.
    + unfold effinv, effexit, close_invs. destruct (RAISE2 i s t) as [R1 R2]. rewrite R1, R2.
      split; [|reflexivity]. destruct (Invs1 ((Raise i,s)::t)); destruct (xp1 ((Raise i,s)::t)); cbv [effinv_impl orb]; tauto.
  - intros [[a|i] s] t; unfold close_invs.
    + rewrite IH2. reflexivity.
    + apply IH2.
  - exact XH2.
Qed.

(* call_leaf for the exported nextinv (which carries the exec_prog premise),
   in the shape of Picinae's perform_call. *)
Theorem call_leaf_ni:
  forall p p1 Invs1 xp1 Invs2 xp2 a1 s1 t1
    (PS: prog_subset p1 p)
    (SUP: forall a s t, xp2 ((Addr a,s)::t) = false -> p1 s a = None ->
          Invs2 ((Addr a,s)::t) = None)
    (CALLEE: forall t xs', startof t xs' = (Addr a1, s1) ->
             satisfies_all p1 Invs2 xp2 (xs'::t))
    (CALLER: forall a s t, p1 s a <> None ->
             Invs1 ((Addr a,s)::t) = None /\ xp1 ((Addr a,s)::t) = false)
    (IH2: forall xs t, Invs2 (xs::t) = Invs2 (xs::nil))
    (XH2: forall xs t, xp2 (xs::t) = xp2 (xs::nil))
    (XC2: forall a s t, xp2 ((Addr a,s)::t) = true -> p1 s a <> None)
    (NIL2: Invs2 nil = None /\ xp2 nil = false)
    (RAISE2: forall i s t, Invs2 ((Raise i,s)::t) = None /\ xp2 ((Raise i,s)::t) = false)
    (POST: forall a' s' t2
             (ENTRY: startof t2 (Addr a', s') = (Addr a1, s1))
             (UT: unterminated xp2 t2)
             (PRE: true_inv (get_postcondition p (close_invs p1 Invs2) xp2 a' s' (t2++t1))),
           nextinv p Invs1 xp1 true ((Addr a',s')::t2++t1)),
  nextinv p Invs1 xp1 true ((Addr a1,s1)::t1).
Proof.
  unfold nextinv. intros. eapply call_leaf; try eassumption.
  intros. apply POST; try assumption. rewrite app_comm_cons. apply exec_prog_app.
    eapply exec_prog_tail. eassumption.
    destruct t1. exact I. simpl. rewrite ENTRY. eapply exec_prog_final. eassumption.
    assumption.
Qed.

(* Decide a match on a concrete address by walking the bits of a. *)
Ltac addr_cases H :=
  repeat first
  [ discriminate H
  | match type of H with context [match ?n with _ => _ end] => destruct n end ].

(* A union of two programs is contained in any program containing both. *)
Lemma updateall2_lub {A B C}:
  forall (f g h: A -> B -> option C), prog_subset f h -> prog_subset g h -> prog_subset (updateall2 f g) h.
Proof.
  intros f g h F G. rewrite <- (updateall2_prog_subset g h G). apply updateall2_prog_mono. exact F.
Qed.

Lemma cb_subset: forall (pc q:program), (forall s a, pc s a <> None -> q s a = None) -> prog_subset pc (updateall2 pc q).
Proof.
  intros pc q D s a insn H. unfold updateall2, updateall. rewrite D by (rewrite H; discriminate). exact H.
Qed.

Lemma cb_welltyped: forall (pc q:program), welltyped_prog x64typctx pc -> welltyped_prog x64typctx q ->
  welltyped_prog x64typctx (updateall2 pc q).
Proof.
  intros pc q W1 W2 s a. unfold updateall2, updateall. destruct (q s a) as [[sz x]|] eqn:Q.
  pose proof (W2 s a) as W. rewrite Q in W. exact W. apply W1.
Qed.


(* Frame facts for a callee contract (new here, not from coqettu).  If the callee's
   program never assigns any variable in V (prog_noassign, e.g. callee-saved registers,
   or V_MEM64 for a function that does not write memory), every one of its invariants
   may be strengthened with "each v in V still has its value from the entry store s0".
   A caller uses this to know, after call_leaf_ni, that its saved registers, its stack
   slots and the return address survived the call. *)
Definition frame_invs (V: list var) (s0:store) (Invs: trace -> option Prop) (t:trace) : option Prop :=
  match Invs t with
  | None => None
  | Some P => Some (P /\ match t with (_,s)::_ => forall v, In v V -> s v = s0 v | nil => True end)
  end.

Lemma ni_frame: forall p Invs xp V s0 (NA: forall v, In v V -> prog_noassign v p),
  forall b t, nextinv' p Invs xp b t ->
  (match t with (_,s)::_ => forall v, In v V -> s v = s0 v | nil => True end) ->
  nextinv' p (frame_invs V s0 Invs) xp b t.
Proof.
  intros p Invs xp V s0 NA. cofix IH. intros b t NI F. inversion NI; subst.
  - apply NIHere'. unfold effinv, frame_invs in *. destruct (Invs t).
    + destruct (orb b (effexit p xp t)); simpl in *; [exact (conj TRU F) | contradiction].
    + exact TRU.
  - eapply NIStep'; [|exact IL|].
    + unfold effinv, frame_invs in *. destruct (Invs ((Addr a,s)::t0)).
      * destruct (orb b (effexit p xp ((Addr a,s)::t0))); [discriminate|reflexivity].
      * exact NOI.
    + intros c1 s1 x1 XS. apply IH. exact (STEP _ _ _ XS).
      intros v IN. rewrite <- (F v IN).
      pose proof (NA v IN s a) as NAv. rewrite IL in NAv.
      pose proof (noassign_stmt_same v _ NAv _ _ _ _ _ XS) as E.
      inversion E. unfold reset_temps, reset_vars. destruct (archtyps v).
        symmetry. assumption.
        reflexivity.
Qed.

Theorem satisfies_all_frame:
  forall p Invs xp V a0 s0 (NA: forall v, In v V -> prog_noassign v p)
    (SA: forall t xs, startof t xs = (Addr a0, s0) -> satisfies_all p Invs xp (xs::t)),
  forall t xs, startof t xs = (Addr a0, s0) -> satisfies_all p (frame_invs V s0 Invs) xp (xs::t).
Proof.
  intros p Invs xp V a0 s0 NA SA t xs START XP UT b. apply ni_frame. exact NA.
  apply SA; assumption. destruct xs as [x s]. intros v IN.
  symmetry. exact (noassign_prog_same v p (NA v IN) t _ _ _ _ XP START).
Qed.
