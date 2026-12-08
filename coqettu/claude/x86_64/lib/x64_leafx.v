(* call_leaf_ni_x: call_leaf_ni whose continuation also learns that the
   callee's own run (entry to exit) is an execution of the callee's code p1
   alone.  With Picinae's noassign_prog_same this yields frame facts the
   callee's contract does not state, e.g. that a leaf which never writes DF
   preserves it.

   Model:   Written by Claude Opus 5.5 (claude-opus-5-5), an AI model by
            Anthropic, and machine-checked by Rocq. *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Require Import CoqEtTu.lib.x64_compose.
Open Scope N.

(* Before its exit, a callee whose invariants close off its code runs only in its code
   (the RESTRICT step of satisfies_all_pmono_ext, exported). *)
Lemma restrict_exec:
  forall p1 p2 Invs xp a1 s1 (PS: prog_subset p1 p2)
    (SUP: forall a s t, xp ((Addr a,s)::t) = false -> p1 s a = None -> Invs ((Addr a,s)::t) = None)
    (SA: forall xs' t', startof t' xs' = (Addr a1, s1) -> satisfies_all p1 Invs xp (xs'::t')),
  forall t' xs', startof t' xs' = (Addr a1, s1) ->
  exec_prog p2 (xs'::t') -> unterminated xp t' -> exec_prog p1 (xs'::t').
Proof.
  intros p1 p2 Invs xp a1 s1 PS SUP SA.
  induction t' as [|xs1 t' IH]; intros xs' START XP UT.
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
Qed.

Theorem call_leaf_ni_x:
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
             (XP1: exec_prog p1 ((Addr a',s')::t2))
             (PRE: true_inv (get_postcondition p (close_invs p1 Invs2) xp2 a' s' (t2++t1))),
           nextinv p Invs1 xp1 true ((Addr a',s')::t2++t1)),
  nextinv p Invs1 xp1 true ((Addr a1,s1)::t1).
Proof.
  unfold nextinv. intros. eapply call_leaf; try eassumption.
  intros a' s' t2 ENTRY XP2 UT PRE. apply POST; try assumption.
    exact (restrict_exec p1 p Invs2 xp2 a1 s1 PS SUP (fun xs t S => CALLEE t xs S) t2 (Addr a',s') ENTRY XP2 UT).
    rewrite app_comm_cons. apply exec_prog_app.
      eapply exec_prog_tail. eassumption.
      destruct t1. exact I. simpl. rewrite ENTRY. eapply exec_prog_final. eassumption.
      assumption.
Qed.
