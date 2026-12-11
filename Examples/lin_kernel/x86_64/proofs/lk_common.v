(* Shared lemmas and tactics for the Linux 6.18.67 x86_64 proofs in this directory.
   Model: written by Claude Opus 5.5 (claude-opus-5-5), an AI model by Anthropic,
   and machine-checked by Rocq. *)

Require Import Picinae_amd64.
From Stdlib Require Import NArith Lia.
Open Scope N.

(* Side condition of satisfies_all_pmono: at an address with no code in the function's
   own lift (and that is not an exit), its invariant set has no invariant.  The invariant
   sets here are matches on literal addresses, so destructing the address decides it.
   Use: intros a s t EXIT NOCODE. unfold <invs>. prove_pmono_sup. *)
Ltac prove_pmono_sup :=
  repeat first [ reflexivity
  | match goal with H: _ = false |- _ => discriminate H end
  | match goal with H: _ = None |- _ => discriminate H end
  | match goal with |- context [match ?n with _ => _ end] => destruct n end ].

(* Wrap a theorem about the lift alone into one about any program containing it.
   Goal: satisfies_all prog Invs Exit ((x',s')::t), with SUB: <lift> ⊆2 prog and
   ENTRY: startof t (x',s') = (Addr entry, s) in context; invs is the name of the
   invariant-set definition (unfolded to decide the side condition).  lift_thm is applied with
   eassumption to the remaining hypotheses. *)
Ltac lift_to_prog lift invs lift_thm :=
  eapply satisfies_all_pmono with (p1:=lift);
  [ assumption
  | let a := fresh "a" in let s := fresh "s" in let t := fresh "t" in
    let EXIT := fresh "EXIT" in let NOCODE := fresh "NOCODE" in
    intros a s t EXIT NOCODE; unfold invs; prove_pmono_sup
  | let x1 := fresh "x1" in let s1 := fresh "s1" in let t1 := fresh "t1" in
    let START := fresh "START" in
    intros [x1 s1] t1 START;
    match goal with E: startof _ _ = (Addr _, _) |- _ => rewrite E in START end;
    eapply lift_thm; eassumption ].

Lemma lor_shiftl_low: forall a b n, b < 2^n -> N.lor (N.shiftl a n) b = N.shiftl a n + b.
Proof.
  intros. apply lor_plus. apply N.bits_inj_0. intro i. rewrite N.land_spec.
  destruct (N.lt_ge_cases i n).
    rewrite N.shiftl_spec_low by assumption. reflexivity.
    rewrite <- (N.mod_small b (2^n)) by assumption.
    rewrite N.mod_pow2_bits_high by assumption. apply Bool.andb_false_r.
Qed.
