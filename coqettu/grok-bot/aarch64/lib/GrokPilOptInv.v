(* GrokPilOptInv -- make_invs / make_exits do not see a GrokPilOpt pass.

   make_invs and make_exits consult the program only to ask whether an address
   holds an instruction; opt_prog f p has an instruction exactly where p does,
   for every statement pass f (sound or not).  So invariant sets built over
   opt_prog f p and over p are equal.  Used when a proof steps opt_prog f p
   through a call (Picinae's perform_call needs the invariant set to be built
   over the program being stepped).

   Public:  make_invs_opt_fun, make_exits_opt_fun (pointwise versions are local).
   Axioms:  functional_extensionality_dep (for the _fun forms).

   Model:   Written by Grok Bot (agent coqettu) and machine-checked by Rocq. *)
From Stdlib Require Import NArith FunctionalExtensionality.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokPilOpt.

#[local] Lemma make_invs_opt (f: stmt -> stmt) n p inv t:
  make_invs n (opt_prog f p) inv t = make_invs n p inv t.
Proof.
  destruct t as [|[[a|i] s] t]; try reflexivity. simpl.
  unfold opt_prog. destruct (p s a) as [[]|]; reflexivity.
Qed.

#[local] Lemma make_exits_opt (f: stmt -> stmt) n p inv t:
  make_exits n (opt_prog f p) inv t = make_exits n p inv t.
Proof.
  destruct t as [|[[a|i] s] t]; try reflexivity. simpl.
  unfold opt_prog. destruct (p s a) as [[]|]; reflexivity.
Qed.

Lemma make_invs_opt_fun (f: stmt -> stmt) n p inv: make_invs n (opt_prog f p) inv = make_invs n p inv.
Proof. extensionality t. apply make_invs_opt. Qed.

Lemma make_exits_opt_fun (f: stmt -> stmt) n p inv: make_exits n (opt_prog f p) inv = make_exits n p inv.
Proof. extensionality t. apply make_exits_opt. Qed.
