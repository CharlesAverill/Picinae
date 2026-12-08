(* Concrete returning callback and no-call empty-array witnesses. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_array_callback array_callback_zero array_callback_empty lsearch_memory lfind_memory lfind_world lfind_program.
From Stdlib Require Import NArith.
Open Scope N.
Lemma lfind_callback_protected_refl:forall s0 m,lfind_callback_protected s0 m m.
Proof. intros;split;[intros;reflexivity|split;intros;reflexivity]. Qed.
Definition lfind_zero_body s0(PTR:linear_comparator s0=0x100000):lfind_body s0(fun _=>Eq).
Proof.
 unfold lfind_body;rewrite PTR;apply array_comparator_zero.
 - apply lfind_callback_protected_refl.
 - intro s;split;reflexivity.
Defined.
Definition lfind_empty_body s0 order(EMPTY:linear_count s0=0):lfind_body s0 order.
Proof. unfold lfind_body;rewrite EMPTY;apply array_comparator_empty. Defined.
