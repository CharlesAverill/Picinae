(* Concrete returning and no-call witnesses for the search callback interface. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import bsearch_i386 i386_array_callback array_callback_zero array_callback_empty bsearch_memory bsearch_world bsearch_support.
From Stdlib Require Import NArith.
Open Scope N.
Definition bsearch_zero_body s0 (PTR:search_comparator s0=0x100000):bsearch_body s0 (fun _=>Eq).
Proof.
 unfold bsearch_body;rewrite PTR;apply array_comparator_zero.
 - apply bsearch_callback_protected_refl.
 - intro s;split;reflexivity.
Defined.
Definition bsearch_empty_body s0 order (EMPTY:search_count s0=0):bsearch_body s0 order.
Proof. unfold bsearch_body;rewrite EMPTY;apply array_comparator_empty. Defined.
