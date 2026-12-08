(* Original-index semantics for the upcoming lsearch/lfind machine proofs.
   Indices are invariants derived by executing the loop, never caller witnesses. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_array_search i386_array_callback.
From Stdlib Require Import NArith Lia.
Open Scope N.
Definition linear_scan order n k:=k<=n /\linear_prefix order k.
Definition linear_first_result order n base width value:=
 (value=0 /\linear_prefix order n) \/exists i,
 i<n /\linear_prefix order i /\order i=Eq /\value=array_element base width i.
Definition linear_insert_result order n base width value newcount:=
 (exists i,i<n /\linear_prefix order i /\order i=Eq /\value=array_element base width i /\newcount=n) \/
 (linear_prefix order n /\value=array_element base width n /\newcount=(n+1) mod 2^32).
Lemma linear_scan_initial:forall order n,linear_scan order n 0.
Proof. intros;split;[clear;lia|apply linear_prefix_initial]. Qed.
Lemma linear_scan_advance:forall order n k,linear_scan order n k ->k<n ->order k<>Eq ->linear_scan order n (k+1).
Proof. intros order n k [BOUND PREFIX] LT NO;split;[clear - LT;lia|apply linear_prefix_next;assumption]. Qed.
Lemma linear_first_hit:forall order n base width k,linear_scan order n k ->k<n ->order k=Eq ->
 linear_first_result order n base width (array_element base width k).
Proof. intros order n base width k [BOUND PREFIX] LT EQ;right;exists k;repeat split;assumption || reflexivity. Qed.
Lemma linear_first_exhausted:forall order n base width,linear_scan order n n ->linear_first_result order n base width 0.
Proof. intros order n base width [BOUND PREFIX];left;exact(conj eq_refl PREFIX). Qed.
Lemma linear_insert_hit:forall order n base width k,linear_scan order n k ->k<n ->order k=Eq ->
 linear_insert_result order n base width (array_element base width k) n.
Proof. intros order n base width k [BOUND PREFIX] LT EQ;left;exists k;repeat split;assumption || reflexivity. Qed.
Lemma linear_insert_exhausted:forall order n base width,linear_scan order n n ->
 linear_insert_result order n base width (array_element base width n) ((n+1) mod 2^32).
Proof. intros order n base width [BOUND PREFIX];right;repeat split;assumption || reflexivity. Qed.
Lemma linear_callback_nonzero:forall order value,comparison_word order value ->value<>0 ->order<>Eq.
Proof. intros order value CMP NZ EQ;subst order;unfold comparison_word in CMP;contradiction. Qed.
