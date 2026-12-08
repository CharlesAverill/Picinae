(* Extensional transport of the original source for descending copies. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_reverse_copy.
From Stdlib Require Import NArith Lia.
Open Scope N.
Lemma reverse_copy_sources:forall a b q p n j seed,j<=n ->
 (forall i,i<n ->getmem 32 LittleE 1 a(q+i)=getmem 32 LittleE 1 b(q+i)) ->
 reverse_copy_bytes a q p n j seed=reverse_copy_bytes b q p n j seed.
Proof.
 intros a b q p n j;induction j using N.peano_ind;intros seed J SAME;[reflexivity|].
 replace(N.succ j)with(j+1)in * by(clear;lia);rewrite !reverse_copy_succ.
 rewrite IHj by(first[clear - J;lia|exact SAME]).
 rewrite SAME by(clear - J;lia);reflexivity.
Qed.
