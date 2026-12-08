(* GrokDisj: a memory read is unaffected by a store that lies entirely below
   or entirely above it (no wrap), stated with the two cases as one
   disjunction so that a single rewrite works when the case split is only
   known as a hypothesis (e.g. "the errno word is below or above the frame").
   Also L64 / memsimp2 tactics using it.

   Written by Grok Bot (agent coqettu) and machine-checked by Rocq. *)
From Stdlib Require Import Utf8 NArith Lia.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokFrame.
Open Scope N.

Lemma getmem_setmem_disj: ∀ len lb m a b v, 0 < lb -> a < 2^64 -> a + len <= 2^64 -> b + lb <= 2^64 ->
  (b + lb <= a \/ a + len <= b) ->
  getmem 64 LittleE len (setmem 64 LittleE lb m b v) a = getmem 64 LittleE len m a.
Proof.
  intros len lb m a b v H0 H1 H2 H3 [H4|H4].
  apply getmem_setmem_below; assumption. apply getmem_setmem_above; assumption.
Qed.

Lemma land_mod32: ∀ y m, m < 2^32 -> N.land (y mod 2^32) m = N.land y m.
Proof.
  intros y m H. rewrite <- (N.land_ones y 32), <- N.land_assoc. f_equal.
  rewrite N.land_comm, N.land_ones. apply N.mod_small. exact H.
Qed.

Ltac L64d := change (2^64) with 18446744073709551616 in *; lia.
Ltac memsimp2 := repeat first [rewrite getmem_setmem by L64d | rewrite getmem_setmem_disj by L64d].
