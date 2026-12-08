From Stdlib Require Import NArith Lia.
Require Import Picinae_armv7.
Import ARM7Notations.
Open Scope N.

Definition search_element (base size i : N) : N := base ⊕ (i * size).

Definition search_prefix (same : N -> N -> Prop) (key base size i : N) : Prop :=
  forall j, j < i -> ~ same key (search_element base size j).

Lemma search_prefix_zero same key base size : search_prefix same key base size 0.
Proof. intros j HJ. lia. Qed.

Lemma search_prefix_succ same key base size i :
  search_prefix same key base size i ->
  ~ same key (search_element base size i) ->
  search_prefix same key base size (i+1).
Proof.
  intros P H j HJ. rewrite N.add_1_r in HJ.
  apply N.lt_succ_r, N.le_lteq in HJ. destruct HJ as [LT|EQ].
  - apply P, LT.
  - subst j. exact H.
Qed.

Lemma search_element_succ base size i :
  search_element base size i ⊕ size = search_element base size (i+1).
Proof.
  unfold search_element. psimpl. f_equal. nia.
Qed.

Lemma search_element_add base size i j :
  (size * j) ⊕ search_element base size i = search_element base size (i+j).
Proof.
  unfold search_element. psimpl. f_equal. nia.
Qed.
