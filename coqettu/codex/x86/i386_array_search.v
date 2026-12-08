(* Original index semantics for binary and linear array searches.
   No caller supplies a stopping or matching index. *)
Require Import Picinae_i386.
From Stdlib Require Import NArith Lia.
Open Scope N.
Definition array_element base width i:=(base+width*i) mod 2^32.
Lemma array_element_offset:forall base width lo i,
 array_element (array_element base width lo) width i=array_element base width (lo+i).
Proof. intros;unfold array_element;rewrite mp2_add_l;f_equal;nia. Qed.
Lemma array_element_bound:forall base width i,array_element base width i<2^32.
Proof. intros;unfold array_element;apply N.mod_lt;discriminate. Qed.
Definition key_ordered (order:N->comparison) n:=forall i j,i<j ->j<n ->
 (order i=Lt ->order j=Lt) /\(order j=Gt ->order i=Gt).
Definition binary_range (order:N->comparison) n lo count:=
 lo+count<=n /\forall i,i<n ->(i<lo \/lo+count<=i) ->order i<>Eq.
Definition array_search_result order n base width value:=
 (value=0 /\forall i,i<n ->order i<>Eq) \/
 exists i,i<n /\order i=Eq /\value=array_element base width i.
Definition linear_prefix (order:N->comparison) k:=forall i,i<k ->order i<>Eq.
Lemma binary_range_initial:forall order n,binary_range order n 0 n.
Proof. intros;split;[clear;lia|intros i I OUT;destruct OUT;clear - I H;lia]. Qed.
Lemma binary_midpoint:forall count,0<count ->count/2<count.
Proof. intros count POS;apply N.div_lt_upper_bound;clear - POS;lia. Qed.
Lemma key_ordered_lt_after:forall order n pivot i,key_ordered order n ->pivot<=i ->i<n ->order pivot=Lt ->order i=Lt.
Proof.
 intros order n pivot i SORT LE I LESS;destruct (N.eq_dec pivot i) as [EQ|NE];[subst i;exact LESS|].
 apply (proj1 (SORT pivot i ltac:(clear - LE NE;lia) I));exact LESS.
Qed.
Lemma key_ordered_gt_before:forall order n pivot i,key_ordered order n ->i<=pivot ->pivot<n ->order pivot=Gt ->order i=Gt.
Proof.
 intros order n pivot i SORT LE P GREATER;destruct (N.eq_dec pivot i) as [EQ|NE];[subst i;exact GREATER|].
 apply (proj2 (SORT i pivot ltac:(clear - LE NE;lia) P));exact GREATER.
Qed.
Lemma binary_range_left:forall order n lo count,key_ordered order n ->binary_range order n lo count ->0<count ->
 order (lo+count/2)=Lt ->binary_range order n lo (count/2).
Proof.
 intros order n lo count SORT [BOUND EXCLUDED] POS CMP;pose proof (binary_midpoint count POS) as MID;split;[clear - BOUND MID;lia|].
 intros i I OUT;destruct (N.lt_ge_cases i (lo+count)) as [INSIDE|AFTER].
 - destruct OUT as [BEFORE|HIGH];[apply EXCLUDED;[exact I|left;exact BEFORE]|].
   pose proof (key_ordered_lt_after order n (lo+count/2) i SORT HIGH I CMP) as LESS;rewrite LESS;discriminate.
 - apply EXCLUDED;[exact I|right;exact AFTER].
Qed.
Lemma binary_range_right:forall order n lo count,key_ordered order n ->binary_range order n lo count ->0<count ->
 order (lo+count/2)=Gt ->binary_range order n (lo+count/2+1) (count-count/2-1).
Proof.
 intros order n lo count SORT [BOUND EXCLUDED] POS CMP;pose proof (binary_midpoint count POS) as MID.
 assert (END:lo+count/2+1+(count-count/2-1)=lo+count) by (clear - MID;lia).
 split;[rewrite END;exact BOUND|];intros i I OUT;destruct OUT as [LOW|HIGH].
 - destruct (N.lt_ge_cases i lo) as [BEFORE|INSIDE];[apply EXCLUDED;[exact I|left;exact BEFORE]|].
   pose proof (key_ordered_gt_before order n (lo+count/2) i SORT ltac:(clear - LOW;lia) ltac:(clear - BOUND MID;lia) CMP) as GREATER.
   rewrite GREATER;discriminate.
 - apply EXCLUDED;[exact I|right;rewrite <-END;exact HIGH].
Qed.
Lemma binary_range_empty:forall order n lo,binary_range order n lo 0 ->forall i,i<n ->order i<>Eq.
Proof. intros order n lo [BOUND EXCLUDED] i I;apply EXCLUDED;[exact I|destruct (N.lt_ge_cases i lo);[left|right];clear - H;lia]. Qed.
Lemma binary_range_hit:forall order n lo count base width,binary_range order n lo count ->0<count ->order (lo+count/2)=Eq ->
 array_search_result order n base width (array_element base width (lo+count/2)).
Proof.
 intros order n lo count base width [BOUND EXCLUDED] POS MATCH;right;exists (lo+count/2);split.
 - pose proof (binary_midpoint count POS) as MID;clear - BOUND MID;lia.
 - exact (conj MATCH eq_refl).
Qed.
Lemma linear_prefix_initial:forall order,linear_prefix order 0.
Proof. intros order i I;clear - I;lia. Qed.
Lemma linear_prefix_next:forall order k,linear_prefix order k ->order k<>Eq ->linear_prefix order (k+1).
Proof.
 intros order k PREFIX NO i I;destruct (N.lt_ge_cases i k) as [LT|GE];[apply PREFIX;exact LT|replace i with k by (clear - I GE;lia);exact NO].
Qed.
Lemma linear_hit_first:forall order k,linear_prefix order k ->order k=Eq ->forall j,j<k ->order j<>Eq.
Proof. intros;apply H;exact H1. Qed.
