(* Execution-derived alignment prefix and word/tail decomposition. *)
Require Import Picinae_i386.
From Stdlib Require Import NArith Lia Bool.
Open Scope N.
Definition memory_copy_prefix_count p n:=if n<?4 then 0 else (4-p mod 4) mod 4.
Lemma memory_copy_prefix_bound:forall p n,memory_copy_prefix_count p n<4.
Proof. intros;unfold memory_copy_prefix_count;destruct (n<?4);[clear;lia|apply N.mod_lt;discriminate]. Qed.
Lemma memory_copy_prefix_fits:forall p n,memory_copy_prefix_count p n<=n.
Proof.
 intros p n;unfold memory_copy_prefix_count;destruct (n<?4) eqn:S;[clear;lia|].
 apply N.ltb_ge in S;pose proof (N.mod_lt (4-p mod 4) 4 ltac:(discriminate));lia.
Qed.
Lemma memory_copy_prefix_short:forall p n,n<4 ->memory_copy_prefix_count p n=0.
Proof. intros;unfold memory_copy_prefix_count;rewrite (proj2 (N.ltb_lt n 4) H);reflexivity. Qed.
Lemma memory_copy_prefix_aligned:forall p n,p mod 4=0 ->memory_copy_prefix_count p n=0.
Proof. intros p n A;unfold memory_copy_prefix_count;rewrite A;destruct (n<?4);reflexivity. Qed.
Lemma memory_copy_prefix_alignment:forall p n k,4<=n ->k<=memory_copy_prefix_count p n ->
 ((p+k) mod 4=0 <->k=memory_copy_prefix_count p n).
Proof.
 intros p n k N K;assert (S:(n<?4)=false) by (apply N.ltb_ge;exact N).
 unfold memory_copy_prefix_count in *;rewrite S in *.
 pose proof (N.mod_lt p 4 ltac:(discriminate)) as R.
 pose proof (N.mod_lt (4-p mod 4) 4 ltac:(discriminate)) as D.
 rewrite N.add_mod,(N.mod_small k 4) by (first[discriminate|lia]).
 destruct (N.eq_dec (p mod 4) 0) as [ZERO|NZ].
 - rewrite ZERO in *;cbn in *;assert (k=0) by lia;subst k;reflexivity.
 - assert (MOD:(4-p mod 4) mod 4=4-p mod 4) by (apply N.mod_small;lia).
   rewrite MOD in *;split.
   + intro A;destruct (N.lt_ge_cases (p mod 4+k) 4) as [SMALL|LARGE].
     * rewrite (N.mod_small _ _ SMALL) in A;lia.
     * lia.
   + intro A;rewrite A;replace (p mod 4+(4-p mod 4)) with 4 by lia;reflexivity.
Qed.
Lemma memory_copy_four_parts:forall n prefix,prefix<=n ->
 prefix+4*((n-prefix)/4)+(n-prefix) mod 4=n /\(n-prefix) mod 4<4.
Proof.
 intros n prefix FIT;pose proof (N.div_mod (n-prefix) 4 ltac:(discriminate)) as E.
 pose proof (N.mod_lt (n-prefix) 4 ltac:(discriminate)) as R;split;lia.
Qed.
Lemma memory_copy_word_fits:forall n prefix j,prefix<=n ->j<(n-prefix)/4 ->prefix+4*j+4<=n.
Proof.
 intros n prefix j FIT J;pose proof (N.div_mod (n-prefix) 4 ltac:(discriminate)) as E;lia.
Qed.
