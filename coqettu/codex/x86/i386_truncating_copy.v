(* Execution-derived source lengths behind bounded copying and strlen of a suffix. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_strings.
From Stdlib Require Import NArith Lia.
Open Scope N.
Lemma nonzero_prefix_append:forall m q k r,nonzero_prefix m q k ->nonzero_prefix m ((q+k) mod 2^32) r ->nonzero_prefix m q (k+r).
Proof.
 intros m q k r PREFIX SUFFIX i I;destruct (N.lt_ge_cases i k) as [LT|GE];[apply PREFIX;exact LT|].
 pose proof (SUFFIX (i-k) ltac:(clear - I GE;lia)) as BYTE;rewrite byte_add_mod in BYTE.
 replace (k+(i-k)) with i in BYTE by (clear - GE;lia);exact BYTE.
Qed.
Lemma first_nul_suffix_join:forall m q k r,nonzero_prefix m q k ->first_nul m ((q+k) mod 2^32) r ->first_nul m q (k+r).
Proof.
 intros m q k r PREFIX (R & SUFFIX & ZERO).
 pose proof (nonzero_prefix_append m q k r PREFIX SUFFIX) as WHOLE.
 rewrite byte_add_mod in ZERO.
 pose proof (prefix_stop m q (k+r) WHOLE ltac:(rewrite getmem_mod_l;exact ZERO)) as (BOUND & BEFORE & END).
 assert (TOTAL:k+r<2^32).
 { destruct (N.lt_ge_cases (k+r) (2^32)) as [LT|GE];[exact LT|exfalso].
   apply (WHOLE ((k+r) mod 2^32) ltac:(clear - BOUND GE;lia));exact END. }
 exact (conj TOTAL (conj WHOLE ZERO)).
Qed.
Lemma nonzero_prefix_before_first_nul:forall m q k len,nonzero_prefix m q k ->first_nul m q len ->k<=len.
Proof.
 intros m q k len PREFIX (L & BEFORE & ZERO);destruct (N.le_gt_cases k len) as [LE|GT];[exact LE|exfalso;exact (PREFIX len GT ZERO)].
Qed.
Lemma truncating_copy_stop_min:forall m q k limit len,
 nonzero_prefix m q k ->k<=limit ->(k=limit \/getmem 32 LittleE 1 m (q+k)=0) ->first_nul m q len ->k=N.min len limit.
Proof.
 intros m q k limit len PREFIX K STOP FIRST.
 pose proof (nonzero_prefix_before_first_nul m q k len PREFIX FIRST) as LEN.
 destruct STOP as [ATBOUND|ATNUL].
 - subst k;symmetry;apply N.min_r;exact LEN.
 - assert (EQ:k=len).
   { destruct (N.eq_dec k len) as [EQ|NE];[exact EQ|exfalso].
     exact (proj1 (proj2 FIRST) k ltac:(clear - LEN NE;lia) ATNUL). }
   subst k;symmetry;apply N.min_l;exact K.
Qed.
Lemma truncating_copy_suffix_length:forall m q k rest limit,
 nonzero_prefix m q k ->k<=limit ->(k=limit \/getmem 32 LittleE 1 m (q+k)=0) ->
 first_nul m ((q+k) mod 2^32) rest ->
 first_nul m q (k+rest) /\k=N.min (k+rest) limit /\(k+rest) mod 2^32=k+rest.
Proof.
 intros m q k rest limit PREFIX K STOP SUFFIX.
 pose proof (first_nul_suffix_join m q k rest PREFIX SUFFIX) as WHOLE;split;[exact WHOLE|].
 split;[exact (truncating_copy_stop_min m q k limit (k+rest) PREFIX K STOP WHOLE)|apply N.mod_small;exact (proj1 WHOLE)].
Qed.
