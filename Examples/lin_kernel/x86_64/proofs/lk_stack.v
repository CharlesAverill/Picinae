(* Two 8-byte stack save slots below RSP (push a; push b). *)
Require Import Picinae_amd64.
From Stdlib Require Import NArith Lia.
Import X64Notations.
Open Scope N.

Definition pushed2 (m:memory) (rsp a b:N) :=
  setmem 64 LittleE 8 (setmem 64 LittleE 8 m (msub 64 rsp 8) a) (msub 64 rsp 16) b.

Lemma addM_inj: forall a x y, x < 2^64 -> y < 2^64 -> (a + x) mod 2^64 = (a + y) mod 2^64 -> x = y.
Proof.
  intros a x y X Y E.
  rewrite <- (N.Div0.add_mod_idemp_l a x), <- (N.Div0.add_mod_idemp_l a y) in E.
  pose proof (N.mod_lt a (2^64) ltac:(discriminate)) as AL.
  revert E AL. generalize (a mod 2^64). intros a' E AL.
  pose proof (N.div_mod (a'+x) (2^64) ltac:(discriminate)) as D1.
  pose proof (N.div_mod (a'+y) (2^64) ltac:(discriminate)) as D2.
  assert (Q1: (a'+x)/2^64 < 2) by (apply N.Div0.div_lt_upper_bound; lia).
  assert (Q2: (a'+y)/2^64 < 2) by (apply N.Div0.div_lt_upper_bound; lia).
  rewrite E in D1. revert D1 D2 Q1 Q2. generalize ((a'+x)/2^64), ((a'+y)/2^64), ((a'+y) mod 2^64).
  intros q1 q2 r D1 D2 Q1 Q2. change (2^64) with 18446744073709551616 in *. lia.
Qed.

Lemma sub8_16: forall rsp j, (msub 64 rsp 8 + j) mod 2^64 = (msub 64 rsp 16 + (j+8)) mod 2^64.
Proof.
  intros. unfold msub. rewrite !N.Div0.add_mod_idemp_l. f_equal.
  replace (8 mod 2^64) with 8 by reflexivity. replace (16 mod 2^64) with 16 by reflexivity.
  change (2^64) with 18446744073709551616. lia.
Qed.

Lemma slots_disjoint: forall rsp, ~ overlap 64 (msub 64 rsp 8) 8 (msub 64 rsp 16) 8.
Proof.
  intros rsp [i [j [I [J E]]]]. rewrite sub8_16 in E.
  apply addM_inj in E; change (2^64) with 18446744073709551616; lia.
Qed.

Lemma pop2_b: forall m rsp a b, b < 2^64 -> (pushed2 m rsp a b) Ⓠ[msub 64 rsp 16] = b.
Proof. intros. unfold pushed2. rewrite getmem_setmem by discriminate. apply N.mod_small; assumption. Qed.

Lemma pop2_a: forall m rsp a b, a < 2^64 -> (pushed2 m rsp a b) Ⓠ[msub 64 rsp 8] = a.
Proof.
  intros. unfold pushed2. rewrite getmem_noverlap by apply slots_disjoint.
  rewrite getmem_setmem by discriminate. apply N.mod_small; assumption.
Qed.
