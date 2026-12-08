(* Exact low-word pointer arithmetic used by the lifted search routines. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_array_search.
From Stdlib Require Import NArith ZArith Lia.
Open Scope N.
Lemma array_signed_low:forall v,scast 32 64 v mod 2^32=v mod 2^32.
Proof.
 intro;unfold scast;apply N2Z.inj;rewrite N2Z.inj_mod,N2Z_ofZ.
 change (((toZ 32%N v mod 2^64) mod 2^32)%Z=Z.of_N (v mod 2^32)).
 rewrite Z_mod_mod_pow2 by (clear;lia).
 change ((toZ 32%N v mod 2^32)%Z=Z.of_N (v mod 2^32)).
 exact (mod_pow2_toZ 32%N 32%N v ltac:(clear;lia)).
Qed.
Lemma array_signed_product:forall a b,
 (scast 32 64 a*scast 32 64 b) mod 2^32=(a*b) mod 2^32.
Proof.
 intros a b;rewrite <-(mp2_mul_l (scast 32 64 a) (scast 32 64 b) 32),array_signed_low.
 rewrite <-(mp2_mul_r (a mod 2^32) (scast 32 64 b) 32),array_signed_low.
 rewrite mp2_mul_l,mp2_mul_r;reflexivity.
Qed.
Lemma array_element_next:forall base width i,
 (array_element base width i+width) mod 2^32=array_element base width (i+1).
Proof. intros;unfold array_element;rewrite mp2_add_l;f_equal;nia. Qed.
Lemma array_half_shift:forall count,N.shiftr count 1=count/2.
Proof. intros;rewrite N.shiftr_div_pow2;reflexivity. Qed.
