Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_bits i386_abs64.
From Picinae.coqettu.codex.x86 Require Import i386_decimal i386_decimal_pair i386_decimal_pair_step.
From Stdlib Require Import NArith Lia Bool.
Open Scope N.
Definition decimal_raw_five l:=l+N.shiftl l 2.
Definition decimal_raw_quad_hi l h:=N.lor (N.shiftl h 2) (N.shiftr l 30).
Definition decimal_raw_ten_hi l h:=
 if (decimal_raw_five l+decimal_raw_five l) mod 2^32<?decimal_raw_five l mod 2^32
 then if decimal_raw_five l mod 2^32<?l
      then 3+h+decimal_raw_quad_hi l h+h+decimal_raw_quad_hi l h
      else 1+h+decimal_raw_quad_hi l h+h+decimal_raw_quad_hi l h
 else if decimal_raw_five l mod 2^32<?l
      then 2+h+decimal_raw_quad_hi l h+h+decimal_raw_quad_hi l h
      else h+decimal_raw_quad_hi l h+h+decimal_raw_quad_hi l h.
Lemma decimal_step_lo_raw:forall l d,
 msub 32 (decimal_raw_five l+decimal_raw_five l) d=decimal_step_lo l d.
Proof.
 intros l d;unfold decimal_step_lo,decimal_ten_lo,decimal_five_lo,decimal_quad_lo,decimal_raw_five.
 rewrite N.shiftl_mul_pow2.
 psimpl;reflexivity.
Qed.
Lemma decimal_step_hi_raw:forall l h d,
 msub 32 (decimal_raw_ten_hi l h) (if (decimal_raw_five l+decimal_raw_five l) mod 2^32<?d then 1 else 0)=
 decimal_step_hi l h d.
Proof.
 intros l h d;unfold decimal_step_hi,decimal_ten_lo,decimal_ten_hi,decimal_five_lo,decimal_five_hi,decimal_quad_lo,decimal_quad_hi,
 decimal_raw_ten_hi,decimal_raw_quad_hi,decimal_raw_five.
 rewrite !N.shiftl_mul_pow2. psimpl.
 destruct ((l+l*4+l+l*4) mod 2^32<?(l+l*4) mod 2^32);
 destruct ((l+l*4) mod 2^32<?l);f_equal;lia.
Qed.
