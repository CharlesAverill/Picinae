(* The64-bit decimal multiply-by-ten/subtract-digit instruction sequence. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_bits i386_abs64.
From Picinae.coqettu.codex.x86 Require Import i386_decimal i386_decimal_pair.
From Stdlib Require Import NArith Lia Bool.
Open Scope N.
Definition decimal_quad_lo l:=(l*4) mod 2^32.
Definition decimal_quad_hi l h:=N.lor ((h*4) mod 2^32) (N.shiftr l 30).
Definition decimal_five_lo l:=(l+decimal_quad_lo l) mod 2^32.
Definition decimal_five_hi l h:=((h+decimal_quad_hi l h) mod 2^32+
 (if (l+decimal_quad_lo l) mod 2^32<?l then 1 else 0)) mod 2^32.
Definition decimal_ten_lo l:=(decimal_five_lo l+decimal_five_lo l) mod 2^32.
Definition decimal_ten_hi l h:=((decimal_five_hi l h+decimal_five_hi l h) mod 2^32+
 (if (decimal_five_lo l+decimal_five_lo l) mod 2^32<?decimal_five_lo l then 1 else 0)) mod 2^32.
Definition decimal_step_lo l d:=msub 32 (decimal_ten_lo l) d.
Definition decimal_step_hi l h d:=msub 32 (decimal_ten_hi l h) (if decimal_ten_lo l<?d then 1 else 0).
Lemma decimal_five_value:forall l h,l<2^32 ->
 decimal_pair (decimal_five_lo l) (decimal_five_hi l h)=(5*decimal_pair l h) mod 2^64.
Proof.
 intros l h L;unfold decimal_five_lo,decimal_five_hi.
 rewrite decimal_pair_add by (first[exact L|apply mp2_mod_lt]).
 unfold decimal_quad_lo,decimal_quad_hi;rewrite decimal_pair_shift by exact L.
 rewrite mp2_add_r;f_equal;lia.
Qed.
Lemma decimal_ten_value:forall l h,l<2^32 ->
 decimal_pair (decimal_ten_lo l) (decimal_ten_hi l h)=(10*decimal_pair l h) mod 2^64.
Proof.
 intros l h L;unfold decimal_ten_lo,decimal_ten_hi.
 rewrite decimal_pair_add by (unfold decimal_five_lo;apply mp2_mod_lt).
 rewrite decimal_five_value by exact L.
 rewrite mp2_add_l,mp2_add_r.
 replace (5*decimal_pair l h+5*decimal_pair l h) with (10*decimal_pair l h) by (clear;lia);reflexivity.
Qed.
Lemma decimal_step_value:forall l h d,l<2^32 ->d<2^32 ->
 decimal_pair (decimal_step_lo l d) (decimal_step_hi l h d)=msub 64 (10*decimal_pair l h) d.
Proof.
 intros l h d L D;unfold decimal_step_lo,decimal_step_hi.
 rewrite decimal_pair_sub_digit by (first[exact D|unfold decimal_ten_lo,decimal_ten_hi;apply mp2_mod_lt]).
 rewrite decimal_ten_value by exact L;rewrite msub_mod_l;reflexivity.
Qed.
Lemma decimal_pair_neg:forall l h,l<2^32 ->h<2^32 ->
 decimal_pair (msub 32 0 l) (msub 32 0 ((h+(if 0<?l then 1 else 0)) mod 2^32))=
 msub 64 0 (decimal_pair l h).
Proof.
 intros l h L H;unfold decimal_pair.
 destruct (N.eq_dec l 0) as [ZERO|NZ].
 - subst l;rewrite N.ltb_irrefl,N.add_0_r,(N.mod_small h (2^32) H),msub_diag,N.add_0_l.
   destruct (N.eq_dec h 0) as [ZERO|NZ];[subst h;reflexivity|].
   rewrite !decimal_msub_small by lia;try rewrite !N.add_0_l.
   rewrite (proj2 (N.ltb_lt 0 h) ltac:(lia)),(proj2 (N.ltb_lt 0 (4294967296*h)) ltac:(lia));lia.
 - rewrite (proj2 (N.ltb_lt 0 l) ltac:(lia)).
   destruct (N.eq_dec (h+1) 4294967296) as [TOP|NTOP].
   + rewrite TOP,N.mod_same,msub_diag,N.mul_0_r,N.add_0_r by discriminate.
     rewrite !decimal_msub_small by lia;try rewrite !N.add_0_l.
     rewrite (proj2 (N.ltb_lt 0 l) ltac:(lia)),(proj2 (N.ltb_lt 0 (l+4294967296*h)) ltac:(lia));lia.
   + rewrite (N.mod_small (h+1) (2^32)) by lia.
     rewrite !decimal_msub_small by lia;try rewrite !N.add_0_l.
     rewrite (proj2 (N.ltb_lt 0 l) ltac:(lia)),(proj2 (N.ltb_lt 0 (h+1)) ltac:(lia)),
      (proj2 (N.ltb_lt 0 (l+4294967296*h)) ltac:(lia));lia.
Qed.
