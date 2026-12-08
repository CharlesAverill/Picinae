(* Branch-flag identities for signed-byte ASCII decimal parsing. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_bits i386_ascii.
From Picinae.coqettu.codex.x86 Require Import i386_decimal.
From Stdlib Require Import NArith Lia Bool.
Open Scope N.
Lemma decimal_signed_interval:forall c lo hi,c<256 ->hi<128 ->
 ((lo<=?scast 8 32 c)&&(scast 8 32 c<=?hi))=((lo<=?c)&&(c<=?hi)).
Proof.
 intros c lo hi C H;rewrite decimal_signed_byte by exact C;destruct (c<?128) eqn:S;[reflexivity|].
 apply N.ltb_ge in S.
 assert (A:(c+4294967040<=?hi)=false) by (apply N.leb_gt;lia).
 assert (B:(c<=?hi)=false) by (apply N.leb_gt;lia).
 rewrite A,B,!andb_false_r;reflexivity.
Qed.
Lemma decimal_space_range_flag:forall c,c<256 ->
 N.lor (if msub 32 (scast 8 32 c) 9<?4 then 1 else 0)
 (if (scast 8 32 c) mod 2^32=?13 then 1 else 0)=if (9<=?c)&&(c<=?13) then 1 else 0.
Proof.
 intros c C;rewrite (N.mod_small (scast 8 32 c) (2^32)) by apply ofZ_bound.
 rewrite ascii_space_test by apply ofZ_bound;rewrite decimal_signed_interval by lia;reflexivity.
Qed.
Lemma decimal_digit_range_flag:forall c,c<256 ->
 N.lor (if msub 32 (scast 8 32 c) 48<?9 then 1 else 0)
 (if (scast 8 32 c) mod 2^32=?57 then 1 else 0)=if (48<=?c)&&(c<=?57) then 1 else 0.
Proof.
 intros c C;rewrite (N.mod_small (scast 8 32 c) (2^32)) by apply ofZ_bound.
 rewrite ascii_digit_test by apply ofZ_bound;unfold ascii_digit;rewrite decimal_signed_interval by lia;reflexivity.
Qed.
Lemma decimal_flag_zero:forall b:bool,(if b then 1 else 0)=0 <->b=false.
Proof. intros [];cbn;split;intros;try discriminate;reflexivity. Qed.
Lemma decimal_flag_nonzero:forall b:bool,(if b then 1 else 0)<>0 <->b=true.
Proof. intros [];cbn;split;intros;try discriminate;try reflexivity;exfalso;apply H;reflexivity. Qed.
