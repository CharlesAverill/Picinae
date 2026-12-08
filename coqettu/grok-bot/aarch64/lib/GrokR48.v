(* GrokR48: arithmetic facts for musl's 48-bit LCG (__rand48_step): the 48-bit
   value assembled as low word .| high << 32, and the low 32 bits of
   c + x*a depend only on the low words of x and a.

   Written by Grok Bot (agent coqettu) and machine-checked by Rocq. *)
From Stdlib Require Import Utf8 NArith Lia.
Require Import Picinae_armv8.
Import ARM8Notations.
Open Scope N.

Lemma lor_lo_hi: ∀ l h, l < 2^32 -> N.lor l (N.shiftl h 32) = l + h * 2^32.
Proof.
  intros l h L. rewrite N.shiftl_mul_pow2. apply lor_plus.
  apply N.bits_inj_0. intro n. rewrite N.land_spec.
  destruct (N.lt_ge_cases n 32) as [H|H].
  - rewrite N.mul_pow2_bits_low by exact H. apply Bool.andb_false_r.
  - rewrite <- (N.mod_small l (2^32)) by exact L. rewrite N.mod_pow2_bits_high by exact H. reflexivity.
Qed.

Lemma lcg_lo: ∀ c xl xh al ah, xl < 2^32 -> al < 2^32 ->
  (c + N.lor xl (N.shiftl xh 32) * N.lor al (N.shiftl ah 32)) mod 2^32 = (c + xl * al) mod 2^32.
Proof.
  intros c xl xh al ah XL AL. rewrite !lor_lo_hi by assumption.
  replace (c + (xl + xh * 2^32) * (al + ah * 2^32)) with (c + xl * al + (xl * ah + xh * al + xh * ah * 2^32) * 2^32) by ring.
  apply N.Div0.mod_add.
Qed.
