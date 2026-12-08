(* Two32-bit limbs, carrying additions and signed decimal accumulation. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_bits i386_abs64.
From Picinae.coqettu.codex.x86 Require Import i386_decimal.
From Stdlib Require Import NArith Lia Bool.
Open Scope N.
Definition decimal_pair lo hi:=lo+4294967296*hi.
Lemma decimal_pair_bound:forall lo hi,lo<2^32 ->hi<2^32 ->decimal_pair lo hi<2^64.
Proof. unfold decimal_pair;intros;lia. Qed.
Lemma decimal_pair_pack:forall x h,
 x mod 4294967296+4294967296*((h+x/4294967296) mod 4294967296)=
 (x+4294967296*h) mod 18446744073709551616.
Proof.
 intros x h;pose proof (N.div_mod x 4294967296 ltac:(discriminate)) as X.
 pose proof (N.div_mod (h+x/4294967296) 4294967296 ltac:(discriminate)) as H.
 pose proof (N.mod_lt x 4294967296 ltac:(discriminate)) as LX.
 pose proof (N.mod_lt (h+x/4294967296) 4294967296 ltac:(discriminate)) as LH.
 apply (N.mod_unique _ _ ((h+x/4294967296)/4294967296));lia.
Qed.
Lemma decimal_pair_carry:forall x y,x<4294967296 ->y<4294967296 ->
 (if (x+y) mod 4294967296<?x then 1 else 0)=(x+y)/4294967296.
Proof.
 intros x y X Y;destruct (N.lt_ge_cases (x+y) 4294967296) as [SMALL|LARGE].
 - rewrite (N.mod_small _ _ SMALL),(N.div_small _ _ SMALL).
   rewrite (proj2 (N.ltb_ge (x+y) x) ltac:(lia));reflexivity.
 - assert (MOD:(x+y) mod 4294967296=x+y-4294967296).
   { symmetry;apply (N.mod_unique _ _ 1);lia. }
   assert (DIV:(x+y)/4294967296=1).
   { symmetry;apply (N.div_unique _ _ 1 (x+y-4294967296));lia. }
   rewrite MOD,DIV,(proj2 (N.ltb_lt (x+y-4294967296) x) ltac:(lia));reflexivity.
Qed.
Lemma decimal_pair_add:forall l h l' h',l<2^32 ->l'<2^32 ->
 decimal_pair ((l+l') mod 2^32)
 (((h+h') mod 2^32+(if (l+l') mod 2^32<?l then 1 else 0)) mod 2^32)=
 (decimal_pair l h+decimal_pair l' h') mod 2^64.
Proof.
 intros l h l' h' L L';unfold decimal_pair.
 rewrite decimal_pair_carry by assumption.
 rewrite N.add_mod_idemp_l by discriminate.
 rewrite decimal_pair_pack;f_equal;lia.
Qed.
Lemma decimal_pair_shift_high:forall l h,l<2^32 ->
 N.lor ((h*4) mod 2^32) (N.shiftr l 30)=(4*h+l/1073741824) mod 2^32.
Proof.
 intros l h L;rewrite N.shiftr_div_pow2.
 assert (Q:l/1073741824<4).
 { apply N.div_lt_upper_bound;[discriminate|exact L]. }
 assert (M:(h*4) mod 2^32=(h mod 1073741824)*4).
 { change ((h*4) mod (1073741824*4)=(h mod 1073741824)*4);apply N.mul_mod_distr_r;discriminate. }
 rewrite M.
 replace ((h mod 1073741824)*4) with (N.shiftl (h mod 1073741824) 2) by (rewrite N.shiftl_mul_pow2;reflexivity).
 rewrite fold_cbits,cbits_add by exact Q.
 assert (HB:h mod 1073741824<1073741824) by (apply N.mod_lt;discriminate).
 rewrite <- (N.add_mod_idemp_l (4*h) (l/1073741824) (2^32)) by discriminate.
 replace (4*h) with (h*4) by (clear;lia);rewrite M.
 rewrite (N.mod_small (h mod 1073741824*4+l/1073741824) (2^32)) by (clear - HB Q;lia);reflexivity.
Qed.
Lemma decimal_pair_shift:forall l h,l<2^32 ->
 decimal_pair ((l*4) mod 2^32) (N.lor ((h*4) mod 2^32) (N.shiftr l 30))=
 (4*decimal_pair l h) mod 2^64.
Proof.
 intros l h L;rewrite decimal_pair_shift_high by exact L;unfold decimal_pair.
 assert (DIV:(l*4)/4294967296=l/1073741824).
 { change ((l*4)/(1073741824*4)=l/1073741824);rewrite (N.mul_comm l 4),(N.mul_comm 1073741824 4);apply N.div_mul_cancel_l;discriminate. }
 rewrite <- DIV,decimal_pair_pack;f_equal;lia.
Qed.
Lemma decimal_msub_small:forall width a b,a<2^width ->b<2^width ->
 msub width a b=if a<?b then 2^width+a-b else a-b.
Proof.
 intros width a b A B;unfold msub;rewrite (N.mod_small _ _ B).
 destruct (a<?b) eqn:C;csimpl.
 - rewrite N.mod_small by lia;lia.
 - replace (a+(2^width-b)) with ((a-b)+1*2^width) by lia.
   rewrite mp2_mod_add;apply N.mod_small;lia.
Qed.
Lemma decimal_pair_sub_digit:forall l h d,l<2^32 ->h<2^32 ->d<2^32 ->
 decimal_pair (msub 32 l d) (msub 32 h (if l<?d then 1 else 0))=
 msub 64 (decimal_pair l h) d.
Proof.
 intros l h d L H D;unfold decimal_pair.
 rewrite (decimal_msub_small 32 l d L D).
 assert (BB:(if l<?d then 1 else 0)<2^32) by (destruct (l<?d);lia).
 rewrite (decimal_msub_small 32 h _ H BB).
 assert (P:l+4294967296*h<2^64) by lia.
 assert (DD:d<2^64) by lia.
 rewrite (decimal_msub_small 64 _ d P DD).
 destruct (l<?d) eqn:B;csimpl.
 - destruct (h<?1) eqn:Z;csimpl.
   + assert (h=0) by lia;subst h;rewrite N.mul_0_r,!N.add_0_r;rewrite (proj2 (N.ltb_lt l d) B);lia.
   + assert (C:(l+4294967296*h<?d)=false) by (apply N.ltb_ge;lia).
     rewrite C;lia.
 - rewrite (proj2 (N.ltb_ge h 0) (N.le_0_l h)).
   assert (C:(l+4294967296*h<?d)=false) by (apply N.ltb_ge;lia).
   rewrite C;lia.
Qed.
