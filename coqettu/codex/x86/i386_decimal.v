(* Original-byte decimal parsing, unsigned modular accumulation and ASCII tests. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_strings i386_bits.
From Stdlib Require Import NArith ZArith Lia Bool.
Import X86Notations.
Open Scope N.
Definition decimal_space c:=c=32 \/9<=c<=13.
Definition decimal_digit c:=48<=c<=57.
Definition decimal_spaces m p w:=forall i,i<w ->decimal_space (getmem 32 LittleE 1 m (p+i)).
Definition decimal_sign m p w step neg:=
 (step=0 /\neg=false /\getmem 32 LittleE 1 m (p+w)<>43 /\getmem 32 LittleE 1 m (p+w)<>45) \/
 (step=1 /\neg=false /\getmem 32 LittleE 1 m (p+w)=43) \/
 (step=1 /\neg=true /\getmem 32 LittleE 1 m (p+w)=45).
Definition decimal_digits m p start k:=forall i,i<k ->decimal_digit (getmem 32 LittleE 1 m (p+start+i)).
Definition decimal_value m p start k:=N.recursion 0
 (fun i v=>10*v+(getmem 32 LittleE 1 m (p+start+i)-48)) k.
Definition decimal_outcome m p w step neg k:=decimal_spaces m p w /\
 ~decimal_space (getmem 32 LittleE 1 m (p+w)) /\decimal_sign m p w step neg /\
 decimal_digits m p (w+step) k /\~decimal_digit (getmem 32 LittleE 1 m (p+(w+step)+k)).
Definition decimal_result width m p w step (neg:bool) k:=if neg then msub width 0 (decimal_value m p (w+step) k)
 else (decimal_value m p (w+step) k) mod 2^width.
Lemma decimal_signed_byte:forall c,c<256 ->scast 8 32 c=if c<?128 then c else c+4294967040.
Proof.
 intros c C. unfold scast. assert (CM:c mod 2^8=c) by (apply N.mod_small;exact C).
 destruct (c<?128) eqn:SIGN;csimpl.
 - assert (T:toZ 8 c=Z.of_N c).
   { pose proof (proj1 (toZ_nonneg 8 c)) as POS;rewrite CM in POS;apply POS;exact SIGN. }
   rewrite T,ofZ_N2Z;apply N.mod_small;lia.
 - assert (T:toZ 8 c=(Z.of_N c-256)%Z).
   { pose proof (proj1 (toZ_neg 8 c)) as NEG;rewrite CM in NEG;apply NEG;exact SIGN. }
   rewrite T. change (ofZ 32 (Z.of_N c-Z.of_N 256)=c+4294967040).
   rewrite ofZ_sub,!ofZ_N2Z. rewrite (N.mod_small c (2^32)) by lia.
   change ((4294967296+c-256) mod 4294967296=c+4294967040).
   rewrite N.mod_small by lia;lia.
Qed.
Lemma decimal_word_interval:forall x lo hi,x<2^32 ->lo<=hi ->hi<2^32 ->
 (msub 32 x lo<=hi-lo <->lo<=x<=hi).
Proof.
 intros x lo hi X LH H. destruct (N.le_gt_cases lo x) as [LE|LT].
 - rewrite msub_sub by exact LE;rewrite N.mod_small by lia;lia.
 - rewrite msub_wrap by (rewrite !N.mod_small by lia;exact LT).
   rewrite !N.mod_small by lia;lia.
Qed.
Lemma decimal_space_classify:forall c,c<256 ->
 (msub 32 (scast 8 32 c) 9<=4 \/c=32 <->decimal_space c).
Proof.
 intros c C. assert (B:scast 8 32 c<2^32) by apply ofZ_bound.
 change (msub 32 (scast 8 32 c) 9<=13-9 \/c=32 <->decimal_space c).
 rewrite decimal_word_interval by lia. rewrite decimal_signed_byte by exact C.
 destruct (c<?128) eqn:S;csimpl;unfold decimal_space;lia.
Qed.
Lemma decimal_digit_classify:forall c,c<256 ->
 (msub 32 (scast 8 32 c) 48<=9 <->decimal_digit c).
Proof.
 intros c C. assert (B:scast 8 32 c<2^32) by apply ofZ_bound.
 change (msub 32 (scast 8 32 c) 48<=57-48 <->decimal_digit c).
 rewrite decimal_word_interval by lia;rewrite decimal_signed_byte by exact C.
 destruct (c<?128) eqn:S;csimpl;unfold decimal_digit;lia.
Qed.
Lemma decimal_digit_word:forall c,c<256 ->decimal_digit c ->msub 32 (scast 8 32 c) 48=c-48.
Proof.
 intros c C D;unfold decimal_digit in D;rewrite decimal_signed_byte by exact C.
 rewrite (proj2 (N.ltb_lt c 128)) by lia;rewrite msub_sub by lia;apply N.mod_small;lia.
Qed.
Lemma decimal_sign_low_byte:forall c,c<256 ->(scast 8 32 c) mod 256=c.
Proof.
 intros c C;rewrite decimal_signed_byte by exact C;destruct (c<?128).
 - apply N.mod_small;exact C.
 - rewrite N.Div0.add_mod,(N.mod_small c 256 C);change ((c+0) mod 256=c);rewrite N.add_0_r;apply N.mod_small;exact C.
Qed.
Lemma decimal_negative_step:forall width v d,msub width (10*msub width 0 v) d=msub width 0 (10*v+d).
Proof.
 intros width v d;rewrite <-(msub_mod_l width width (10*msub width 0 v) d) by reflexivity.
 rewrite mul_msub_distr_l,N.mul_0_r,<-msub_add_distr;reflexivity.
Qed.
Lemma decimal_negate_negative:forall width v,msub width 0 (msub width 0 v)=v mod 2^width.
Proof. intros;rewrite msub_msub_distr,msub_diag,N.add_0_l;reflexivity. Qed.
Lemma decimal_value_succ:forall m p start k,decimal_value m p start (k+1)=
 10*decimal_value m p start k+(getmem 32 LittleE 1 m (p+start+k)-48).
Proof.
 intros;replace (k+1) with (N.succ k) by lia;unfold decimal_value;
 rewrite N.recursion_succ by (repeat(hnf;intros);subst;reflexivity);reflexivity.
Qed.
Lemma decimal_spaces_succ:forall m p w,decimal_spaces m p w ->decimal_space (getmem 32 LittleE 1 m (p+w)) ->
 decimal_spaces m p (w+1).
Proof.
 intros m p w OLD NEXT i I;destruct (N.lt_ge_cases i w) as [LT|GE];[apply OLD;exact LT|].
 replace i with w by (clear - I GE;lia);exact NEXT.
Qed.
Lemma decimal_digits_succ:forall m p start k,decimal_digits m p start k ->decimal_digit (getmem 32 LittleE 1 m (p+start+k)) ->
 decimal_digits m p start (k+1).
Proof.
 intros m p start k OLD NEXT i I;destruct (N.lt_ge_cases i k) as [LT|GE];[apply OLD;exact LT|].
 replace i with k by (clear - I GE;lia);exact NEXT.
Qed.
Lemma decimal_space_nonzero:forall c,decimal_space c ->c<>0.
Proof. unfold decimal_space;intros c H;lia. Qed.
Lemma decimal_digit_nonzero:forall c,decimal_digit c ->c<>0.
Proof. unfold decimal_digit;intros c H;lia. Qed.
