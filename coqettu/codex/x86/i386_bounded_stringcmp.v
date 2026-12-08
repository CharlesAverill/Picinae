(* Bounded byte-string first-stop and exact signed-difference specification. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import
  i386_common i386_bits i386_strings i386_compare i386_stringcmp
  i386_memory i386_deep_stack i386_stack4 i386_call_pair i386_byte_fill.
From Stdlib Require Import NArith ZArith Lia.
Import X86Notations.
Open Scope N.

Definition bounded_byte_string_result (m:memory) p q n value:=
  (n=0 /\value=0) \/exists k,k<n /\string_equal_prefix m p q k /\
    (k+1=n \/getmem 32 LittleE 1 m (p+k)=0 \/
      getmem 32 LittleE 1 m (p+k)<>getmem 32 LittleE 1 m (q+k)) /\
    value=msub 32 (getmem 32 LittleE 1 m (p+k)) (getmem 32 LittleE 1 m (q+k)).
Lemma bounded_byte_string_zero:forall m p q,bounded_byte_string_result m p q 0 0.
Proof. intros;left;split;reflexivity. Qed.
Lemma bounded_byte_string_signed:forall m p q n value,
  bounded_byte_string_result m p q n value ->
  (n=0 /\value=0) \/exists k,k<n /\string_equal_prefix m p q k /\
    (k+1=n \/getmem 32 LittleE 1 m (p+k)=0 \/
      getmem 32 LittleE 1 m (p+k)<>getmem 32 LittleE 1 m (q+k)) /\
    toZ 32 value=Z.sub (Z.of_N (getmem 32 LittleE 1 m (p+k))) (Z.of_N (getmem 32 LittleE 1 m (q+k))).
Proof.
  intros m p q n value [ZERO|(k & K & PREFIX & STOP & V)];[left;exact ZERO|].
  right;exists k. split;[exact K|]. split;[exact PREFIX|]. split;[exact STOP|].
  rewrite V,byte_difference_signed by apply getmem_bound. reflexivity.
Qed.
