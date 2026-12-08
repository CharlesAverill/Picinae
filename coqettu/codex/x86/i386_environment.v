(* Original-memory environment names, pointer vectors and first-match results. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_bits i386_strings i386_byte_search i386_stringcmp i386_memory i386_bounded_stringcmp.
From Stdlib Require Import NArith Lia Bool.
Open Scope N.
Definition environment_name_stop m p n:=nonzero_prefix m p n /\nonmatching_prefix m p 61 n /\
 (getmem 32 LittleE 1 m (p+n)=0 \/getmem 32 LittleE 1 m (p+n)=61).
Definition environment_name m p n:=0<n /\first_nul m p n /\nonmatching_prefix m p 61 n.
Definition environment_entry m vector j:=getmem 32 LittleE 4 m (vector+4*j).
Definition environment_vector_prefix m vector j:=forall i,i<j ->environment_entry m vector i<>0.
Definition environment_match m p n q:=
 (forall i,i<n ->getmem 32 LittleE 1 m (p+i)=getmem 32 LittleE 1 m (q+i)) /\getmem 32 LittleE 1 m (q+n)=61.
Definition environment_misses m p n vector j:=forall i,i<j ->~environment_match m p n (environment_entry m vector i).
Definition environment_result m p vector value:=
 (exists n,environment_name_stop m p n /\(n=0 \/getmem 32 LittleE 1 m (p+n)=61) /\value=0) \/
 (exists n,environment_name m p n /\
  ((vector=0 /\value=0) \/exists j,vector<>0 /\environment_vector_prefix m vector j /\environment_misses m p n vector j /\
   ((environment_entry m vector j=0 /\value=0) \/
    (environment_entry m vector j<>0 /\environment_match m p n (environment_entry m vector j) /\
     value=(environment_entry m vector j+n+1) mod 2^32)))).
Lemma environment_read_index_mod:forall m p k,
 getmem 32 LittleE 1 m (p+k)=getmem 32 LittleE 1 m (p+k mod 2^32).
Proof.
 intros m p k;rewrite <-(getmem_mod_l 32 LittleE 1 m (p+k)),<-(getmem_mod_l 32 LittleE 1 m (p+k mod 2^32)).
 rewrite mp2_add_r;reflexivity.
Qed.
Lemma environment_name_stop_bound:forall m p n,environment_name_stop m p n ->n<2^32.
Proof.
 intros m p n (PREFIX & MATCH & STOP).
 destruct (N.lt_ge_cases n (2^32)) as [SMALL|LARGE];[exact SMALL|exfalso].
 assert (I:n mod 2^32<n) by (pose proof (mp2_mod_lt n 32);lia).
 pose proof (PREFIX (n mod 2^32) I) as NZ;pose proof (MATCH (n mod 2^32) I) as NE.
 rewrite environment_read_index_mod in STOP;tauto.
Qed.
Lemma environment_name_valid:forall m p n,environment_name_stop m p n ->n<>0 ->
 getmem 32 LittleE 1 m (p+n)=0 ->environment_name m p n.
Proof.
 intros m p n STOP NZ ZERO;pose proof (environment_name_stop_bound m p n STOP) as BOUND.
 destruct STOP as (PREFIX & MATCH & _);unfold environment_name,first_nul;repeat split;first[lia|assumption].
Qed.
Lemma environment_compare_zero:forall m p q n value,nonzero_prefix m p n ->
 bounded_byte_string_result m p q n value ->
 (value=0 <->forall i,i<n ->getmem 32 LittleE 1 m (p+i)=getmem 32 LittleE 1 m (q+i)).
Proof.
 intros m p q n value NZ [(NIL & VALUE)|(k & K & PREFIX & STOP & VALUE)].
 - subst n value;split;[intros _ i I;exfalso;lia|intros;reflexivity].
 - assert (P:getmem 32 LittleE 1 m (p+k)<2^32) by (pose proof (getmem_bound 32 LittleE 1 m (p+k));lia).
   assert (Q:getmem 32 LittleE 1 m (q+k)<2^32) by (pose proof (getmem_bound 32 LittleE 1 m (q+k));lia).
   assert (EQ:value=0 <->getmem 32 LittleE 1 m (p+k)=getmem 32 LittleE 1 m (q+k)).
   { rewrite VALUE,msub_move_0_r,(N.mod_small _ _ P),(N.mod_small _ _ Q);reflexivity. }
   split.
   + intro ZERO;apply EQ in ZERO.
     assert (LAST:k+1=n) by (pose proof (NZ k K);tauto).
     intros i I;destruct (N.lt_ge_cases i k) as [BEFORE|AFTER].
     * exact (proj1 PREFIX i BEFORE).
     * replace i with k by lia;exact ZERO.
   + intro SAME;apply EQ;apply SAME;exact K.
Qed.
Lemma environment_misses_advance:forall m p n vector j,environment_misses m p n vector j ->
 ~environment_match m p n (environment_entry m vector j) ->environment_misses m p n vector (j+1).
Proof.
 intros m p n vector j OLD MISS i I;destruct (N.lt_ge_cases i j) as [BEFORE|NOW].
 - apply OLD;exact BEFORE.
 - replace i with j by lia;exact MISS.
Qed.
Lemma environment_vector_advance:forall m vector j,environment_vector_prefix m vector j ->
 environment_entry m vector j<>0 ->environment_vector_prefix m vector (j+1).
Proof.
 intros m vector j OLD NZ i I;destruct (N.lt_ge_cases i j) as [BEFORE|NOW].
 - apply OLD;exact BEFORE.
 - replace i with j by lia;exact NZ.
Qed.
Lemma environment_frame_trans:forall m0 m1 m2 p n,memory_region_frame m0 m1 p n ->
 memory_region_frame m1 m2 p n ->memory_region_frame m0 m2 p n.
Proof. intros m0 m1 m2 p n A B a len NO;rewrite B,A by exact NO;reflexivity. Qed.
