(* Original-memory reject membership and execution-derived span stops. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_strings.
From Picinae.coqettu.codex.x86 Require Import i386_byte_set.
From Stdlib Require Import NArith Lia Bool.
Open Scope N.
Definition reject_prefix_member m q r c:=exists i,i<r /\getmem 32 LittleE 1 m (q+i)=c.
Definition reject_member m q c:=exists i,nonzero_prefix m q i /\getmem 32 LittleE 1 m (q+i)=c /\c<>0.
Definition string_span_prefix m p q k:=forall i,i<k ->getmem 32 LittleE 1 m (p+i)<>0 /\~reject_member m q (getmem 32 LittleE 1 m (p+i)).
Definition string_span_stop m p q k:=string_span_prefix m p q k /\
 (getmem 32 LittleE 1 m (p+k)=0 \/reject_member m q (getmem 32 LittleE 1 m (p+k))).
Lemma reject_prefix_empty:forall m q c,~reject_prefix_member m q 0 c.
Proof. intros m q c (i & I & E);clear - I;lia. Qed.
Lemma reject_prefix_advance:forall m q r c,reject_prefix_member m q (r+1) c <->
 reject_prefix_member m q r c \/getmem 32 LittleE 1 m (q+r)=c.
Proof.
 intros m q r c;split.
 - intros (i & I & E);destruct (N.lt_ge_cases i r) as [LT|GE];[left;exists i;auto|right;replace i with r in E by (clear - I GE;lia);exact E].
 - intros [(i & I & E)|E];[exists i;split;[clear - I;lia|exact E]|exists r;split;[clear;lia|exact E]].
Qed.
Lemma reject_member_of_first_nul:forall m q r,nonzero_prefix m q r ->getmem 32 LittleE 1 m (q+r)=0 ->forall c,
 reject_member m q c <->reject_prefix_member m q r c.
Proof.
 intros m q r PREFIX ZERO c;split.
 - intros (i & BEFORE & E & NZ).
   assert (I:i<r).
   { destruct (N.lt_ge_cases i r) as [LT|GE];[exact LT|exfalso].
     destruct (N.eq_dec i r) as [EQ|NE].
     - subst i;rewrite ZERO in E;apply NZ;symmetry;exact E.
     - apply (BEFORE r ltac:(clear - GE NE;lia));exact ZERO. }
   exists i;exact (conj I E).
 - intros (i & I & E);exists i;split.
   + intros j J;apply PREFIX;clear - J I;lia.
   + split;[exact E|rewrite <-E;apply PREFIX;exact I].
Qed.
Lemma reject_prefix_table_advance:forall orig q r table m,
 byte_set_rep m table (reject_prefix_member orig q r) ->
 byte_set_rep (byte_set_insert m table (getmem 32 LittleE 1 orig (q+r))) table (reject_prefix_member orig q (r+1)).
Proof.
 intros orig q r table m REP c C.
 pose proof (byte_set_rep_insert m table (reject_prefix_member orig q r) (getmem 32 LittleE 1 orig (q+r)) REP (getmem_bound 32 LittleE 1 orig (q+r))) as NEXT.
 rewrite (NEXT c C),reject_prefix_advance;reflexivity.
Qed.
Lemma string_span_prefix_nonzero:forall m p q k,string_span_prefix m p q k ->nonzero_prefix m p k.
Proof. intros m p q k PREFIX i I;exact (proj1 (PREFIX i I)). Qed.
Lemma string_span_prefix_advance:forall m p q k,string_span_prefix m p q k ->
 getmem 32 LittleE 1 m (p+k)<>0 ->~reject_member m q (getmem 32 LittleE 1 m (p+k)) ->string_span_prefix m p q (k+1).
Proof.
 intros m p q k PREFIX NZ NO i I;destruct (N.lt_ge_cases i k) as [LT|GE];[apply PREFIX;exact LT|].
 replace i with k by (clear - I GE;lia);exact (conj NZ NO).
Qed.
Lemma byte_predicate_first_stop_bound:forall m p k (P:N->Prop),
 (forall i,i<k ->P (getmem 32 LittleE 1 m (p+i))) ->~P (getmem 32 LittleE 1 m (p+k)) ->k<2^32.
Proof.
 intros m p k P PREFIX STOP;destruct (N.lt_ge_cases k (2^32)) as [LT|GE];[exact LT|exfalso].
 pose proof (N.mod_lt k (2^32) ltac:(discriminate)) as MOD.
 pose proof (PREFIX (k mod 2^32) ltac:(clear - MOD GE;lia)) as EARLY.
 rewrite byte_offset_mod in EARLY;exact (STOP EARLY).
Qed.
Lemma string_span_stop_bound:forall m p q k,string_span_stop m p q k ->k<2^32.
Proof.
 intros m p q k [PREFIX STOP];apply (byte_predicate_first_stop_bound m p k (fun c=>c<>0 /\~reject_member m q c) PREFIX).
 intros [NZ NO];destruct STOP as [ZERO|MEMBER];[exact (NZ ZERO)|exact (NO MEMBER)].
Qed.
Lemma reject_nonzero_stop_bound:forall m q r,nonzero_prefix m q r ->getmem 32 LittleE 1 m (q+r)=0 ->r<2^32.
Proof.
 intros m q r PREFIX ZERO;apply (byte_predicate_first_stop_bound m q r (fun c=>c<>0) PREFIX);intro NZ;exact (NZ ZERO).
Qed.
Lemma string_span_stop_unique:forall m p q i j,string_span_stop m p q i ->string_span_stop m p q j ->i=j.
Proof.
 intros m p q i j [IP IS] [JP JS];destruct (N.lt_trichotomy i j) as [LT|[EQ|GT]];[|exact EQ|].
 - destruct (JP i LT) as [NZ NO];destruct IS;contradiction.
 - destruct (IP j GT) as [NZ NO];destruct JS;contradiction.
Qed.
Lemma reject_empty:forall m q,getmem 32 LittleE 1 m q=0 ->forall c,~reject_member m q c.
Proof.
 intros m q ZERO c;pose proof (reject_member_of_first_nul m q 0 ltac:(intros i I;clear - I;lia) ltac:(rewrite N.add_0_r;exact ZERO) c) as E.
 rewrite E;apply reject_prefix_empty.
Qed.
Lemma reject_singleton:forall m q,getmem 32 LittleE 1 m (q+1)=0 ->getmem 32 LittleE 1 m q<>0 ->forall c,
 reject_member m q c <->c=getmem 32 LittleE 1 m q.
Proof.
 intros m q ZERO NZ c;rewrite (reject_member_of_first_nul m q 1).
 - split.
   + intros (i & I & E);assert (i=0) by (clear - I;lia);subst i;rewrite N.add_0_r in E;symmetry;exact E.
   + intro E;exists 0;split;[clear;lia|rewrite N.add_0_r;symmetry;exact E].
 - intros i I;assert (i=0) by (clear - I;lia);subst i;rewrite N.add_0_r;exact NZ.
 - exact ZERO.
Qed.
Lemma byte_set_complete_membership:forall orig q r table m,
 nonzero_prefix orig q r ->getmem 32 LittleE 1 orig (q+r)=0 ->byte_set_rep m table (reject_prefix_member orig q r) ->
 byte_set_rep m table (reject_member orig q).
Proof.
 intros orig q r table m PREFIX ZERO REP c C;rewrite (REP c C);symmetry;apply reject_member_of_first_nul;assumption.
Qed.
