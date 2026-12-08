(* Original accept-set spans and the scanner's finite local-table clear loop. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_memory i386_strings i386_byte_fill i386_byte_set i386_string_span i386_span_transport.
From Stdlib Require Import NArith Lia.
Open Scope N.
Definition accept_span_prefix m p q k:=forall i,i<k ->reject_member m q (getmem 32 LittleE 1 m (p+i)).
Definition accept_span_stop m p q k:=accept_span_prefix m p q k /\~reject_member m q (getmem 32 LittleE 1 m (p+k)).
Lemma accept_span_nonzero:forall m p q k,accept_span_prefix m p q k ->nonzero_prefix m p k.
Proof. intros m p q k PREFIX i I;destruct (PREFIX i I) as (j & J & E & NZ);exact NZ. Qed.
Lemma accept_span_prefix_advance:forall m p q k,accept_span_prefix m p q k ->reject_member m q (getmem 32 LittleE 1 m (p+k)) ->accept_span_prefix m p q (k+1).
Proof.
 intros m p q k PREFIX MEMBER i I;destruct (N.lt_ge_cases i k) as [LT|GE];[apply PREFIX;exact LT|replace i with k by (clear - I GE;lia);exact MEMBER].
Qed.
Lemma accept_span_stop_bound:forall m p q k,accept_span_stop m p q k ->k<2^32.
Proof. intros m p q k [PREFIX STOP];apply (byte_predicate_first_stop_bound m p k (reject_member m q) PREFIX STOP). Qed.
Lemma accept_span_stop_unique:forall m p q i j,accept_span_stop m p q i ->accept_span_stop m p q j ->i=j.
Proof.
 intros m p q i j [IP IS] [JP JS];destruct (N.lt_trichotomy i j) as [LT|[EQ|GT]];[exfalso;apply IS;apply JP;exact LT|exact EQ|exfalso;apply JS;apply IP;exact GT].
Qed.
Lemma accept_empty_stop:forall m p q,getmem 32 LittleE 1 m q=0 ->accept_span_stop m p q 0.
Proof. intros m p q ZERO;split;[intros i I;clear - I;lia|apply reject_empty;exact ZERO]. Qed.
Lemma accept_span_stop_back:forall m0 m p q k,span_prefix_reads m0 m p ->span_prefix_reads m0 m q ->accept_span_stop m p q k ->accept_span_stop m0 p q k.
Proof.
 intros m0 m p q k INPUT REJECT [PREFIX STOP].
 pose proof (span_prefix_transport_back m0 m p k INPUT (accept_span_nonzero m p q k PREFIX)) as ORIG.
 assert (READ:forall j,j<=k ->getmem 32 LittleE 1 m (p+j)=getmem 32 LittleE 1 m0 (p+j)).
 { intros j J;apply INPUT;intros i I;apply ORIG;clear - I J;lia. }
 split.
 - intros i I;pose proof (PREFIX i I) as MEMBER;rewrite READ in MEMBER by (clear - I;lia);apply (proj1 (span_reject_transport m0 m q REJECT _));exact MEMBER.
 - intro MEMBER;apply STOP;rewrite READ by (clear;lia);apply (proj2 (span_reject_transport m0 m q REJECT _));exact MEMBER.
Qed.
Definition accept_table_prefix m table k:=byte_fill_edges m table 0 32 k 0.
Lemma accept_table_prefix_empty:forall m table,accept_table_prefix m table 0.
Proof. intros m table i I EDGE;clear - I EDGE;lia. Qed.
Lemma accept_table_clear4:forall m table k,k+4<=32 ->accept_table_prefix m table k ->
 accept_table_prefix (setmem 32 LittleE 4 m (table+k) 0) table (k+4).
Proof.
 intros m table k FIT OLD;unfold accept_table_prefix in *;eapply byte_edges_store;[clear;lia|exact FIT| |exact OLD|].
 - intros j J;rewrite N.shiftr_0_l;reflexivity.
 - intros i I EDGE;destruct (N.lt_ge_cases i k);[left;left|right];clear - I EDGE H;lia.
Qed.
Lemma accept_table_clear8:forall m table k,k+8<=32 ->accept_table_prefix m table k ->
 accept_table_prefix (setmem 32 LittleE 4 (setmem 32 LittleE 4 m (table+k) 0) (table+(k+4)) 0) table (k+8).
Proof.
 intros m table k FIT OLD;replace (k+8) with ((k+4)+4) by (clear;lia);apply accept_table_clear4;[clear - FIT;lia|apply accept_table_clear4;[clear - FIT;lia|exact OLD]].
Qed.
Lemma accept_table_cleared_rep:forall m table,accept_table_prefix m table 32 ->byte_set_rep m table (fun _=>False).
Proof.
 intros m table ZERO;apply byte_set_zero_rep;apply (byte_edges_complete m table 0 32 32 0 ZERO);clear;lia.
Qed.
