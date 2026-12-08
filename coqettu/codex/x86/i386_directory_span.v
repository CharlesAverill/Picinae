(* Original last component and the adjacent separator run removed by dirname. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_strings.
From Stdlib Require Import NArith Lia.
Open Scope N.
Definition directory_component orig p r b:=forall j,b<=j<r ->getmem 32 LittleE 1 orig (p+j)<>47.
Definition directory_separator orig p r sep:=sep+1<r /\getmem 32 LittleE 1 orig (p+sep)=47 /\directory_component orig p r (sep+1).
Definition directory_run orig p sep cursor:=cursor<=sep /\forall j,cursor<j<=sep ->getmem 32 LittleE 1 orig (p+j)=47.
Lemma directory_component_initial:forall orig p r,0<r ->getmem 32 LittleE 1 orig (p+(r-1))<>47 ->directory_component orig p r (r-1).
Proof. intros orig p r R NZ j J;replace j with (r-1) by (clear - R J;lia);exact NZ. Qed.
Lemma directory_component_advance:forall orig p r b,0<b ->directory_component orig p r b ->
 getmem 32 LittleE 1 orig (p+(b-1))<>47 ->directory_component orig p r (b-1).
Proof.
 intros orig p r b B SCAN NZ j J;destruct (N.lt_ge_cases j b) as [LT|GE].
 - replace j with (b-1) by (clear - B J LT;lia);exact NZ.
 - apply SCAN;clear - J GE;lia.
Qed.
Lemma directory_separator_found:forall orig p r b,0<b ->b<r ->directory_component orig p r b ->
 getmem 32 LittleE 1 orig (p+(b-1))=47 ->directory_separator orig p r (b-1).
Proof.
 intros orig p r b B FIT SCAN SEP;split;[clear - B FIT;lia|];split;[exact SEP|].
 replace (b-1+1) with b by (clear - B;lia);exact SCAN.
Qed.
Lemma directory_run_initial:forall orig p sep,directory_run orig p sep sep.
Proof. intros;split;[clear;lia|intros j J;clear - J;lia]. Qed.
Lemma directory_run_advance:forall orig p sep cursor,0<cursor ->directory_run orig p sep cursor ->
 getmem 32 LittleE 1 orig (p+cursor)=47 ->directory_run orig p sep (cursor-1).
Proof.
 intros orig p sep cursor C [BOUND RUN] SEP;split;[clear - C BOUND;lia|];intros j J.
 destruct (N.lt_ge_cases cursor j) as [LT|GE].
 - apply RUN;clear - LT J;lia.
 - replace j with cursor by (clear - C J GE;lia);exact SEP.
Qed.
Lemma directory_run_prefix:forall orig p r sep cursor,directory_separator orig p r sep ->directory_run orig p sep cursor ->
 getmem 32 LittleE 1 orig (p+cursor)<>47 ->
 0<cursor+1<=sep /\(forall j,cursor+1<=j<=sep ->getmem 32 LittleE 1 orig (p+j)=47).
Proof.
 intros orig p r sep cursor (FIT & SLASH & SCAN) [BOUND RUN] NZ.
 assert (NE:cursor<>sep) by (intro EQ;rewrite EQ in NZ;contradiction).
 split;[clear - BOUND NE;lia|intros j J;apply RUN;clear - J;lia].
Qed.
Lemma directory_run_root:forall orig p sep,directory_run orig p sep 0 ->getmem 32 LittleE 1 orig p=47 ->
 forall j,j<=sep ->getmem 32 LittleE 1 orig (p+j)=47.
Proof.
 intros orig p sep [BOUND RUN] ZERO j J;destruct (N.eq_dec j 0) as [EQ|NZ].
 - subst j;rewrite N.add_0_r;exact ZERO.
 - apply RUN;clear - J NZ;lia.
Qed.
