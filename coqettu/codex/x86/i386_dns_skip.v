(* Original encoded-name label paths, including the binary's signed span test. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_bits i386_signed.
From Stdlib Require Import NArith ZArith Lia.
Open Scope N.
Lemma dns_signed_room:forall c room,c<192 ->room<2^32 ->slt 32 c room=true ->c<room /\room<2^31.
Proof.
 intros c room C ROOM TEST;unfold slt in TEST.
 rewrite (word32_signed_case c ltac:(clear - C;lia)),(word32_signed_case room ROOM) in TEST.
 assert (SMALL:(c <? 2^31)=true) by (apply N.ltb_lt;clear - C;lia);rewrite SMALL in TEST.
 destruct (room <? 2^31) eqn:SIGN;apply Z.ltb_lt in TEST.
 - apply N.ltb_lt in SIGN;split;[clear - TEST;lia|exact SIGN].
 - apply N.ltb_ge in SIGN;clear - C ROOM SIGN TEST;lia.
Qed.
Lemma dns_label_advance_bound:forall p e k c,e<2^32 ->p+k<e ->c<192 ->slt 32 c (e-(p+k))=true ->
 p+(k+c+1)<=e /\k+c+1<2^32.
Proof.
 intros p e k c E IN C ROOM.
 pose proof (dns_signed_room c (e-(p+k)) C ltac:(clear - E;lia) ROOM) as [FIT SIGN];clear - E IN C FIT;split;lia.
Qed.
Inductive dns_labels (m:memory) (p e:N):N->Prop:=
 |dns_labels_start:dns_labels m p e 0
 |dns_labels_next:forall k,dns_labels m p e k ->p+k<e ->
  0<getmem 32 LittleE 1 m (p+k)<192 ->
  slt 32 (getmem 32 LittleE 1 m (p+k)) (e-(p+k))=true ->
  dns_labels m p e (k+getmem 32 LittleE 1 m (p+k)+1).
Lemma dns_labels_bound:forall m p e k,e<2^32 ->dns_labels m p e k ->k<2^32 /\(k=0 \/p+k<=e).
Proof.
 intros m p e k E PATH;destruct PATH as [|k PATH IN C ROOM].
 - split;[clear;lia|left;reflexivity].
 - pose proof (dns_label_advance_bound p e k (getmem 32 LittleE 1 m (p+k)) E IN (proj2 C) ROOM) as [FIT BOUND].
   exact (conj BOUND (or_intror FIT)).
Qed.
Definition dns_skip_zero m p e k:=dns_labels m p e k /\p+k<e /\getmem 32 LittleE 1 m (p+k)=0.
Definition dns_skip_pointer m p e k:=dns_labels m p e k /\p+k<e /\192<=getmem 32 LittleE 1 m (p+k) /\p+k+1<e.
Definition dns_skip_failure m p e k:=dns_labels m p e k /\
 (e<=p+k \/(p+k<e /\0<getmem 32 LittleE 1 m (p+k)<192 /\slt 32 (getmem 32 LittleE 1 m (p+k)) (e-(p+k))=false) \/
  (p+k<e /\192<=getmem 32 LittleE 1 m (p+k) /\e<=p+k+1)).
Definition dns_skip_result m p e value:=
 (exists k,dns_skip_zero m p e k /\value=k+1) \/
 (exists k,dns_skip_pointer m p e k /\value=k+2) \/
 (exists k,dns_skip_failure m p e k /\value=2^32-1).
Lemma dns_skip_zero_bound:forall m p e k,e<2^32 ->dns_skip_zero m p e k ->0<k+1<2^32.
Proof. intros m p e k E [PATH [IN ZERO]];clear - E IN;lia. Qed.
Lemma dns_skip_pointer_bound:forall m p e k,e<2^32 ->dns_skip_pointer m p e k ->0<k+2<2^32.
Proof. intros m p e k E (PATH & IN & PTR & END);clear - E END;lia. Qed.
Lemma dns_skip_signed_boundary:forall c room,0<c<192 ->2^31<=room<2^32 ->slt 32 c room=false.
Proof.
 intros c room C ROOM;destruct (slt 32 c room) eqn:TEST;[|reflexivity].
 pose proof (dns_signed_room c room (proj2 C) (proj2 ROOM) TEST) as [FIT SIGN];clear - ROOM SIGN;lia.
Qed.
