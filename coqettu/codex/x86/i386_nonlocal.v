(* i386 nonlocal-result arithmetic and six-word saved environments. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_binary_call.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition nonlocal_value v:=if v=?0 then 1 else v.
Definition jumpbuf_word m p i:=getmem 32 LittleE 4 m (p+4*i).
Lemma nonlocal_value_nonzero:forall v,nonlocal_value v<>0.
Proof. intros v;unfold nonlocal_value;destruct (v=?0) eqn:E;[discriminate|apply N.eqb_neq in E;exact E]. Qed.
Lemma nonlocal_value_bound:forall v,v<2^32 ->nonlocal_value v<2^32.
Proof. intros;unfold nonlocal_value;destruct (v=?0);[clear;lia|exact H]. Qed.
Lemma byte_merge_same:forall v,v<2^32 ->N.lor (v mod 256) (N.land v 4294967040)=v.
Proof.
 intros v B;change 256 with (2^8);rewrite <-N.land_ones,<-N.land_lor_distr_r.
 change (N.land v (N.ones 32)=v);rewrite N.land_ones;apply N.mod_small;exact B.
Qed.
Lemma nonlocal_value_alu:forall v,v<2^32 ->
 N.lor ((v mod 256+(if v<?1 then 1 else 0)) mod 256) (N.land v 4294967040)=nonlocal_value v.
Proof.
 intros v B;unfold nonlocal_value;destruct (v=?0) eqn:ZERO.
 - apply N.eqb_eq in ZERO;subst v;reflexivity.
 - apply N.eqb_neq in ZERO;assert (CF:(v<?1)=false) by (apply N.ltb_ge;clear - ZERO;lia).
   rewrite CF,N.add_0_r,N.mod_mod by discriminate;apply byte_merge_same;exact B.
Qed.
Lemma nonlocal_value_machine:forall v,v<2^32 ->
 N.lor ((if v<?1 then 1+v else v) mod 256) (N.land v 4294967040)=nonlocal_value v.
Proof.
 intros v B;unfold nonlocal_value;destruct (v=?0) eqn:ZERO.
 - apply N.eqb_eq in ZERO;subst v;reflexivity.
 - apply N.eqb_neq in ZERO;assert (CF:(v<?1)=false) by (apply N.ltb_ge;clear - ZERO;lia).
   rewrite CF;apply byte_merge_same;exact B.
Qed.
Definition longjmp_state s0 s:=
 s V_MEM32=s0 V_MEM32 /\s R_EAX=nonlocal_value (binary_arg2 s0) /\s R_EDX=cdecl_arg s0 /\
 s R_EBX=jumpbuf_word (s0 V_MEM32) (cdecl_arg s0) 0 /\
 s R_ESI=jumpbuf_word (s0 V_MEM32) (cdecl_arg s0) 1 /\
 s R_EDI=jumpbuf_word (s0 V_MEM32) (cdecl_arg s0) 2 /\
 s R_EBP=jumpbuf_word (s0 V_MEM32) (cdecl_arg s0) 3 /\
 s R_ESP=jumpbuf_word (s0 V_MEM32) (cdecl_arg s0) 4 /\
 s R_ECX=s0 R_ECX /\s R_DF=s0 R_DF /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE.
Definition longjmp_transferred s0 x s:=longjmp_state s0 s /\x=Addr (jumpbuf_word (s0 V_MEM32) (cdecl_arg s0) 5).
