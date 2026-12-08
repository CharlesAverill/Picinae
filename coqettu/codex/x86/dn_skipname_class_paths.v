(* Executed label-class dispatch and signed remaining-length test. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_stack i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import dn_skipname_i386 i386_dns_skip dn_skipname_memory dn_skipname_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma dns_class_zero:forall c,c<256 ->(65+c) mod 256=0 ->c=191.
Proof.
 intros c C ZERO;destruct (N.lt_ge_cases c 191) as [LT|GE].
 - rewrite N.mod_small in ZERO by (clear - LT;lia);clear - ZERO;lia.
 - replace (65+c) with ((c-191)+1*256) in ZERO by (clear - GE;lia).
   rewrite N.mod_add in ZERO by discriminate;rewrite N.mod_small in ZERO by (clear - C;lia);clear - ZERO GE;lia.
Qed.
Lemma dns_class_flags:forall c,c<256 ->
 N.lnot ((if c<?191 then 1 else 0).|(if (65+c) mod 256=?0 then 1 else 0)) 1=(if c<?192 then 0 else 1).
Proof.
 intros c C;destruct (c<?191) eqn:LT;destruct ((65+c) mod 256=?0) eqn:EQ;cbn.
 - apply N.ltb_lt in LT;assert ((c<?192)=true) by (apply N.ltb_lt;clear - LT;lia);rewrite H;reflexivity.
 - apply N.ltb_lt in LT;assert ((c<?192)=true) by (apply N.ltb_lt;clear - LT;lia);rewrite H;reflexivity.
 - apply N.eqb_eq in EQ;pose proof (dns_class_zero c C EQ);subst c;reflexivity.
 - apply N.ltb_ge in LT;apply N.eqb_neq in EQ.
   assert (NE:c<>191) by (intro E;subst c;apply EQ;reflexivity).
   assert ((c<?192)=false) by (apply N.ltb_ge;clear - LT NE;lia);rewrite H;reflexivity.
Qed.
Lemma dns_skip_class_segment:forall s0 s,dns_skip_nonzero s0 s ->forall t,
 nextinv dn_skipname_i386 (dn_skipname_invs s0) dn_skipname_exit false ((Addr 0x67276,s)::t).
Proof.
 intros s0 s (k & [(MEM & SP & SI & DI & BP & RD & WR) DF] & AX & CX & DX & PATH & IN & NZ) t.
 pose proof (dns_skip_byte_bound s0 k) as CBOUND;repeat x86_step.
 all: match type of BC with _ = ?rhs=>change (N.lnot ((if getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+k)<?191 then 1 else 0).|(if (65+getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+k)) mod 256=?0 then 1 else 0)) 1=rhs) in BC end.
 all: rewrite (dns_class_flags _ CBOUND) in BC.
 - destruct (_<?192) eqn:CLASS in BC;[apply N.ltb_lt in CLASS|discriminate].
   unfold dns_skip_label;exists k;split.
   + unfold dns_skip_loaded,dns_skip_frame,ebx_save_frame;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
   + exact CLASS.
 - destruct (_<?192) eqn:CLASS in BC;[discriminate|apply N.ltb_ge in CLASS].
   unfold dns_skip_compression;exists k;split.
   + unfold dns_skip_loaded,dns_skip_frame,ebx_save_frame;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
   + exact CLASS.
Qed.
