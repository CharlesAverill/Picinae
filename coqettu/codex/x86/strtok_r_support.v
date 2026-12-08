(* Linked actual scanner calls and tokenizer cut-state predicates. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_stack i386_binary_call i386_string_span i386_accept_span i386_accept_stack i386_span_stack i386_span_outer i386_span_transport strspn_i386 strcspn_support strcspn_i386 memset_i386 strchrnul_i386 strchrnul_support strlen_i386 pc_thunk_bx_i386.

From Picinae.coqettu.codex.x86 Require Import i386_token_span.
From Picinae.coqettu.codex.x86 Require Import strtok_r_i386 strtok_r_memory strtok_r_second_memory strtok_r_result.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition strtok_r_scanners:=updateall2 strspn_i386 strcspn_linked.
Definition strtok_r_linked:=updateall2 strtok_r_i386 strtok_r_scanners.
Lemma strtok_r_scanners_accept:prog_subset strspn_i386 strtok_r_scanners.
Proof.
 intros s a insn H;unfold strtok_r_scanners,strcspn_linked,strchrnul_linked,updateall2,updateall,strspn_i386,strcspn_i386,memset_i386,strchrnul_i386,strlen_i386,pc_thunk_bx_i386 in *.
 destruct a as [|a];[discriminate|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try congruence).
Qed.
Lemma strtok_r_scanners_reject:prog_subset strcspn_linked strtok_r_scanners.
Proof. intros s a i H;unfold strtok_r_scanners,updateall2,updateall;rewrite H;reflexivity. Qed.
Lemma strtok_r_linked_scanners:prog_subset strtok_r_scanners strtok_r_linked.
Proof. intros s a i H;unfold strtok_r_linked,updateall2,updateall;rewrite H;reflexivity. Qed.
Lemma strtok_r_linked_caller:prog_subset strtok_r_i386 strtok_r_linked.
Proof.
 intros s a insn H;unfold strtok_r_linked,strtok_r_scanners,strcspn_linked,strchrnul_linked,updateall2,updateall,strtok_r_i386,strspn_i386,strcspn_i386,memset_i386,strchrnul_i386,strlen_i386,pc_thunk_bx_i386 in *.
 destruct a as [|a];[discriminate|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try congruence).
Qed.
Lemma strtok_r_linked_accept:prog_subset strspn_i386 strtok_r_linked.
Proof. intros s a i H;apply strtok_r_linked_scanners;apply strtok_r_scanners_accept;exact H. Qed.
Lemma strtok_r_linked_reject:prog_subset strcspn_linked strtok_r_linked.
Proof. intros s a i H;apply strtok_r_linked_scanners;apply strtok_r_scanners_reject;exact H. Qed.
Lemma strtok_r_linked_welltyped:welltyped_prog x86typctx strtok_r_linked.
Proof.
 intros s a;unfold strtok_r_linked,strtok_r_scanners,updateall2,updateall.
 destruct (strcspn_linked s a) as [[n i]|] eqn:C.
 - pose proof (strcspn_linked_welltyped s a) as WT;rewrite C in WT;exact WT.
 - destruct (strspn_i386 s a) as [[n i]|] eqn:A.
   + pose proof (strspn_i386.welltyped s a) as WT;rewrite A in WT;exact WT.
   + apply strtok_r_i386.welltyped.
Qed.
Definition strtok_r_initial s0 m depth s:=s V_MEM32=m /\s R_ESP=msub 32 (s0 R_ESP) depth /\s R_ESI=s0 R_ESI /\s R_EDI=s0 R_EDI /\s R_EBP=s0 R_EBP /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=s0 R_DF.
Definition strtok_r_resume s0 s:=s V_MEM32=strtok_r_m3 s0 /\s R_ESP=msub 32 (s0 R_ESP) 12 /\s R_EBX=0xb4f9c /\s R_EDI=s0 R_EDI /\s R_EBP=s0 R_EBP /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=s0 R_DF /\cdecl_arg s0=0.
Definition strtok_r_after_frame s0 p depth s:=span_outer_memory_frame s0 (s V_MEM32) /\strtok_r_saved s0 (s V_MEM32) /\
 s R_ESP=msub 32 (s0 R_ESP) depth /\s R_ESI=p /\s R_EBX=0xb4f9c /\s R_EDI=s0 R_EDI /\s R_EBP=s0 R_EBP /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=0.
Definition strtok_r_skip_count s0 s:=strtok_r_input s0<>0 /\exists skip,strtok_r_after_frame s0 (strtok_r_input s0) 28 s /\s R_EAX=skip /\accept_span_stop (s0 V_MEM32) (strtok_r_input s0) (binary_arg2 s0) skip.
Definition strtok_r_token_setup s0 s:=strtok_r_input s0<>0 /\exists skip,strtok_r_after_frame s0 (strtok_r_token s0 skip) 12 s /\
 accept_span_stop (s0 V_MEM32) (strtok_r_input s0) (binary_arg2 s0) skip /\getmem 32 LittleE 1 (s0 V_MEM32) (strtok_r_input s0+skip)<>0.
Definition strtok_r_second_before s0 s:=strtok_r_input s0<>0 /\exists skip seed,span_outer_memory_frame s0 seed /\strtok_r_saved s0 seed /\
 accept_span_stop (s0 V_MEM32) (strtok_r_input s0) (binary_arg2 s0) skip /\getmem 32 LittleE 1 (s0 V_MEM32) (strtok_r_input s0+skip)<>0 /\
 s V_MEM32=strtok_r_second_m2 s0 skip seed /\s R_ESP=msub 32 (s0 R_ESP) 28 /\s R_ESI=strtok_r_token s0 skip /\s R_EBX=0xb4f9c /\s R_EDI=s0 R_EDI /\s R_EBP=s0 R_EBP /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=0.
Definition strtok_r_token_count s0 s:=strtok_r_input s0<>0 /\exists skip count,strtok_r_after_frame s0 (strtok_r_token s0 skip) 28 s /\s R_EAX=count /\
 token_span (s0 V_MEM32) (strtok_r_input s0) (binary_arg2 s0) skip count.
Definition strtok_r_restore s0 s:=exists ret,strtok_r_result s0 ret (s V_MEM32) /\strtok_r_saved s0 (s V_MEM32) /\s R_ESP=msub 32 (s0 R_ESP) 12 /\s R_ESI=ret /\s R_EDI=s0 R_EDI /\s R_EBP=s0 R_EBP /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=s0 R_DF.
Definition strtok_r_post s0 s:=exists ret,cdecl_leaf_post (s0[V_MEM32:=s V_MEM32]) ret s /\s R_DF=s0 R_DF /\strtok_r_result s0 ret (s V_MEM32).
Definition strtok_r_invs s0 (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
 |0x764ae=>Some (s=s0)
 |0x764b0=>Some (strtok_r_initial s0 (strtok_r_m2 s0) 8 s)
 |0x764b5=>Some (strtok_r_initial s0 (strtok_r_m3 s0) 8 s /\s R_EBX=0x764b5)
 |0x76508=>Some (strtok_r_resume s0 s)
 |0x764c6=>Some (strtok_r_seed_frame s0 (strtok_r_m3 s0) 12 s /\strtok_r_input s0<>0)
 |0x764ce=>Some (strtok_r_seed_frame s0 (strtok_r_m5 s0) 28 s /\strtok_r_input s0<>0)
 |0x764d3=>Some (strtok_r_skip_count s0 s)
 |0x764dd=>Some (strtok_r_token_setup s0 s)
 |0x764e5=>Some (strtok_r_second_before s0 s)
 |0x764ea=>Some (strtok_r_token_count s0 s)
 |0x76500=>Some (strtok_r_restore s0 s)
 |0x76507=>Some (strtok_r_post s0 s)
 |_=>None end|_=>None end.
Definition strtok_r_exit:=at_address 0x76507.
Lemma strtok_r_original_skip:forall s0 sc k,strtok_r_pre s0 ->strtok_r_input s0<>0 ->strtok_r_seed_frame s0 (strtok_r_m6 s0) 32 sc ->
 accept_span_stop (sc V_MEM32) (cdecl_arg sc) (binary_arg2 sc) k ->accept_span_stop (s0 V_MEM32) (strtok_r_input s0) (binary_arg2 s0) k.
Proof.
 intros s0 sc k PRE NZ F STOP;pose proof (strtok_r_callee_args s0 sc F) as [P Q];rewrite P,Q,(proj1 F) in STOP.
 destruct (strtok_r_seed_prefix_reads s0 (strtok_r_m6 s0) PRE NZ (strtok_r_m6_frame s0)) as [INPUT DELIM].
 apply (accept_span_stop_back _ _ _ _ k INPUT DELIM STOP).
Qed.
Lemma strtok_r_accept_child_saved:forall s0 sc m,models x86typctx s0 ->strtok_r_seed_frame s0 (strtok_r_m6 s0) 32 sc ->accept_span_memory_frame sc m ->strtok_r_saved s0 m.
Proof.
 intros s0 sc m MDL (MEM & SP & SI & BX & DI & BP & RD & WR & DF) MF.
 pose proof (strtok_r_m6_saved s0 MDL) as [SAVEDSI SAVEDBX];unfold strtok_r_saved;split.
 - assert (ADDR:msub 32 (s0 R_ESP) 4=(28+sc R_ESP) mod 2^32) by (rewrite SP;psimpl;reflexivity).
   rewrite ADDR,getmem_mod_l;unfold accept_span_memory_frame,accept_span_table in MF;rewrite MF by (apply span_outer_above_avoids;clear;lia).
   rewrite MEM,SP;psimpl;exact SAVEDSI.
 - assert (ADDR:msub 32 (s0 R_ESP) 8=(24+sc R_ESP) mod 2^32) by (rewrite SP;psimpl;reflexivity).
   rewrite ADDR,getmem_mod_l;unfold accept_span_memory_frame,accept_span_table in MF;rewrite MF by (apply span_outer_above_avoids;clear;lia).
   rewrite MEM,SP;psimpl;exact SAVEDBX.
Qed.
Lemma strtok_r_accept_call_return:forall s0 sc m k x se,strtok_r_pre s0 ->strtok_r_seed_frame s0 (strtok_r_m6 s0) 32 sc ->accept_span_memory_frame sc m ->
 cdecl_returned (sc[V_MEM32:=m]) k x se ->se R_DF=0 ->x=Addr 0x764d3 /\strtok_r_after_frame s0 (strtok_r_input s0) 28 se /\se R_EAX=k.
Proof.
 intros s0 sc m k x se PRE F MF RETURN RDF.
 assert (SEED:span_outer_memory_frame s0 (sc V_MEM32)) by (rewrite (proj1 F);apply strtok_r_m6_frame).
 pose proof (strtok_r_accept_compose_frame s0 sc m (proj1 (proj2 F)) SEED MF) as OUTER.
 pose proof (strtok_r_accept_child_saved s0 sc m (proj1 PRE) F MF) as SAVED.
 pose proof (accept_span_above_read sc m 0 MF ltac:(clear;lia)) as RA;rewrite N.add_0_l in RA.
 destruct F as (MEM & SP & SI & BX & DI & BP & RD & WR & DF);unfold cdecl_returned in RETURN;psimpl in RETURN;rewrite RA,MEM,SP,SI,BX,DI,BP,RD,WR in RETURN.
 destruct RETURN as (PC & AX & ESP & MEMORY & EBX & ESI & EDI & EBP & READ & WRITE);unfold strtok_r_m6 in PC;rewrite getmem_setmem in PC by (clear;lia);split;[exact PC|];split;[|exact AX].
 unfold strtok_r_after_frame;rewrite MEMORY,ESP,ESI,EBX,EDI,EBP,READ,WRITE;psimpl;split;[exact OUTER|];split;[exact SAVED|];repeat split;first[exact RDF|reflexivity].
Qed.
