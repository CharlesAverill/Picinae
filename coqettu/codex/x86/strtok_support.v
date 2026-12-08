(* Linked actual scanner calls and tokenizer cut-state predicates. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_stack i386_binary_call i386_string_span i386_accept_span i386_accept_stack i386_span_stack i386_span_outer i386_span_transport strspn_i386 strcspn_support strcspn_i386 memset_i386 strchrnul_i386 strchrnul_support strlen_i386 pc_thunk_bx_i386.
From Picinae.coqettu.codex.x86 Require Import strtok_i386 i386_token_span strtok_memory strtok_second_memory strtok_result.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition strtok_scanners:=updateall2 strspn_i386 strcspn_linked.
Definition strtok_linked:=updateall2 strtok_i386 strtok_scanners.
Lemma strtok_scanners_accept:prog_subset strspn_i386 strtok_scanners.
Proof.
 intros s a insn H;unfold strtok_scanners,strcspn_linked,strchrnul_linked,updateall2,updateall,strspn_i386,strcspn_i386,memset_i386,strchrnul_i386,strlen_i386,pc_thunk_bx_i386 in *.
 destruct a as [|a];[discriminate|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try congruence).
Qed.
Lemma strtok_scanners_reject:prog_subset strcspn_linked strtok_scanners.
Proof. intros s a i H;unfold strtok_scanners,updateall2,updateall;rewrite H;reflexivity. Qed.
Lemma strtok_linked_scanners:prog_subset strtok_scanners strtok_linked.
Proof. intros s a i H;unfold strtok_linked,updateall2,updateall;rewrite H;reflexivity. Qed.
Lemma strtok_linked_caller:prog_subset strtok_i386 strtok_linked.
Proof.
 intros s a insn H;unfold strtok_linked,strtok_scanners,strcspn_linked,strchrnul_linked,updateall2,updateall,strtok_i386,strspn_i386,strcspn_i386,memset_i386,strchrnul_i386,strlen_i386,pc_thunk_bx_i386 in *.
 destruct a as [|a];[discriminate|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try congruence).
Qed.
Lemma strtok_linked_accept:prog_subset strspn_i386 strtok_linked.
Proof. intros s a i H;apply strtok_linked_scanners;apply strtok_scanners_accept;exact H. Qed.
Lemma strtok_linked_reject:prog_subset strcspn_linked strtok_linked.
Proof. intros s a i H;apply strtok_linked_scanners;apply strtok_scanners_reject;exact H. Qed.
Lemma strtok_linked_welltyped:welltyped_prog x86typctx strtok_linked.
Proof.
 intros s a;unfold strtok_linked,strtok_scanners,updateall2,updateall.
 destruct (strcspn_linked s a) as [[n i]|] eqn:C.
 - pose proof (strcspn_linked_welltyped s a) as WT;rewrite C in WT;exact WT.
 - destruct (strspn_i386 s a) as [[n i]|] eqn:A.
   + pose proof (strspn_i386.welltyped s a) as WT;rewrite A in WT;exact WT.
   + apply strtok_i386.welltyped.
Qed.
Definition strtok_initial s0 m depth s:=s V_MEM32=m /\s R_ESP=msub 32 (s0 R_ESP) depth /\s R_ESI=s0 R_ESI /\s R_EDI=s0 R_EDI /\s R_EBP=s0 R_EBP /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=s0 R_DF.
Definition strtok_resume s0 s:=s V_MEM32=strtok_m3 s0 /\s R_ESP=msub 32 (s0 R_ESP) 12 /\s R_EBX=0xb4f9c /\s R_EDI=s0 R_EDI /\s R_EBP=s0 R_EBP /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=s0 R_DF /\cdecl_arg s0=0.
Definition strtok_after_frame s0 p depth s:=span_outer_memory_frame s0 (s V_MEM32) /\strtok_saved s0 (s V_MEM32) /\
 s R_ESP=msub 32 (s0 R_ESP) depth /\s R_ESI=p /\s R_EBX=0xb4f9c /\s R_EDI=s0 R_EDI /\s R_EBP=s0 R_EBP /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=0.
Definition strtok_skip_count s0 s:=strtok_input s0<>0 /\exists skip,strtok_after_frame s0 (strtok_input s0) 28 s /\s R_EAX=skip /\accept_span_stop (s0 V_MEM32) (strtok_input s0) (binary_arg2 s0) skip.
Definition strtok_token_setup s0 s:=strtok_input s0<>0 /\exists skip,strtok_after_frame s0 (strtok_token s0 skip) 12 s /\
 accept_span_stop (s0 V_MEM32) (strtok_input s0) (binary_arg2 s0) skip /\getmem 32 LittleE 1 (s0 V_MEM32) (strtok_input s0+skip)<>0.
Definition strtok_second_before s0 s:=strtok_input s0<>0 /\exists skip seed,span_outer_memory_frame s0 seed /\strtok_saved s0 seed /\
 accept_span_stop (s0 V_MEM32) (strtok_input s0) (binary_arg2 s0) skip /\getmem 32 LittleE 1 (s0 V_MEM32) (strtok_input s0+skip)<>0 /\
 s V_MEM32=strtok_second_m2 s0 skip seed /\s R_ESP=msub 32 (s0 R_ESP) 28 /\s R_ESI=strtok_token s0 skip /\s R_EBX=0xb4f9c /\s R_EDI=s0 R_EDI /\s R_EBP=s0 R_EBP /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=0.
Definition strtok_token_count s0 s:=strtok_input s0<>0 /\exists skip count,strtok_after_frame s0 (strtok_token s0 skip) 28 s /\s R_EAX=count /\
 token_span (s0 V_MEM32) (strtok_input s0) (binary_arg2 s0) skip count.
Definition strtok_restore s0 s:=exists ret,strtok_result s0 ret (s V_MEM32) /\strtok_saved s0 (s V_MEM32) /\s R_ESP=msub 32 (s0 R_ESP) 12 /\s R_ESI=ret /\s R_EDI=s0 R_EDI /\s R_EBP=s0 R_EBP /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=s0 R_DF.
Definition strtok_post s0 s:=exists ret,cdecl_leaf_post (s0[V_MEM32:=s V_MEM32]) ret s /\s R_DF=s0 R_DF /\strtok_result s0 ret (s V_MEM32).
Definition strtok_invs s0 (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
 |0x7642e=>Some (s=s0)
 |0x76430=>Some (strtok_initial s0 (strtok_m2 s0) 8 s)
 |0x76435=>Some (strtok_initial s0 (strtok_m3 s0) 8 s /\s R_EBX=0x76435)
 |0x76488=>Some (strtok_resume s0 s)
 |0x76446=>Some (strtok_seed_frame s0 (strtok_m3 s0) 12 s /\strtok_input s0<>0)
 |0x7644e=>Some (strtok_seed_frame s0 (strtok_m5 s0) 28 s /\strtok_input s0<>0)
 |0x76453=>Some (strtok_skip_count s0 s)
 |0x7645d=>Some (strtok_token_setup s0 s)
 |0x76465=>Some (strtok_second_before s0 s)
 |0x7646a=>Some (strtok_token_count s0 s)
 |0x76480=>Some (strtok_restore s0 s)
 |0x76487=>Some (strtok_post s0 s)
 |_=>None end|_=>None end.
Definition strtok_exit:=at_address 0x76487.
Lemma strtok_original_skip:forall s0 sc k,strtok_pre s0 ->strtok_input s0<>0 ->strtok_seed_frame s0 (strtok_m6 s0) 32 sc ->
 accept_span_stop (sc V_MEM32) (cdecl_arg sc) (binary_arg2 sc) k ->accept_span_stop (s0 V_MEM32) (strtok_input s0) (binary_arg2 s0) k.
Proof.
 intros s0 sc k PRE NZ F STOP;pose proof (strtok_callee_args s0 sc F) as [P Q];rewrite P,Q,(proj1 F) in STOP.
 destruct (strtok_seed_prefix_reads s0 (strtok_m6 s0) PRE NZ (strtok_m6_frame s0)) as [INPUT DELIM].
 apply (accept_span_stop_back _ _ _ _ k INPUT DELIM STOP).
Qed.
Lemma strtok_accept_child_saved:forall s0 sc m,models x86typctx s0 ->strtok_seed_frame s0 (strtok_m6 s0) 32 sc ->accept_span_memory_frame sc m ->strtok_saved s0 m.
Proof.
 intros s0 sc m MDL (MEM & SP & SI & BX & DI & BP & RD & WR & DF) MF.
 pose proof (strtok_m6_saved s0 MDL) as [SAVEDSI SAVEDBX];unfold strtok_saved;split.
 - assert (ADDR:msub 32 (s0 R_ESP) 4=(28+sc R_ESP) mod 2^32) by (rewrite SP;psimpl;reflexivity).
   rewrite ADDR,getmem_mod_l;unfold accept_span_memory_frame,accept_span_table in MF;rewrite MF by (apply span_outer_above_avoids;clear;lia).
   rewrite MEM,SP;psimpl;exact SAVEDSI.
 - assert (ADDR:msub 32 (s0 R_ESP) 8=(24+sc R_ESP) mod 2^32) by (rewrite SP;psimpl;reflexivity).
   rewrite ADDR,getmem_mod_l;unfold accept_span_memory_frame,accept_span_table in MF;rewrite MF by (apply span_outer_above_avoids;clear;lia).
   rewrite MEM,SP;psimpl;exact SAVEDBX.
Qed.
Lemma strtok_accept_call_return:forall s0 sc m k x se,strtok_pre s0 ->strtok_seed_frame s0 (strtok_m6 s0) 32 sc ->accept_span_memory_frame sc m ->
 cdecl_returned (sc[V_MEM32:=m]) k x se ->se R_DF=0 ->x=Addr 0x76453 /\strtok_after_frame s0 (strtok_input s0) 28 se /\se R_EAX=k.
Proof.
 intros s0 sc m k x se PRE F MF RETURN RDF.
 assert (SEED:span_outer_memory_frame s0 (sc V_MEM32)) by (rewrite (proj1 F);apply strtok_m6_frame).
 pose proof (strtok_accept_compose_frame s0 sc m (proj1 (proj2 F)) SEED MF) as OUTER.
 pose proof (strtok_accept_child_saved s0 sc m (proj1 PRE) F MF) as SAVED.
 pose proof (accept_span_above_read sc m 0 MF ltac:(clear;lia)) as RA;rewrite N.add_0_l in RA.
 destruct F as (MEM & SP & SI & BX & DI & BP & RD & WR & DF);unfold cdecl_returned in RETURN;psimpl in RETURN;rewrite RA,MEM,SP,SI,BX,DI,BP,RD,WR in RETURN.
 destruct RETURN as (PC & AX & ESP & MEMORY & EBX & ESI & EDI & EBP & READ & WRITE);unfold strtok_m6 in PC;rewrite getmem_setmem in PC by (clear;lia);split;[exact PC|];split;[|exact AX].
 unfold strtok_after_frame;rewrite MEMORY,ESP,ESI,EBX,EDI,EBP,READ,WRITE;psimpl;split;[exact OUTER|];split;[exact SAVED|];repeat split;first[exact RDF|reflexivity].
Qed.
