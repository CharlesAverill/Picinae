(* Linked strsep scanner, original stop result and caller cut states. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_binary_call i386_calls i386_span_outer i386_span_stack i386_string_span strcspn_support strcspn_i386 memset_i386 strchrnul_i386 strchrnul_support strlen_i386 pc_thunk_bx_i386.
From Picinae.coqettu.codex.x86 Require Import i386_span_transport strsep_i386 strsep_memory strsep_result.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition strsep_linked:=updateall2 strsep_i386 strcspn_linked.
Lemma strsep_linked_caller:prog_subset strsep_i386 strsep_linked.
Proof.
 intros s a insn H;unfold strsep_linked,strcspn_linked,strchrnul_linked,updateall2,updateall,strsep_i386,strcspn_i386,memset_i386,strchrnul_i386,strlen_i386,pc_thunk_bx_i386 in *.
 destruct a as [|a];[discriminate|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try congruence).
Qed.
Lemma strsep_linked_callee:prog_subset strcspn_linked strsep_linked.
Proof. intros s a insn H;unfold strsep_linked,updateall2,updateall;rewrite H;reflexivity. Qed.
Lemma strsep_linked_welltyped:welltyped_prog x86typctx strsep_linked.
Proof.
 intros s a;unfold strsep_linked,updateall2,updateall;destruct (strcspn_linked s a) as [[sz q]|] eqn:C.
 - pose proof (strcspn_linked_welltyped s a) as WT;rewrite C in WT;exact WT.
 - apply strsep_i386.welltyped.
Qed.
Definition strsep_initial s0 m depth s:=s V_MEM32=m /\s R_ESP=msub 32 (s0 R_ESP) depth /\s R_ESI=s0 R_ESI /\s R_EDI=s0 R_EDI /\s R_EBP=s0 R_EBP /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=s0 R_DF.
Definition strsep_after_frame s0 depth s:=span_outer_memory_frame s0 (s V_MEM32) /\strsep_saved s0 (s V_MEM32) /\s R_ESP=msub 32 (s0 R_ESP) depth /\s R_ESI=strsep_input s0 /\s R_EBX=0xb4f9c /\s R_EDI=s0 R_EDI /\s R_EBP=s0 R_EBP /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=0.
Definition strsep_count s0 s:=strsep_input s0<>0 /\exists k,strsep_after_frame s0 28 s /\s R_EAX=k /\string_span_stop (s0 V_MEM32) (strsep_input s0) (binary_arg2 s0) k.
Definition strsep_restore s0 s:=strsep_result s0 (s V_MEM32) /\strsep_saved s0 (s V_MEM32) /\s R_ESP=msub 32 (s0 R_ESP) 12 /\s R_ESI=strsep_input s0 /\s R_EDI=s0 R_EDI /\s R_EBP=s0 R_EBP /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=s0 R_DF.
Definition strsep_post s0 s:=cdecl_leaf_post (s0[V_MEM32:=s V_MEM32]) (strsep_input s0) s /\s R_DF=s0 R_DF /\strsep_result s0 (s V_MEM32).
Definition strsep_invs s0 (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
 |0x763e7=>Some (s=s0)
 |0x763e9=>Some (strsep_initial s0 (strsep_m2 s0) 8 s)
 |0x763ee=>Some (strsep_initial s0 (strsep_m3 s0) 8 s /\s R_EBX=0x763ee)
 |0x76401=>Some (strsep_seed_frame s0 (strsep_m3 s0) 12 s /\strsep_input s0<>0)
 |0x76409=>Some (strsep_seed_frame s0 (strsep_m5 s0) 28 s /\strsep_input s0<>0)
 |0x7640e=>Some (strsep_count s0 s)
 |0x76426=>Some (strsep_restore s0 s)
 |0x7642d=>Some (strsep_post s0 s)
 |_=>None end|_=>None end.
Definition strsep_exit:=at_address 0x7642d.
Lemma strsep_original_stop:forall s0 sc k,strsep_pre s0 ->strsep_input s0<>0 ->strsep_seed_frame s0 (strsep_m6 s0) 32 sc ->
 string_span_stop (sc V_MEM32) (cdecl_arg sc) (binary_arg2 sc) k ->string_span_stop (s0 V_MEM32) (strsep_input s0) (binary_arg2 s0) k.
Proof.
 intros s0 sc k PRE NZ F STOP;pose proof (strsep_callee_args s0 sc F) as [P Q];rewrite P,Q,(proj1 F) in STOP.
 destruct (strsep_seed_prefix_reads s0 (strsep_m6 s0) PRE NZ (strsep_m6_frame s0)) as [INPUT REJECT];apply (span_stop_transport _ _ _ _ k INPUT REJECT STOP).
Qed.
Lemma strsep_child_saved:forall s0 sc m,models x86typctx s0 ->strsep_seed_frame s0 (strsep_m6 s0) 32 sc ->span_memory_frame sc m ->strsep_saved s0 m.
Proof.
 intros s0 sc m MDL (MEM & SP & SI & BX & DI & BP & RD & WR & DF) MF.
 pose proof (strsep_m6_saved s0 MDL) as [SAVEDSI SAVEDBX];unfold strsep_saved;split.
 - assert (ADDR:msub 32 (s0 R_ESP) 4=(28+sc R_ESP) mod 2^32) by (rewrite SP;psimpl;reflexivity).
   rewrite ADDR,getmem_mod_l;unfold span_memory_frame,span_window in MF;rewrite MF by (apply span_outer_above_avoids;clear;lia).
   rewrite MEM,SP;psimpl;exact SAVEDSI.
 - assert (ADDR:msub 32 (s0 R_ESP) 8=(24+sc R_ESP) mod 2^32) by (rewrite SP;psimpl;reflexivity).
   rewrite ADDR,getmem_mod_l;unfold span_memory_frame,span_window in MF;rewrite MF by (apply span_outer_above_avoids;clear;lia).
   rewrite MEM,SP;psimpl;exact SAVEDBX.
Qed.
Lemma strsep_call_return:forall s0 sc m k x se,strsep_pre s0 ->strsep_seed_frame s0 (strsep_m6 s0) 32 sc ->span_memory_frame sc m ->
 cdecl_returned (sc[V_MEM32:=m]) k x se ->se R_DF=0 ->x=Addr 0x7640e /\strsep_after_frame s0 28 se /\se R_EAX=k.
Proof.
 intros s0 sc m k x se PRE F MF RETURN RDF.
 assert (SEED:span_outer_memory_frame s0 (sc V_MEM32)) by (rewrite (proj1 F);apply strsep_m6_frame).
 pose proof (span_outer_compose_frame s0 sc m (proj1 (proj2 F)) SEED MF) as OUTER.
 pose proof (strsep_child_saved s0 sc m (proj1 PRE) F MF) as SAVED.
 pose proof (span_above_read sc m 0 MF ltac:(clear;lia)) as RA;rewrite N.add_0_l in RA.
 destruct F as (MEM & SP & SI & BX & DI & BP & RD & WR & DF);unfold cdecl_returned in RETURN;psimpl in RETURN;rewrite RA,MEM,SP,SI,BX,DI,BP,RD,WR in RETURN.
 destruct RETURN as (PC & AX & ESP & MEMORY & EBX & ESI & EDI & EBP & READ & WRITE);unfold strsep_m6 in PC;rewrite getmem_setmem in PC by (clear;lia);split;[exact PC|];split;[|exact AX].
 unfold strsep_after_frame;rewrite MEMORY,ESP,ESI,EBX,EDI,EBP,READ,WRITE;psimpl;split;[exact OUTER|];split;[exact SAVED|];repeat split;first[exact RDF|reflexivity].
Qed.
