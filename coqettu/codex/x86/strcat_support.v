(* Linked append/strlen/strcpy/stpcpy program and caller cut states. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_copy_call i386_span_stack i386_common i386_calls i386_binary_call i386_strings strlen_i386 pc_thunk_bx_i386 strcpy_i386 stpcpy_i386 strcpy_support.
From Picinae.coqettu.codex.x86 Require Import strcat_i386 i386_append_memory strcat_memory strcat_copy_transport.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition strcat_children:=updateall2 pc_thunk_bx_i386 (updateall2 strlen_i386 strcpy_linked).
Definition strcat_linked:=updateall2 strcat_i386 strcat_children.
Lemma strcat_linked_caller:prog_subset strcat_i386 strcat_linked.
Proof.
 intros s a insn H;unfold strcat_linked,strcat_children,strcpy_linked,updateall2,updateall,strcat_i386,pc_thunk_bx_i386,strlen_i386,strcpy_i386,stpcpy_i386 in *.
 destruct a as [|a];[discriminate|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try congruence).
Qed.
Lemma strcat_linked_strlen:prog_subset strlen_i386 strcat_linked.
Proof.
 intros s a insn H;unfold strcat_linked,strcat_children,strcpy_linked,updateall2,updateall,strcat_i386,pc_thunk_bx_i386,strlen_i386,strcpy_i386,stpcpy_i386 in *.
 destruct a as [|a];[discriminate|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try congruence).
Qed.
Lemma strcat_linked_copy:prog_subset strcpy_linked strcat_linked.
Proof. intros s a i H;unfold strcat_linked,strcat_children,updateall2,updateall;rewrite H;reflexivity. Qed.
Lemma strcat_linked_welltyped:welltyped_prog x86typctx strcat_linked.
Proof.
 intros s a;unfold strcat_linked,strcat_children,updateall2,updateall.
 destruct (strcpy_linked s a) as [[n i]|] eqn:C.
 - pose proof (strcpy_linked_welltyped s a) as WT;rewrite C in WT;exact WT.
 - destruct (strlen_i386 s a) as [[n i]|] eqn:L.
   + pose proof (strlen_i386.welltyped s a) as WT;rewrite L in WT;exact WT.
   + destruct (pc_thunk_bx_i386 s a) as [[n i]|] eqn:T.
     * pose proof (pc_thunk_bx_i386.welltyped s a) as WT;rewrite T in WT;exact WT.
     * apply strcat_i386.welltyped.
Qed.
Theorem strcat_preserves_df:forall_endstates strcat_linked (fun _ s _ s'=>s R_DF=s' R_DF).
Proof. apply noassign_prog_same;prove_noassign. Qed.
Definition strcat_initial s0 m depth s:=s V_MEM32=m /\s R_ESP=msub 32 (s0 R_ESP) depth /\s R_ESI=s0 R_ESI /\s R_EDI=s0 R_EDI /\s R_EBP=s0 R_EBP /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=s0 R_DF.
Definition strcat_length_count s0 s:=exists d,strcat_frame s0 (strcat_m5 s0) 28 s /\s R_EAX=d /\first_nul (s0 V_MEM32) (cdecl_arg s0) d.
Definition strcat_copy_before s0 s:=exists d,strcat_frame s0 (strcat_copy_m2 s0 d) 28 s /\first_nul (s0 V_MEM32) (cdecl_arg s0) d.
Definition strcat_copied s0 s:=exists d k,strcat_frame s0 (strcat_endmem s0 d k) 28 s /\first_nul (s0 V_MEM32) (cdecl_arg s0) d /\first_nul (s0 V_MEM32) (binary_arg2 s0) k.
Definition strcat_post s0 s:=exists d k,first_nul (s0 V_MEM32) (cdecl_arg s0) d /\first_nul (s0 V_MEM32) (binary_arg2 s0) k /\
 cdecl_leaf_post (s0[V_MEM32:=strcat_endmem s0 d k]) (cdecl_arg s0) s /\s R_DF=s0 R_DF.
Definition strcat_invs s0 (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
 |0x7602e=>Some (s=s0)
 |0x76030=>Some (strcat_initial s0 (strcat_m2 s0) 8 s)
 |0x76035=>Some (strcat_initial s0 (strcat_m3 s0) 8 s /\s R_EBX=0x76035)
 |0x76043=>Some (strcat_frame s0 (strcat_m4 s0) 28 s)
 |0x76048=>Some (strcat_length_count s0 s)
 |0x76051=>Some (strcat_copy_before s0 s)
 |0x76056=>Some (strcat_copied s0 s)
 |0x7605d=>Some (strcat_post s0 s)
 |_=>None end|_=>None end.
Definition strcat_exit:=at_address 0x7605d.
Lemma strcat_length_return:forall s0 sc k x se,strcat_frame s0 (strcat_m5 s0) 32 sc ->cdecl_returned sc k x se ->se R_DF=s0 R_DF ->
 x=Addr 0x76048 /\strcat_frame s0 (strcat_m5 s0) 28 se /\se R_EAX=k.
Proof.
 intros s0 sc k x se (MEM & SP & SI & BX & DI & BP & RD & WR & DF) RETURN RDF;unfold cdecl_returned in RETURN;rewrite MEM,SP,SI,BX,DI,BP,RD,WR in RETURN.
 destruct RETURN as (PC & AX & ESP & MEMORY & EBX & ESI & EDI & EBP & READ & WRITE).
 unfold strcat_m5 in PC;rewrite getmem_setmem in PC by (clear;lia);split;[exact PC|];split;[|exact AX].
 unfold strcat_frame;rewrite MEMORY,ESP,ESI,EBX,EDI,EBP,READ,WRITE;psimpl;repeat split;first[exact RDF|reflexivity].
Qed.
Lemma strcat_copy_return:forall s0 d sc k x se,append_pre s0 ->first_nul (s0 V_MEM32) (cdecl_arg s0) d ->
 strcat_frame s0 (strcat_copy_m3 s0 d) 32 sc ->first_nul (sc V_MEM32) (binary_arg2 sc) k ->
 cdecl_returned (sc[V_MEM32:=strcpy_endmem sc k]) (cdecl_arg sc) x se ->se R_DF=s0 R_DF ->
 x=Addr 0x76056 /\strcat_frame s0 (strcat_endmem s0 d k) 28 se /\first_nul (s0 V_MEM32) (binary_arg2 s0) k.
Proof.
 intros s0 d sc k x se PRE FIRST F SF RETURN RDF.
 pose proof (strcat_copy_original_first s0 d sc k PRE FIRST F SF) as ORIGINAL.
 pose proof (strcat_copy_endmem s0 d sc k PRE FIRST F (proj1 (proj2 SF))) as MM.
 assert (RA:getmem 32 LittleE 4 (strcat_endmem s0 d k) (sc R_ESP)=0x76056).
 { rewrite (proj1 (proj2 F));unfold strcat_endmem;rewrite append_endmem_slot by (try assumption;try exact (proj1 (proj2 ORIGINAL));clear;lia).
   unfold strcat_copy_seed;rewrite !span_saved_word_frame by (clear;lia).
   unfold strcat_copy_m3;rewrite getmem_setmem by (clear;lia);reflexivity. }
 destruct F as (MEM & SP & SI & BX & DI & BP & RD & WR & DF).
 unfold cdecl_returned in RETURN;simpl_stores in RETURN;rewrite MM,RA,SP,SI,BX,DI,BP,RD,WR in RETURN.
 destruct RETURN as (PC & AX & ESP & MEMORY & EBX & ESI & EDI & EBP & READ & WRITE);split;[exact PC|];split;[|exact ORIGINAL].
 unfold strcat_frame;rewrite MEMORY,ESP,ESI,EBX,EDI,EBP,READ,WRITE;psimpl;repeat split;first[exact RDF|reflexivity].
Qed.
