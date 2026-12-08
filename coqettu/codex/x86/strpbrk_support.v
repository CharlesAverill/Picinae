(* strpbrk: original-memory first accept-member pointer, actual span callee. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_deep_stack i386_stack4 i386_unary_call i386_binary_call i386_calls i386_strings i386_memory i386_string_span i386_span_stack strcspn_i386 strcspn_support strcspn_proof memset_i386 strchrnul_i386 strchrnul_support strlen_i386 pc_thunk_bx_i386.
From Picinae.coqettu.codex.x86 Require Import i386_span_outer strpbrk_i386.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition strpbrk_linked:=updateall2 strpbrk_i386 strcspn_linked.
Lemma strpbrk_linked_caller:prog_subset strpbrk_i386 strpbrk_linked.
Proof.
 intros s a insn H;unfold strpbrk_linked,strcspn_linked,strchrnul_linked,updateall2,updateall,strpbrk_i386,strcspn_i386,memset_i386,strchrnul_i386,strlen_i386,pc_thunk_bx_i386 in *.
 destruct a as [|a];[discriminate|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try congruence).
Qed.
Lemma strpbrk_linked_callee:prog_subset strcspn_linked strpbrk_linked.
Proof. intros s a insn H;unfold strpbrk_linked,updateall2,updateall;rewrite H;reflexivity. Qed.
Theorem strpbrk_linked_welltyped:welltyped_prog x86typctx strpbrk_linked.
Proof.
 intros s a;unfold strpbrk_linked,updateall2,updateall;destruct (strcspn_linked s a) as [[sz q]|] eqn:C.
 - pose proof (strcspn_linked_welltyped s a) as WT;rewrite C in WT;exact WT.
 - apply strpbrk_i386.welltyped.
Qed.
Definition strpbrk_got:N:=0xb4f9c.
Definition strpbrk_m1:=unary_m1.
Definition strpbrk_m2 (s0:store):=unary_m2 s0 0x7638b.
Definition strpbrk_m4 (s0:store):=binary_m4 s0 0x7638b.
Definition strpbrk_m5 (s0:store):=binary_entry_memory s0 0x7638b 0x763a1.
Definition strpbrk_pre:=span_outer_pre.
Definition strpbrk_value s0 k:=if getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+k)=?0 then 0 else (cdecl_arg s0+k) mod 2^32.
Definition strpbrk_result s0 value:=exists k,string_span_stop (s0 V_MEM32) (cdecl_arg s0) (binary_arg2 s0) k /\value=strpbrk_value s0 k.
Definition strpbrk_call_frame s0 m depth s:=unary_frame s0 m depth s /\s R_DF=0.
Definition strpbrk_after_frame s0 depth s:=span_outer_memory_frame s0 (s V_MEM32) /\
 getmem 32 LittleE 4 (s V_MEM32) (msub 32 (s0 R_ESP) 4)=s0 R_EBX /\s R_ESP=msub 32 (s0 R_ESP) depth /\
 s R_ESI=s0 R_ESI /\s R_EDI=s0 R_EDI /\s R_EBP=s0 R_EBP /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=0.
Definition strpbrk_count s0 s:=exists k,strpbrk_after_frame s0 28 s /\s R_EAX=k /\string_span_stop (s0 V_MEM32) (cdecl_arg s0) (binary_arg2 s0) k.
Definition strpbrk_restore s0 s:=strpbrk_after_frame s0 12 s /\strpbrk_result s0 (s R_EAX).
Definition strpbrk_post s0 s:=span_outer_memory_frame s0 (s V_MEM32) /\cdecl_leaf_frame (s0[V_MEM32:=s V_MEM32]) s /\s R_DF=0 /\strpbrk_result s0 (s R_EAX).
Definition strpbrk_invs s0 (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
 |0x76385=>Some (s=s0)
 |0x76386=>Some (strpbrk_call_frame s0 (strpbrk_m1 s0) 4 s)
 |0x7638b=>Some (strpbrk_call_frame s0 (strpbrk_m2 s0) 4 s /\s R_EBX=0x7638b)
 |0x7639c=>Some (strpbrk_call_frame s0 (strpbrk_m4 s0) 28 s /\s R_EBX=strpbrk_got)
 |0x763a1=>Some (strpbrk_count s0 s)
 |0x763ad=>Some (strpbrk_restore s0 s)
 |0x763b1=>Some (strpbrk_post s0 s)
 |_=>None end|_=>None end.
Definition strpbrk_exit:=at_address 0x763b1.
Lemma strpbrk_callee_pre:forall s0 sc,strpbrk_pre s0 ->models x86typctx sc ->strpbrk_call_frame s0 (strpbrk_m5 s0) 32 sc ->span_pre sc.
Proof.
 intros s0 sc PRE MDL [F DF];pose proof (binary_callee_args s0 0x7638b 0x763a1 sc F) as [P Q].
 pose proof PRE as (_ & DF0 & INPUT & REJECT);pose proof (span_outer_entry_frame s0 0x7638b 0x763a1) as FRAME.
 split;[exact MDL|];split;[exact DF|];split.
 - intros k PREFIX;rewrite P,(proj1 F) in PREFIX.
   assert (ORIG:nonzero_prefix (s0 V_MEM32) (cdecl_arg s0) k).
   { apply (span_outer_prefix_back s0 (strpbrk_m5 s0) (cdecl_arg s0) k);[intros;apply span_outer_input_byte_avoids;assumption|exact FRAME|exact PREFIX]. }
   unfold span_input_avoids,span_window;rewrite P,(proj1 (proj2 F));psimpl.
   eapply descending_stack_subregion with (total:=144);[clear;lia|clear;lia|apply INPUT;exact ORIG].
 - intros r PREFIX;rewrite Q,(proj1 F) in PREFIX.
   pose proof (span_outer_prefix_back s0 (strpbrk_m5 s0) (binary_arg2 s0) r REJECT FRAME PREFIX) as ORIG.
   unfold span_input_avoids,span_window;rewrite Q,(proj1 (proj2 F));psimpl.
   eapply descending_stack_subregion with (total:=144);[clear;lia|clear;lia|apply REJECT;exact ORIG].
Qed.
Lemma strpbrk_original_stop:forall s0 sc k,strpbrk_pre s0 ->strpbrk_call_frame s0 (strpbrk_m5 s0) 32 sc ->
 string_span_stop (sc V_MEM32) (cdecl_arg sc) (binary_arg2 sc) k ->string_span_stop (s0 V_MEM32) (cdecl_arg s0) (binary_arg2 s0) k.
Proof.
 intros s0 sc k PRE [F DF] STOP;pose proof (binary_callee_args s0 0x7638b 0x763a1 sc F) as [P Q];rewrite P,Q,(proj1 F) in STOP.
 apply (span_outer_stop_back s0 (strpbrk_m5 s0) k PRE (span_outer_entry_frame s0 0x7638b 0x763a1) STOP).
Qed.
Lemma strpbrk_call_return:forall s0 sc m k x se,strpbrk_pre s0 ->strpbrk_call_frame s0 (strpbrk_m5 s0) 32 sc ->sc R_EBX=strpbrk_got ->
 span_memory_frame sc m ->cdecl_returned (sc[V_MEM32:=m]) k x se ->se R_DF=0 ->
 x=Addr 0x763a1 /\strpbrk_after_frame s0 28 se /\se R_EAX=k.
Proof.
 intros s0 sc m k x se PRE [F DF] BX MF RETURN RDF.
 pose proof (span_outer_child_frame s0 0x7638b 0x763a1 sc m F MF) as OUTER.
 pose proof (span_outer_child_saved s0 0x7638b 0x763a1 sc m F MF ((proj1 PRE) R_EBX 32 eq_refl)) as SAVED.
 pose proof (span_above_read sc m 0 MF ltac:(clear;lia)) as RA;rewrite N.add_0_l in RA.
 destruct F as (MEM & SP & SI & DI & BP & RD & WR);unfold cdecl_returned in RETURN;psimpl in RETURN.
 rewrite RA,MEM,SP,BX,SI,DI,BP,RD,WR in RETURN.
 destruct RETURN as (PC & AX & ESP & MEMORY & EBX & ESI & EDI & EBP & READ & WRITE).
 unfold strpbrk_m5 in PC;rewrite binary_call_address in PC;split;[exact PC|];split;[|exact AX].
 unfold strpbrk_after_frame;rewrite MEMORY,ESP,ESI,EDI,EBP,READ,WRITE;psimpl;repeat split;first[exact OUTER|exact SAVED|exact RDF|reflexivity].
Qed.
