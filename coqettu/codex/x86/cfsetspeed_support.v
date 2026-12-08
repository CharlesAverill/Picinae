(* Both-speed setter: linked programs and exact caller cut states. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_deep_stack i386_unary_call i386_binary_call i386_calls pc_thunk_bx_i386.
From Picinae.coqettu.codex.x86 Require Import i386_termios_speed cfsetspeed_memory cfsetspeed_i386 cfsetispeed_i386 cfsetospeed_i386 __errno_location_i386 cfsetispeed_support cfsetospeed_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition cfsetspeed_linked:=updateall2 cfsetspeed_i386 (updateall2 pc_thunk_bx_i386 (updateall2 cfsetospeed_linked cfsetispeed_linked)).
Lemma cfsetspeed_linked_caller:prog_subset cfsetspeed_i386 cfsetspeed_linked.
Proof.
 intros s a insn H;unfold cfsetspeed_linked,cfsetospeed_linked,cfsetispeed_linked,updateall2,updateall,cfsetspeed_i386,pc_thunk_bx_i386,cfsetospeed_i386,cfsetispeed_i386,__errno_location_i386 in *.
 destruct a as [|a];[discriminate|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try congruence).
Qed.
Lemma cfsetspeed_linked_output:prog_subset cfsetospeed_linked cfsetspeed_linked.
Proof.
 intros s a insn H;unfold cfsetspeed_linked,cfsetospeed_linked,cfsetispeed_linked,updateall2,updateall,cfsetspeed_i386,pc_thunk_bx_i386,cfsetospeed_i386,cfsetispeed_i386,__errno_location_i386 in *.
 destruct a as [|a];[discriminate|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try congruence).
Qed.
Lemma cfsetspeed_linked_input:prog_subset cfsetispeed_linked cfsetspeed_linked.
Proof. intros s a insn H;unfold cfsetspeed_linked,updateall2,updateall;rewrite H;reflexivity. Qed.
Lemma cfsetspeed_linked_welltyped:welltyped_prog x86typctx cfsetspeed_linked.
Proof.
 intros s a;unfold cfsetspeed_linked,updateall2,updateall.
 destruct (cfsetispeed_linked s a) as [[sz q]|] eqn:I.
 - pose proof (cfsetispeed_linked_welltyped s a) as WT;rewrite I in WT;exact WT.
 - destruct (cfsetospeed_linked s a) as [[sz q]|] eqn:O.
   + pose proof (cfsetospeed_linked_welltyped s a) as WT;rewrite O in WT;exact WT.
   + destruct (pc_thunk_bx_i386 s a) as [[sz q]|] eqn:P.
     * pose proof (pc_thunk_bx_i386.welltyped s a) as WT;rewrite P in WT;exact WT.
     * apply cfsetspeed_i386.welltyped.
Qed.
Definition cfsetspeed_first_result s0 s:=unary_frame s0 (cfsetspeed_first_memory s0) 44 s /\s R_EBX=cfsetspeed_got /\s R_DF=s0 R_DF /\s R_EAX=termios_result s0.
Definition cfsetspeed_before_second s0 s:=unary_frame s0 (cfsetspeed_first_memory s0) 28 s /\s R_EBX=cfsetspeed_got /\s R_DF=s0 R_DF /\s R_EAX=0 /\s R_EDX=0 /\termios_speed_valid s0.
Definition cfsetspeed_second_result s0 s:=unary_frame s0 (cfsetspeed_second_memory s0) 44 s /\s R_EBX=cfsetspeed_got /\s R_DF=s0 R_DF /\termios_speed_valid s0.
Definition cfsetspeed_cleanup s0 s:=unary_frame s0 (cfsetspeed_memory s0) 28 s /\s R_DF=s0 R_DF /\s R_EDX=termios_result s0.
Definition cfsetspeed_post s0 s:=cdecl_leaf_post (s0[V_MEM32:=cfsetspeed_memory s0]) (termios_result s0) s /\s R_DF=s0 R_DF.
Definition cfsetspeed_invs s0 (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
 |0x76d09=>Some (s=s0)
 |0x76d0a=>Some (unary_frame s0 (cfsetspeed_m1 s0) 4 s /\s R_GS_BASE=s0 R_GS_BASE /\s R_DF=s0 R_DF)
 |0x76d0f=>Some (unary_frame s0 (cfsetspeed_m2 s0) 4 s /\s R_GS_BASE=s0 R_GS_BASE /\s R_DF=s0 R_DF /\s R_EBX=0x76d0f)
 |0x76d20=>Some (unary_frame s0 (cfsetspeed_m4 s0) 44 s /\s R_GS_BASE=s0 R_GS_BASE /\s R_DF=s0 R_DF /\s R_EBX=cfsetspeed_got)
 |0x76d25=>Some (cfsetspeed_first_result s0 s)
 |0x76d35=>Some (cfsetspeed_before_second s0 s)
 |0x76d42=>Some (unary_frame s0 (cfsetspeed_m7 s0) 44 s /\s R_DF=s0 R_DF /\s R_EBX=cfsetspeed_got /\termios_speed_valid s0)
 |0x76d47=>Some (cfsetspeed_second_result s0 s)
 |0x76d2e=>Some (cfsetspeed_cleanup s0 s)
 |0x76d34=>Some (cfsetspeed_post s0 s)
 |_=>None end|_=>None end.
Definition cfsetspeed_exit:=at_address 0x76d34.
Lemma cfsetspeed_output_return:forall s0 sc x se,cfsetspeed_pre s0 ->models x86typctx sc ->
 unary_frame s0 (cfsetspeed_m5 s0) 48 sc ->sc R_EBX=cfsetspeed_got ->sc R_GS_BASE=s0 R_GS_BASE ->
 cdecl_returned (sc[V_MEM32:=termios_endmem false sc 0x76cc1]) (termios_result sc) x se ->se R_DF=sc R_DF ->sc R_DF=s0 R_DF ->
 x=Addr 0x76d25 /\cfsetspeed_first_result s0 se.
Proof.
 intros s0 sc x se PRE MDL F BX GS RETURN RDF DF.
 pose proof (cfsetspeed_first_pre s0 sc PRE MDL F GS) as CPRE.
 pose proof (cfsetspeed_first_callee_memory s0 sc F GS) as MM.
 pose proof (cfsetspeed_first_callee_result s0 sc F) as RESULT.
 pose proof (termios_endmem_return_address false sc 0x76cc1 CPRE) as RA.
 destruct F as (MEM & SP & SI & DI & BP & RD & WR);unfold cdecl_returned in RETURN;psimpl in RETURN;rewrite RA,MM,RESULT,MEM,SP,BX,SI,DI,BP,RD,WR in RETURN.
 destruct RETURN as (PC & AX & ESP & MEMORY & EBX & ESI & EDI & EBP & READ & WRITE).
 unfold cfsetspeed_m5 in PC;rewrite getmem_setmem in PC by (clear;lia);split;[exact PC|].
 unfold cfsetspeed_first_result,unary_frame;rewrite MEMORY,ESP,ESI,EDI,EBP,READ,WRITE;psimpl;repeat split;first[exact EBX|exact AX|congruence|reflexivity].
Qed.
