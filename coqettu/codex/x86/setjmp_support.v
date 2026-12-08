(* Exact-memory cut states for all six stores and the direct zero return. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common.
From Picinae.coqettu.codex.x86 Require Import setjmp_i386 setjmp_memory.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition setjmp_ready s0 m s:=s V_MEM32=m /\s R_ESP=s0 R_ESP /\s R_EBX=s0 R_EBX /\s R_ESI=s0 R_ESI /\s R_EDI=s0 R_EDI /\s R_EBP=s0 R_EBP /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=s0 R_DF /\s R_EAX=cdecl_arg s0.
Definition setjmp_post s0 s:=cdecl_leaf_post (setjmp_reference s0) 0 s /\s R_DF=s0 R_DF.
Definition setjmp_invs s0 (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
 |0x6e832=>Some (s=s0)
 |0x6e836=>Some (setjmp_ready s0 (s0 V_MEM32) s)
 |0x6e83b=>Some (setjmp_ready s0 (setjmp_m2 s0) s)
 |0x6e841=>Some (setjmp_ready s0 (setjmp_m4 s0) s)
 |0x6e848=>Some (setjmp_ready s0 (setjmp_m5 s0) s)
 |0x6e84b=>Some (setjmp_ready s0 (setjmp_m5 s0) s /\s R_ECX=getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP))
 |0x6e850=>Some (setjmp_post s0 s)
 |_=>None end|_=>None end.
Definition setjmp_exit:=at_address 0x6e850.
Lemma setjmp_entry_segment:forall s0 t,nextinv setjmp_i386 (setjmp_invs s0) setjmp_exit false ((Addr 0x6e832,s0)::t).
Proof. intros;repeat x86_step;unfold setjmp_ready,cdecl_arg;psimpl;repeat split;reflexivity. Qed.
Lemma setjmp_first_segment:forall s0 s,setjmp_ready s0 (s0 V_MEM32) s ->forall t,
 nextinv setjmp_i386 (setjmp_invs s0) setjmp_exit false ((Addr 0x6e836,s)::t).
Proof.
 intros s0 s (MEM & SP & BX & SI & DI & BP & RD & WR & DF & AX) t;repeat x86_step.
 unfold setjmp_ready,setjmp_m2,setjmp_m1;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
Qed.
Lemma setjmp_middle_segment:forall s0 s,setjmp_ready s0 (setjmp_m2 s0) s ->forall t,
 nextinv setjmp_i386 (setjmp_invs s0) setjmp_exit false ((Addr 0x6e83b,s)::t).
Proof.
 intros s0 s (MEM & SP & BX & SI & DI & BP & RD & WR & DF & AX) t;repeat x86_step.
 unfold setjmp_ready,setjmp_m4,setjmp_m3;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
Qed.
Lemma setjmp_stack_segment:forall s0 s,setjmp_ready s0 (setjmp_m4 s0) s ->forall t,
 nextinv setjmp_i386 (setjmp_invs s0) setjmp_exit false ((Addr 0x6e841,s)::t).
Proof.
 intros s0 s (MEM & SP & BX & SI & DI & BP & RD & WR & DF & AX) t;repeat x86_step.
 unfold setjmp_ready,setjmp_m5;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
Qed.
Lemma setjmp_return_load_segment:forall s0 s,setjmp_pre s0 ->setjmp_ready s0 (setjmp_m5 s0) s ->forall t,
 nextinv setjmp_i386 (setjmp_invs s0) setjmp_exit false ((Addr 0x6e848,s)::t).
Proof.
 intros s0 s PRE (MEM & SP & BX & SI & DI & BP & RD & WR & DF & AX) t.
 pose proof (setjmp_m5_ra s0 PRE) as RA;repeat x86_step;split.
 - unfold setjmp_ready;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
 - psimpl;elimstore;psimpl;exact RA.
Qed.
Lemma setjmp_final_segment:forall s0 s,setjmp_ready s0 (setjmp_m5 s0) s ->s R_ECX=getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP) ->forall t,
 nextinv setjmp_i386 (setjmp_invs s0) setjmp_exit false ((Addr 0x6e84b,s)::t).
Proof.
 intros s0 s (MEM & SP & BX & SI & DI & BP & RD & WR & DF & AX) CX t;repeat x86_step.
 unfold setjmp_post,cdecl_leaf_post,cdecl_leaf_frame,setjmp_reference,setjmp_memory;psimpl;elimstore;psimpl;repeat split;first[reflexivity|assumption].
Qed.
