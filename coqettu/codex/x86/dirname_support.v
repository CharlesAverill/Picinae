(* Linked PIC/strlen caller, original trim states and backwards component cuts. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_deep_stack i386_common i386_calls i386_stack i386_binary_call i386_strings strlen_i386 pc_thunk_bx_i386.
From Picinae.coqettu.codex.x86 Require Import dirname_i386 i386_pathname i386_path_stack i386_directory_span dirname_memory.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition dirname_linked:=updateall2 dirname_i386 (updateall2 pc_thunk_bx_i386 strlen_i386).
Lemma dirname_linked_caller:prog_subset dirname_i386 dirname_linked.
Proof.
 intros s a insn H;unfold dirname_linked,updateall2,updateall,dirname_i386,pc_thunk_bx_i386,strlen_i386 in *.
 destruct a as [|a];[discriminate|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try congruence).
Qed.
Lemma dirname_linked_strlen:prog_subset strlen_i386 dirname_linked.
Proof. intros s a insn H;unfold dirname_linked,updateall2,updateall;rewrite H;reflexivity. Qed.
Lemma dirname_linked_welltyped:welltyped_prog x86typctx dirname_linked.
Proof.
 intros s a;unfold dirname_linked,updateall2,updateall;destruct (strlen_i386 s a) as [[n i]|] eqn:L.
 - pose proof (strlen_i386.welltyped s a) as WT;rewrite L in WT;exact WT.
 - destruct (pc_thunk_bx_i386 s a) as [[n i]|] eqn:T.
   + pose proof (pc_thunk_bx_i386.welltyped s a) as WT;rewrite T in WT;exact WT.
   + apply dirname_i386.welltyped.
Qed.
Theorem dirname_preserves_df:forall_endstates dirname_linked (fun _ s _ s'=>s R_DF=s' R_DF).
Proof. apply noassign_prog_same;prove_noassign. Qed.
Definition dirname_regs s0 depth s:=s R_ESP=msub 32 (s0 R_ESP) depth /\s R_EBX=0xb4f9c /\s R_ESI=s0 R_ESI /\s R_EDI=s0 R_EDI /\s R_EBP=s0 R_EBP /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=s0 R_DF.
Definition dirname_initial s0 m depth s:=s V_MEM32=m /\s R_ESP=msub 32 (s0 R_ESP) depth /\s R_ESI=s0 R_ESI /\s R_EDI=s0 R_EDI /\s R_EBP=s0 R_EBP /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=s0 R_DF.
Definition dirname_call_frame s0 m depth s:=s V_MEM32=m /\dirname_regs s0 depth s /\s R_EDX=cdecl_arg s0.
Definition dirname_length_count s0 s:=cdecl_arg s0<>0 /\getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0)<>0 /\
 exists n,s V_MEM32=dirname_seed s0 /\dirname_regs s0 28 s /\s R_EAX=n /\first_nul (s0 V_MEM32) (cdecl_arg s0) n.
Definition dirname_trailing s0 s:=cdecl_arg s0<>0 /\exists n r,dirname_shape s0 n r /\s V_MEM32=dirname_seed s0 /\dirname_regs s0 12 s /\s R_EDX=cdecl_arg s0 /\s R_EAX=r-1.
Definition dirname_scanning s0 s:=cdecl_arg s0<>0 /\exists n r b,dirname_shape s0 n r /\
 getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+(r-1))<>47 /\b<r /\
 directory_component (s0 V_MEM32) (cdecl_arg s0) r b /\s V_MEM32=dirname_seed s0 /\dirname_regs s0 12 s /\s R_EDX=cdecl_arg s0 /\s R_EAX=b.
Definition dirname_run_scanning s0 s:=cdecl_arg s0<>0 /\exists n r sep cursor,dirname_shape s0 n r /\
 directory_separator (s0 V_MEM32) (cdecl_arg s0) r sep /\directory_run (s0 V_MEM32) (cdecl_arg s0) sep cursor /\
 s V_MEM32=dirname_seed s0 /\dirname_regs s0 12 s /\s R_EDX=cdecl_arg s0 /\s R_EAX=cursor.
Definition dirname_trailing_slash s0 s:=dirname_trailing s0 s /\getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+s R_EAX)=47.
Definition dirname_run_slash s0 s:=dirname_run_scanning s0 s /\getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+s R_EAX)=47.
Definition dirname_cut_ready s0 s:=dirname_run_scanning s0 s /\getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+s R_EAX)<>47.
Definition dirname_restore s0 s:=exists ret,dirname_result s0 ret (s V_MEM32) /\
 getmem 32 LittleE 4 (s V_MEM32) (msub 32 (s0 R_ESP) 4)=s0 R_EBX /\dirname_regs s0 12 s /\s R_EAX=ret.
Definition dirname_post s0 s:=exists ret,cdecl_leaf_post (s0[V_MEM32:=s V_MEM32]) ret s /\s R_DF=s0 R_DF /\dirname_result s0 ret (s V_MEM32).
Definition dirname_invs s0 (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
 |0x46800=>Some (s=s0)
 |0x46801=>Some (dirname_initial s0 (path_m1 s0) 4 s)
 |0x46806=>Some (dirname_initial s0 (path_m2 s0 0x46806) 4 s /\s R_EBX=0x46806)
 |0x46817=>Some (dirname_call_frame s0 (path_m2 s0 0x46806) 12 s /\cdecl_arg s0<>0)
 |0x46827=>Some (dirname_call_frame s0 (path_m2 s0 0x46806) 12 s /\cdecl_arg s0<>0 /\getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0)<>0)
 |0x4682f=>Some (dirname_call_frame s0 (path_m3 s0 0x46806) 28 s /\cdecl_arg s0<>0 /\getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0)<>0)
 |0x46834=>Some (dirname_length_count s0 s)
 |0x4683e=>Some (dirname_trailing s0 s)
 |0x46844=>Some (dirname_trailing_slash s0 s)
 |0x46850=>Some (dirname_scanning s0 s)
 |0x46863=>Some (dirname_run_scanning s0 s)
 |0x46875=>Some (dirname_cut_ready s0 s)
 |0x46869=>Some (dirname_run_slash s0 s)
 |0x46822=>Some (dirname_restore s0 s)
 |0x46826=>Some (dirname_post s0 s)
 |_=>None end|_=>None end.
Definition dirname_exit:=at_address 0x46826.
Lemma dirname_callee_arg:forall s0 sc,dirname_call_frame s0 (dirname_seed s0) 32 sc ->cdecl_arg sc=cdecl_arg s0.
Proof.
 intros s0 sc (MEM & REGS & DX);destruct REGS as (SP & BX & SI & DI & BP & RD & WR & DF).
 unfold cdecl_arg at 1;rewrite MEM,SP;psimpl;unfold dirname_seed,path_m4,path_m3;rewrite deep_saved_word_frame by (clear;lia);rewrite getmem_setmem by (clear;lia).
 apply N.mod_small;unfold cdecl_arg;apply getmem_bound.
Qed.
Lemma dirname_length_return:forall s0 sc n x se,dirname_call_frame s0 (dirname_seed s0) 32 sc ->cdecl_returned sc n x se ->se R_DF=s0 R_DF ->
 x=Addr 0x46834 /\se V_MEM32=dirname_seed s0 /\dirname_regs s0 28 se /\se R_EAX=n.
Proof.
 intros s0 sc n x se (MEM & (SP & BX & SI & DI & BP & RD & WR & DF) & DX) RETURN RDF.
 unfold cdecl_returned in RETURN;rewrite MEM,SP,BX,SI,DI,BP,RD,WR in RETURN.
 destruct RETURN as (PC & AX & ESP & MEMORY & EBX & ESI & EDI & EBP & READ & WRITE).
 unfold dirname_seed,path_m4 in PC;rewrite getmem_setmem in PC by (clear;lia);split;[exact PC|];split;[exact MEMORY|];split;[|exact AX].
 unfold dirname_regs;rewrite ESP,EBX,ESI,EDI,EBP,READ,WRITE;psimpl;repeat split;first[exact RDF|reflexivity].
Qed.
