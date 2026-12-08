(* Invariants for bounded byte/word copying; stop and history come from execution. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import
 i386_common i386_stack i386_stack2 i386_stack4 i386_deep_stack i386_memory
 i386_binary_call i386_strings i386_byte_copy i386_byte_copy_word i386_search_arith
 i386_calls i386_call_pair pc_thunk_ax_i386 memset_i386 memset_support memset_proof.
From Picinae.coqettu.codex.x86 Require Import i386_bounded_copy i386_bounded_copy_call stpncpy_i386.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Definition stpncpy_linked:=updateall2 stpncpy_i386 (updateall2 pc_thunk_ax_i386 memset_i386).
Definition stpncpy_frame s0 m depth s:=s V_MEM32=m /\s R_ESP=msub 32 (s0 R_ESP) depth /\
 s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=0.
Definition stpncpy_run s0 h k s:=stpncpy_frame s0 (bounded_copy_memory s0 h k) 44 s /\
 k<=bounded_copy_count s0 /\nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) k /\bounded_copy_history k h.
Definition stpncpy_direct s0 s:=exists h k,stpncpy_run s0 h k s /\s R_EAX=(binary_arg2 s0+k) mod 2^32 /\
 s R_EDX=(cdecl_arg s0+k) mod 2^32 /\s R_ECX=bounded_copy_count s0-k.
Definition stpncpy_tail s0 s:=exists h k,stpncpy_run s0 h k s /\s R_EAX=(binary_arg2 s0+k) mod 2^32 /\
 s R_ESI=(cdecl_arg s0+k) mod 2^32 /\s R_ECX=bounded_copy_count s0-k.
Definition stpncpy_maybe_run s0 h k z s:=stpncpy_frame s0 (bounded_copy_terminated s0 h k z) 44 s /\
 k<=bounded_copy_count s0 /\nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) k /\bounded_copy_history k h /\
 (z=true ->k<bounded_copy_count s0 /\getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+k)=0).
Definition stpncpy_check s0 s:=exists h k z,stpncpy_maybe_run s0 h k z s /\
 k<bounded_copy_count s0 /\s R_EAX=(binary_arg2 s0+k) mod 2^32 /\
 s R_EDX=(cdecl_arg s0+k) mod 2^32 /\s R_ECX=bounded_copy_count s0-k.
Definition stpncpy_word_state s0 h k e s:=stpncpy_run s0 h k s /\k<=e /\e<=bounded_copy_count s0 /\(e-k) mod 4=0 /\
 s R_EAX=(binary_arg2 s0+k) mod 2^32 /\s R_EDX=(cdecl_arg s0+k) mod 2^32 /\
 s R_EBP=(binary_arg2 s0+bounded_copy_count s0) mod 2^32 /\s R_EDI=(binary_arg2 s0+e) mod 2^32.
Definition stpncpy_words s0 s:=exists h k e,stpncpy_word_state s0 h k e s.
Definition stpncpy_word_scan s0 s:=exists k e,stpncpy_word_state s0 (Some k) k e s /\
 k+4<=e /\s R_ESI=bounded_copy_count s0-k.
Definition stpncpy_word_store s0 s:=exists k e,stpncpy_word_state s0 (Some k) k e s /\k+4<=e /\
 s R_EBX=getmem 32 LittleE 4 (s0 V_MEM32) (binary_arg2 s0+k) /\
 zero_mask32 (getmem 32 LittleE 4 (s0 V_MEM32) (binary_arg2 s0+k))=0.
Definition stpncpy_padding s0 s:=exists h k z,stpncpy_maybe_run s0 h k z s /\bounded_copy_stop s0 k /\
 s R_ESI=(cdecl_arg s0+k) mod 2^32 /\s R_ECX=bounded_copy_count s0-k.
Definition stpncpy_ready s0 s:=exists h k z,stpncpy_frame s0
 (setmem 32 LittleE 4
 (setmem 32 LittleE 4
 (setmem 32 LittleE 4 (bounded_copy_terminated s0 h k z) (msub 32 (s0 R_ESP) 52) (bounded_copy_count s0-k))
 (msub 32 (s0 R_ESP) 56) 0) (msub 32 (s0 R_ESP) 60) ((cdecl_arg s0+k) mod 2^32)) 60 s /\
 bounded_copy_stop s0 k /\bounded_copy_history k h /\k+(if z then 1 else 0)<=bounded_copy_count s0 /\
 s R_ESI=(cdecl_arg s0+k) mod 2^32 /\s R_EBX=0xb4f9c.
Definition stpncpy_after s0 s:=exists h k di,stpncpy_frame s0 (s V_MEM32) 60 s /\
 bounded_copy_stop s0 k /\bounded_copy_history k h /\bounded_copy_result s0 h k di (s V_MEM32) /\s R_ESI=(cdecl_arg s0+k) mod 2^32.
Definition stpncpy_post s0 s:=exists h k di,bounded_copy_stop s0 k /\bounded_copy_history k h /\
 bounded_copy_result s0 h k di (s V_MEM32) /\cdecl_leaf_post (s0[V_MEM32:=s V_MEM32]) ((cdecl_arg s0+k) mod 2^32) s /\s R_DF=0.
Definition stpncpy_invs s0 (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
 |0x31300=>Some (s=s0)
 |0x31305=>Some (stpncpy_frame s0 (setmem 32 LittleE 4 (s0 V_MEM32) (msub 32 (s0 R_ESP) 4) 0x31305) 0 s /\
  s R_EAX=0x31305 /\s R_EBP=s0 R_EBP /\s R_EDI=s0 R_EDI /\s R_ESI=s0 R_ESI /\s R_EBX=s0 R_EBX)
 |0x3130e=>Some (stpncpy_frame s0 (save4_registers s0) 16 s /\s R_EAX=0xb4f9c)
 |0x31321 |0x3132a |0x3133a |0x31351=>Some (stpncpy_direct s0 s)
 |0x313f0=>Some (stpncpy_direct s0 s /\s R_ECX=0)
 |0x31346=>Some (stpncpy_direct s0 s /\s R_ECX<>0)
 |0x31359=>Some (stpncpy_check s0 s)
 |0x31360=>Some (stpncpy_direct s0 s)
 |0x31388=>Some (stpncpy_words s0 s)
 |0x31394=>Some (stpncpy_word_scan s0 s)
 |0x31380=>Some (stpncpy_word_store s0 s)
 |0x313c9=>Some (stpncpy_tail s0 s)
 |0x313d6=>Some (stpncpy_padding s0 s)
 |0x313e1=>Some (stpncpy_ready s0 s)
 |0x313e6=>Some (stpncpy_after s0 s)
 |0x313ef=>Some (stpncpy_post s0 s)
 |_=>None end|_=>None end.
Definition stpncpy_exit:=at_address 0x313ef.
Lemma stpncpy_linked_caller:prog_subset stpncpy_i386 stpncpy_linked.
Proof.
 intros s a insn H. unfold stpncpy_linked,updateall2,updateall,stpncpy_i386,pc_thunk_ax_i386,memset_i386 in *.
 destruct a as [|a];[discriminate|]. repeat (destruct a as [a|a|];cbn in *;try reflexivity;try congruence).
Qed.
Lemma stpncpy_linked_memset:prog_subset memset_i386 stpncpy_linked.
Proof. intros s a insn H. unfold stpncpy_linked,updateall2,updateall. rewrite H;reflexivity. Qed.
Lemma stpncpy_linked_welltyped:welltyped_prog x86typctx stpncpy_linked.
Proof.
 intros s a. unfold stpncpy_linked,updateall2,updateall.
 destruct (memset_i386 s a) as [[sz q]|] eqn:M.
 - pose proof (memset_i386.welltyped s a) as WT. rewrite M in WT;exact WT.
 - destruct (pc_thunk_ax_i386 s a) as [[sz q]|] eqn:T.
   + pose proof (pc_thunk_ax_i386.welltyped s a) as WT. rewrite T in WT;exact WT.
   + apply stpncpy_i386.welltyped.
Qed.
Lemma stpncpy_noassign_df:forall_endstates stpncpy_linked (fun _ s _ s'=>s R_DF=s' R_DF).
Proof. apply noassign_prog_same;prove_noassign. Qed.
