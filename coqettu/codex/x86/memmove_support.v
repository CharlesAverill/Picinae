(* Actual tail-linked memcpy code, backward REP states and both RET sites. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_binary_call i386_memory_copy memcpy_i386.
From Picinae.coqettu.codex.x86 Require Import memmove_i386 i386_memory_move.
From Stdlib Require Import NArith.
Import X86Notations.
Open Scope N.
Definition memmove_linked:=updateall2 memmove_i386 memcpy_i386.
Lemma memmove_linked_caller:prog_subset memmove_i386 memmove_linked.
Proof.
 intros s a insn H;unfold memmove_linked,updateall2,updateall,memmove_i386,memcpy_i386 in *.
 destruct a as[|a];[discriminate|];repeat(destruct a as[a|a|];cbn in *;try reflexivity;try congruence).
Qed.
Lemma memmove_linked_memcpy:prog_subset memcpy_i386 memmove_linked.
Proof. intros s a insn H;unfold memmove_linked,updateall2,updateall;rewrite H;reflexivity. Qed.
Lemma memmove_linked_welltyped:welltyped_prog x86typctx memmove_linked.
Proof.
 intros s a;unfold memmove_linked,updateall2,updateall;destruct(memcpy_i386 s a)as[[n q]|]eqn:C.
 - pose proof(memcpy_i386.welltyped s a)as WT;rewrite C in WT;exact WT.
 - apply memmove_i386.welltyped.
Qed.
Definition memmove_entry_frame s0 s:=s V_MEM32=s0 V_MEM32 /\s R_ESP=s0 R_ESP /\
 s R_EBX=s0 R_EBX /\s R_ESI=s0 R_ESI /\s R_EDI=s0 R_EDI /\s R_EBP=s0 R_EBP /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=0.
Definition memmove_branch s0 s:=memmove_entry_frame s0 s /\s R_CF=(if msub 32(cdecl_arg s0)(binary_arg2 s0)<?memory_copy_count s0 then 1 else 0).
Definition memmove_back s0 s:=memmove_entry_frame s0 s /\memory_move_reverse s0.
Definition memmove_saved s0 s:=s V_MEM32=save_si_di_memory s0 /\s R_ESP=msub 32(s0 R_ESP)8 /\s R_EBX=s0 R_EBX /\s R_EBP=s0 R_EBP /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=0.
Definition memmove_reversing s0 j s:=s V_MEM32=memory_move_reverse_memory s0 j /\s R_ESP=msub 32(s0 R_ESP)8 /\
 s R_EBX=s0 R_EBX /\s R_EBP=s0 R_EBP /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=1 /\
 s R_ECX=memory_copy_count s0-j /\s R_ESI=msub 32(binary_arg2 s0+(memory_copy_count s0-j))1 /\s R_EDI=msub 32(cdecl_arg s0+(memory_copy_count s0-j))1.
Definition memmove_rep s0 s:=memory_move_reverse s0 /\exists j,j<=memory_copy_count s0 /\memmove_reversing s0 j s.
Definition memmove_done s0 s:=memory_move_reverse s0 /\memmove_reversing s0(memory_copy_count s0)s.
Definition memmove_post s0 s:=cdecl_leaf_post(memory_move_reference s0)(cdecl_arg s0)s /\s R_DF=0.
Definition memmove_invs s0(t:trace):option Prop:=match t with(Addr a,s)::_=>match a with
 |0x75de7=>Some(s=s0)|0x75df3=>Some(memmove_branch s0 s)|0x75df9=>Some(memmove_back s0 s)
 |0x75dfb=>Some(memmove_saved s0 s /\memory_move_reverse s0)|0x75e10=>Some(memmove_rep s0 s)
 |0x75e12=>Some(memmove_done s0 s)|0x75e18|0x75de6=>Some(memmove_post s0 s)|_=>None end|_=>None end.
Definition memmove_exit(t:trace):bool:=at_address 0x75e18 t||at_address 0x75de6 t.
Lemma memmove_raw_support:forall s0 a s tl,memmove_exit((Addr a,s)::tl)=false ->memmove_i386 s a=None ->memmove_invs s0((Addr a,s)::tl)=None.
Proof.
 intros s0 a s tl EX NO;unfold memmove_invs,memmove_exit,at_address,memmove_i386 in *.
 destruct a as[|a];[reflexivity|];repeat(destruct a as[a|a|];cbn in *;try reflexivity;try discriminate).
Qed.
Lemma memmove_segment_extend:forall s0 b t,nextinv' memmove_i386(memmove_invs s0)memmove_exit b t ->nextinv memmove_linked(memmove_invs s0)memmove_exit b t.
Proof.
 intros s0 b t SEG XP;eapply nextinv'_pmono;[apply memmove_linked_caller|apply memmove_raw_support|exact SEG].
Qed.
