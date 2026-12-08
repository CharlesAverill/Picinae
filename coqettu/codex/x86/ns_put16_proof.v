(* ns_put16 -- musl i386, unsigned network-order serialization

 SPECIFICATION
 Store the low sixteen bits of the unsigned first argument into two octets at
 the second-argument pointer, most significant octet first. C return type is
 void; this binary additionally leaves the first argument's low two bytes
 reversed in EAX, preserving its upper sixteen bits. Network-order convention:
 local resolver(3)/byteorder(3); exact exported width/order reviewed in ELF.

 PROVENANCE
 musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
 SHA256:8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
 ELF0x59ae5/global0x69ae5, store0x69af1, RET0x69af4, image base0x10000.
 Ghidra12.0 PUBLIC, pinned Codex strict global-address typed lifter.
 Model: Written by Codex (OpenAI); checked by Rocq.

 INPUT / OUTPUT
 Original unsigned value/pointer at entry ESP+4/+8. All argument representations
 and alignments are covered. The two output bytes avoid only the original saved
 return word. Exact memory is the little-endian store of the reversed value;
 its big-endian read equals the low16 input bits. All disjoint reads, saved
 registers, ESP and permissions are preserved. RET pops the original return
 address and adds four to ESP. Partial correctness in arbitrary containing
 programs; no termination or concrete access-success assertion.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_bits i386_binary_call i386_memory.
From Picinae.coqettu.codex.x86 Require Import i386_network32 ns_put16_i386.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition ns_put16_retval s0:=revbytes (cdecl_arg s0) 2.
Definition ns_put16_memory s0:=setmem 32 LittleE 2 (s0 V_MEM32) (binary_arg2 s0) (ns_put16_retval s0).
Definition ns_put16_reference s0:=s0[V_MEM32:=ns_put16_memory s0].
Definition ns_put16_pre s0:=~overlap 32 (binary_arg2 s0) 2 (s0 R_ESP) 4.
Definition ns_put16_contents s0 m:=getmem 32 BigE 2 m (binary_arg2 s0)=(cdecl_arg s0) mod 65536 /\
 memory_region_frame (s0 V_MEM32) m (binary_arg2 s0) 2.
Definition ns_put16_ready s0 s:=cdecl_leaf_frame s0 s /\s R_EAX=ns_put16_retval s0 /\s R_EDX=binary_arg2 s0.
Definition ns_put16_invs s0 (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
 |0x69ae5=>Some (s=s0)
 |0x69af1=>Some (ns_put16_ready s0 s)
 |0x69af4=>Some (cdecl_leaf_post (ns_put16_reference s0) (ns_put16_retval s0) s)
 |_=>None end|_=>None end.
Definition ns_put16_exit:=at_address 0x69af4.
Lemma ns_put16_contents_memory:forall s0,ns_put16_contents s0 (ns_put16_memory s0).
Proof.
 intros s0. unfold ns_put16_contents,ns_put16_memory,ns_put16_retval. split.
 - apply network_written_value;lia.
 - apply network_write_frame.
Qed.
Lemma ns_put16_return_address:forall s0,ns_put16_pre s0 ->
 getmem 32 LittleE 4 (ns_put16_memory s0) (s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP).
Proof. intros s0 NO;unfold ns_put16_memory;apply getmem_noverlap;apply noverlap_symmetry;exact NO. Qed.
Theorem ns_put16_nwc:forall s1 s2,ns_put16_i386 s1=ns_put16_i386 s2.
Proof. reflexivity. Qed.
Theorem ns_put16_preserves_callee_saved:forall v,List.In v cdecl_saved ->
 forall_endstates ns_put16_i386 (fun _ s _ s'=>s v=s' v).
Proof. prove_cdecl_saved. Qed.
Theorem ns_put16_correct_local:forall s0 t xs (ENTRY:startof t xs=(Addr 0x69ae5,s0)),
 satisfies_all ns_put16_i386 (ns_put16_invs s0) ns_put16_exit (xs::t).
Proof.
 intros s0 t xs ENTRY;apply prove_invs.
 - simpl;rewrite ENTRY;x86_step;reflexivity.
 - intros t1 a s t2 UT SPL PRE;clear - PRE;destruct_inv 32 PRE.
   + subst s;repeat x86_step. unfold ns_put16_ready,cdecl_leaf_frame,ns_put16_retval,cdecl_arg,binary_arg2;psimpl.
     repeat split;try reflexivity;apply bswap_load16.
   + destruct PRE as [(MEM & SP & BX & SI & DI & BP & RD & WR) [AX DX]].
     repeat x86_step. unfold cdecl_leaf_post,cdecl_leaf_frame,ns_put16_reference,ns_put16_memory;psimpl.
     repeat split;first[reflexivity|assumption].
Qed.
Theorem ns_put16_correct:forall prog (EXT:prog_subset ns_put16_i386 prog) s0 t xs
 (ENTRY:startof t xs=(Addr 0x69ae5,s0)),satisfies_all prog (ns_put16_invs s0) ns_put16_exit (xs::t).
Proof.
 intros prog EXT s0 t xs ENTRY;eapply satisfies_all_pmono;[exact EXT| |].
 - intros a s tl EX NO;unfold ns_put16_invs,ns_put16_i386 in *.
   destruct a as [|a];[reflexivity|]. repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
 - intros xs' t' START;apply ns_put16_correct_local;rewrite START;exact ENTRY.
Qed.
Theorem ns_put16_returns:forall prog (EXT:prog_subset ns_put16_i386 prog) s0 (PRE0:ns_put16_pre s0) t s x s'
 (ENTRY:startof t (Addr 0x69af4,s)=(Addr 0x69ae5,s0))
 (XP:exec_prog prog ((x,s')::(Addr 0x69af4,s)::t)) (UT:unterminated ns_put16_exit t),
 ns_put16_contents s0 (s' V_MEM32) /\cdecl_returned (ns_put16_reference s0) (ns_put16_retval s0) x s' /\
 x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
 intros prog EXT s0 PRE0 t s x s' ENTRY XP UT.
 pose proof (ns_put16_correct prog EXT s0 t (Addr 0x69af4,s) ENTRY) as SA.
 pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as POST.
 change (cdecl_leaf_post (ns_put16_reference s0) (ns_put16_retval s0) s) in POST.
 assert (RETURN:cdecl_returned (ns_put16_reference s0) (ns_put16_retval s0) x s').
 { eapply cdecl_ret_step with (p:=prog) (ret:=0x69af4) (s:=s);
  [apply EXT;reflexivity|exact POST|exact (exec_prog_final _ _ _ _ XP)]. }
 split.
 - rewrite (proj1 (proj2 (proj2 (proj2 RETURN))));apply ns_put16_contents_memory.
 - split;[exact RETURN|]. pose proof (proj1 RETURN) as PC.
   unfold ns_put16_reference in PC;simpl_stores in PC;rewrite ns_put16_return_address in PC by exact PRE0;exact PC.
Qed.
