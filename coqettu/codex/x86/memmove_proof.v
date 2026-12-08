(* memmove -- musl i386, original-source copying with overlapping buffers

 SPECIFICATION
 void *memmove(void *dest,const void *src,size_t n);
 Copy n original source bytes to dest as if through temporary storage, permitting
 overlap, and return dest. Source: local Linux man-pages6.9.1,memmove(3),2024-05-02,
 paraphrased. Zero count permits NULL buffers in this binary contract.

 PROVENANCE
 musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
 SHA256:8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
 ELF0x65de7/global0x75de7,zero symbol size,exact50 bytes/18 instructions.
 Conditional tail edge0x75df3 ->memcpy0x75dad. OwnRET0x75e18; sharedRET0x75de6.
 Ghidra12.0 PUBLIC,pinned Codex strict global-address typed lifter. A separate
 byte/address/body-count guard bounds the size-zero symbol and its tail edge.
 Model: Written by Codex (OpenAI); checked by Rocq.

 INPUT / OUTPUT
 Original dest/src/count are the three cdecl arguments. Models and incoming DF0
 follow the i386 ABI. Dest avoids the12-byte saved-register/return region starting
 at entryESP-8; source avoids the8 saved bytes. On the backward branch only, both
 source and destination have nonwrapping object bounds. No alignment, artificial
 count limit, caller loop count or buffer-nonoverlap requirement is imposed.

 The actual direction test transfers to memcpy when n<=msub32(dest,src).
 memcpy_forward_correct/returns recheck that exact existing implementation under
 its broader forward-safe overlap domain; the original memcpy C contract remains
 unchanged. Closed tail composition uses the original caller stack and actual
 shared RET, with no synthetic CALL or return word. Otherwise the proof executes
 the real STD, each REP MOVSB byte, CLD, and SI/DI restores. The descending suffix
 invariant proves every read still equals the original source before each write.

 The complete contract covers both RET sites, return value dest, exact final
 memory (two saved words plus the original-source copy in the selected order),
 every copied byte, outside-destination memory frame, saved registers, permissions,
 DF0, original return address and stack pop. Self-copy and zero count are covered.
 Partial correctness; no termination or concrete access-safety claim. The lifter
 and instruction semantics remain trusted inputs.
 *)
(* Complete actual memmove proof with forward tail and backward overlap paths. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_binary_call i386_memory i386_byte_copy i386_memory_copy i386_termios_speed.
From Picinae.coqettu.codex.x86 Require Import memmove_i386 i386_memory_move memmove_support memmove_paths memmove_branch memmove_rep memmove_restore.
From Stdlib Require Import NArith.
Import X86Notations.
Open Scope N.
Theorem memmove_correct_local:forall s0,memory_move_pre s0 ->forall t xs,startof t xs=(Addr 0x75de7,s0) ->
 satisfies_all memmove_linked(memmove_invs s0)memmove_exit(xs::t).
Proof.
 intros s0 PRE0 t xs ENTRY;apply prove_invs.
 - rewrite ostartof_cons;assert(AT:nextinv memmove_linked(memmove_invs s0)memmove_exit true((Addr 0x75de7,s0)::nil))by(eapply nextinv_here;reflexivity).
   exact(eq_rect_r(fun initial=>nextinv memmove_linked(memmove_invs s0)memmove_exit true(initial::nil))AT ENTRY).
 - intros t1 a s t2 UT SPL PRE;assert(START:startof t1(Addr a,s)=(Addr 0x75de7,s0))by(rewrite <-(startof_prefix _ _ _ _ _ SPL);exact ENTRY).
   eapply models_at_invariant;[exact(proj1 PRE0)|apply memmove_linked_welltyped|exact START|];intro MDL;clear - PRE PRE0 MDL.
   destruct_inv 32 PRE.
   all:first[solve[apply memmove_branch_segment;assumption]|apply memmove_segment_extend].
   all:first[solve[subst s;apply memmove_entry_segment;exact PRE0]|
    solve[apply memmove_save_segment;exact PRE]|
    solve[apply memmove_setup_segment;[exact(proj1 PRE)|exact(proj2 PRE)]]|
    solve[apply memmove_rep_segment;assumption]|solve[apply memmove_restore_segment;assumption]].
Qed.
Theorem memmove_correct:forall prog,prog_subset memmove_linked prog ->forall s0,memory_move_pre s0 ->forall t xs,
 startof t xs=(Addr 0x75de7,s0) ->satisfies_all prog(memmove_invs s0)memmove_exit(xs::t).
Proof.
 intros prog EXT s0 PRE t xs ENTRY;eapply satisfies_all_pmono;[exact EXT| |].
 - intros a s tl EX NO;apply memmove_raw_support;[exact EX|].
   destruct(memmove_i386 s a)as[q|]eqn:RAW;[|reflexivity];rewrite(memmove_linked_caller s a q RAW)in NO;discriminate.
 - intros xs' t' START;apply memmove_correct_local;[exact PRE|exact(eq_trans START ENTRY)].
Qed.
Lemma memory_move_frame:forall s0,memory_region_frame(save_si_di_memory s0)(memory_move_memory s0)(cdecl_arg s0)(memory_copy_count s0).
Proof.
 intro s0;unfold memory_move_memory;destruct(memory_copy_count s0<=?msub 32(cdecl_arg s0)(binary_arg2 s0)).
 - unfold memory_copy_memory;apply copy_bytes_frame.
 - apply memory_move_reverse_frame;apply N.le_refl.
Qed.
Theorem memmove_returns:forall prog,prog_subset memmove_linked prog ->forall s0,memory_move_pre s0 ->forall ret t s x sr,
 (ret=0x75e18 \/ret=0x75de6) ->startof t(Addr ret,s)=(Addr 0x75de7,s0) ->exec_prog prog((x,sr)::(Addr ret,s)::t) ->unterminated memmove_exit t ->
 cdecl_returned(memory_move_reference s0)(cdecl_arg s0)x sr /\memory_copy_contents s0(sr V_MEM32) /\
 memory_region_frame(save_si_di_memory s0)(sr V_MEM32)(cdecl_arg s0)(memory_copy_count s0) /\sr R_DF=0 /\
 x=Addr(getmem 32 LittleE 4(s0 V_MEM32)(s0 R_ESP)).
Proof.
 intros prog EXT s0 PRE ret t s x sr RETS ENTRY XP UT.
 pose proof(memmove_correct prog EXT s0 PRE t(Addr ret,s)ENTRY)as SA.
 pose proof(satall_trueif_inv prog _ _ _ SA(exec_prog_tail _ _ _ XP)UT)as INV.
 assert(POST:memmove_post s0 s)by(destruct RETS as[EQ|EQ];subst ret;exact INV).
 destruct POST as[LEAF DF].
 assert(LOOK:prog s ret=Some(1,i386_ret)).
 { destruct RETS as[EQ|EQ];subst ret;apply EXT;[apply memmove_linked_caller;reflexivity|apply memmove_linked_memcpy;reflexivity]. }
 pose proof(exec_prog_final _ _ _ _ XP)as STEP;pose proof(cdecl_ret_step _ ret _ _ s _ _ LOOK LEAF STEP)as RETURN.
 pose proof(termios_return_df _ ret s _ _ LOOK STEP)as RDF;split;[exact RETURN|].
 assert(MEM:sr V_MEM32=memory_move_memory s0).
 { unfold cdecl_returned,memory_move_reference in RETURN;psimpl in RETURN;exact(proj1(proj2(proj2(proj2 RETURN)))). }
 rewrite MEM;split;[apply memory_move_contents|];split;[apply memory_move_frame|];split;[rewrite RDF;exact DF|].
 pose proof(proj1 RETURN)as PC;unfold memory_move_reference in PC;psimpl in PC;rewrite(memory_move_return_address s0 PRE)in PC;exact PC.
Qed.
