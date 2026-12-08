(* lfind -- musl i386, first equal element or proven absence

 SPECIFICATION
 void *lfind(const void *key,const void *base,size_t *nelp,size_t width,
             int (*compare)(const void *,const void *));
 Return the first element comparing equal or zero if none compares equal.
 Source: local Linux man-pages6.9.1,lfind/lsearch(3),2024-05-02,paraphrased.
 No sortedness assumption is needed; the count cell is unchanged.

 PROVENANCE
 musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
 SHA256:8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
 ELF0x5e14f/global0x6e14f,size67,31 instructions,RET0x6e191.
 Ghidra12.0 PUBLIC, pinned Codex strict global-address typed lifter.
 Model: Written by Codex (OpenAI); checked by Rocq.

 INPUT / OUTPUT
 The five original cdecl arguments are key,base,count-pointer,width,comparator.
 The original count cell avoids the72-byte caller/argument window beginning at
 entryESP-48. For nonempty arrays, original key/array bytes avoid that window;
 empty searches need no key/array byte constraints or callable comparator.
 No alignment, positive width, DF0 or supplied matching/stopping index.

 Callbacks are typed proof-carrying programs, disjoint from caller instructions,
 with complete invariant and actual RET/frame proofs. They preserve the original
 key/array/count cell and caller words; unrelated callback side effects are
 allowed. Concrete returning-zero and empty-array callback witnesses are checked.
 Per-index comparisons specify original data; the scan derives the first match.

 Executed instructions establish original count/base loading, nonmatching prefix,
 modular cursor advance, indirect comparator CALL/body/RET and all register saves
 and restores. The return contract proves first match or absence, preserved
 original nonempty-query data/count cell/caller arguments, ABI frame, permissions, original
 return address, stack pop and arbitrary typed DF. Addresses use32-bit modular
 arithmetic; a matching address may be zero, so zero alone does not imply absence
 without object bounds. Partial correctness; no termination or concrete access-
 safety claim. The lifter and instruction semantics remain trusted inputs.
 *)
(* Full first-match lfind proof with actual comparator CALL/body/RET. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_binary_call i386_termios_speed.
From Picinae.coqettu.codex.x86 Require Import lfind_i386 i386_array_search i386_linear_search lsearch_memory lfind_memory lfind_initial lfind_world lfind_program lfind_support lfind_extend lfind_scan lfind_arguments lfind_indirect_call.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma lfind_caller_precondition:forall s0 order(body:lfind_body s0 order)a s tl,
 true_inv(get_precondition(lfind_linked s0 order body)(lfind_invs s0 order)lfind_exit a s tl) ->true_inv(get_precondition lfind_i386(lfind_invs s0 order)lfind_exit a s tl).
Proof.
 intros s0 order body a s tl PRE;unfold get_precondition in *;destruct(lfind_exit((Addr a,s)::tl));[contradiction|].
 destruct(lfind_i386 s a)as[q|]eqn:RAW.
 - rewrite(lfind_linked_caller s0 order body s a q RAW)in PRE;exact PRE.
 - pose proof(proj1(lfind_cuts_supported s0 order((Addr a,s)::tl)RAW))as NONE;rewrite NONE in PRE;destruct(lfind_linked s0 order body s a);contradiction.
Qed.
Theorem lfind_correct_local:forall s0 order(body:lfind_body s0 order),lfind_pre s0 ->forall t xs,
 startof t xs=(Addr 0x6e14f,s0) ->satisfies_all(lfind_linked s0 order body)(lfind_invs s0 order)lfind_exit(xs::t).
Proof.
 intros s0 order body PRE0 t xs ENTRY;apply prove_invs.
 - rewrite ostartof_cons;assert(AT:nextinv(lfind_linked s0 order body)(lfind_invs s0 order)lfind_exit true((Addr 0x6e14f,s0)::nil))by(eapply nextinv_here;reflexivity).
   exact(eq_rect_r(fun initial=>nextinv(lfind_linked s0 order body)(lfind_invs s0 order)lfind_exit true(initial::nil))AT ENTRY).
 - intros t1 a s t2 UT SPL PRE;assert(START:startof t1(Addr a,s)=(Addr 0x6e14f,s0))by(rewrite <-(startof_prefix _ _ _ _ _ SPL);exact ENTRY).
   eapply models_at_invariant;[exact(proj1 PRE0)|apply lfind_linked_welltyped|exact START|];intro MDL;clear - PRE PRE0 MDL.
   apply(lfind_caller_precondition s0 order body a s t1)in PRE;destruct_inv 32 PRE.
   all:first[solve[eapply lfind_indirect_call;eassumption]|eapply lfind_segment_extend;[apply lfind_linked_caller|]].
   all:first[solve[subst s;apply lfind_entry_segment]|solve[apply lfind_setup_segment;assumption]|
    solve[apply lfind_loop_segment;exact PRE]|solve[apply lfind_advance_segment;exact PRE]|
    solve[apply lfind_compared_segment;exact PRE]|solve[apply lfind_arguments_segment;exact PRE]|
    solve[apply lfind_empty_segment;exact PRE]|solve[apply lfind_restore_segment;assumption]].
Qed.
Theorem lfind_correct:forall s0 order(body:lfind_body s0 order)prog,prog_subset(lfind_linked s0 order body)prog ->lfind_pre s0 ->forall t xs,
 startof t xs=(Addr 0x6e14f,s0) ->satisfies_all prog(lfind_invs s0 order)lfind_exit(xs::t).
Proof.
 intros s0 order body prog EXT PRE t xs ENTRY;eapply satisfies_all_pmono;[exact EXT| |].
 - intros a s tl EX NO;assert(RAW:lfind_i386 s a=None).
   { destruct(lfind_i386 s a)as[q|]eqn:LOOK;[|reflexivity];rewrite(lfind_linked_caller s0 order body s a q LOOK)in NO;discriminate. }
   exact(proj1(lfind_cuts_supported s0 order((Addr a,s)::tl)RAW)).
 - intros xs' t' START;apply lfind_correct_local;[exact PRE|exact(eq_trans START ENTRY)].
Qed.
Theorem lfind_returns:forall s0 order(body:lfind_body s0 order)prog,prog_subset(lfind_linked s0 order body)prog ->lfind_pre s0 ->forall t s x sr,
 startof t(Addr 0x6e191,s)=(Addr 0x6e14f,s0) ->exec_prog prog((x,sr)::(Addr 0x6e191,s)::t) ->unterminated lfind_exit t ->
 exists value,linear_first_result order(linear_count s0)(binary_arg2 s0)(linear_width s0)value /\lfind_world s0(sr V_MEM32) /\
 getmem 32 LittleE 4(sr V_MEM32)(linear_count_pointer s0)=linear_count s0 /\
 cdecl_returned(s0[V_MEM32:=sr V_MEM32])value x sr /\sr R_DF=s0 R_DF /\x=Addr(getmem 32 LittleE 4(s0 V_MEM32)(s0 R_ESP)).
Proof.
 intros s0 order body prog EXT PRE t s x sr ENTRY XP UT.
 pose proof(lfind_correct s0 order body prog EXT PRE t(Addr 0x6e191,s)ENTRY)as SA.
 pose proof(satall_trueif_inv prog _ _ _ SA(exec_prog_tail _ _ _ XP)UT)as INV;change(lfind_post s0 order s)in INV.
 destruct INV as(value & RESULT & WORLD & LEAF & DF).
 assert(LOOK:prog s 0x6e191=Some(1,i386_ret))by(apply EXT;apply lfind_linked_caller;reflexivity).
 pose proof(exec_prog_final _ _ _ _ XP)as STEP;pose proof(cdecl_ret_step _ 0x6e191 _ value s _ _ LOOK LEAF STEP)as RETURN.
 pose proof(termios_return_df _ 0x6e191 s _ _ LOOK STEP)as RDF.
 assert(MEM:sr V_MEM32=s V_MEM32)by(unfold cdecl_returned in RETURN;psimpl in RETURN;exact(proj1(proj2(proj2(proj2 RETURN))))).
 exists value;split;[exact RESULT|];rewrite MEM;split;[exact WORLD|];split;[exact(proj1(proj2(proj2 WORLD)))|];split;[exact RETURN|];split;[rewrite RDF;exact DF|].
 pose proof(proj1 RETURN)as PC;psimpl in PC;pose proof(proj1(proj2 WORLD))as ARGS;pose proof(proj1 ARGS)as RA;rewrite RA in PC;exact PC.
Qed.
