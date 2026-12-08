(* lsearch -- musl i386, first matching element or exact original-key insertion

 SPECIFICATION
 void *lsearch(const void *key,void *base,size_t *nelp,size_t width,
               int (*compare)(const void *,const void *));
 Return the first element comparing equal. If no element matches, append the
 key and increment the count cell. Source: local Linux man-pages6.9.1,
 lfind/lsearch(3),2024-05-02, paraphrased. No sortedness assumption is needed.

 PROVENANCE
 musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
 SHA256:8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
 ELF0x5e0d0/global0x6e0d0,size127,48 instructions,RET0x6e14e.
 Ghidra12.0 PUBLIC, pinned Codex strict global-address typed lifter.
 Model: Written by Codex (OpenAI); checked by Rocq.

 INPUT / OUTPUT
 Original key/base/count-pointer/width/comparator are the five cdecl arguments.
 The original count cell and key/array bytes avoid the96-byte caller/child stack
 window beginning at entryESP-72. On exhaustion only, DF is zero; the append
 buffer avoids that window, the key and the count cell, and the key avoids the
 count cell. Hit paths need no append storage or DF0 assumption. No alignment,
 positive width, artificial count limit or caller-supplied hit/stop index.

 Callbacks are proof-carrying typed Picinae programs with complete invariant and
 actual RET/frame proofs, disjoint from fixed caller/PIC/memcpy instructions.
 They preserve the original key/array/count cell and protected caller words;
 other callback side effects are allowed. Concrete returning-zero and empty-
 array callback witnesses are checked. The comparison order is a per-index
 original-data specification, not a supplied search result.

 Executed scan invariants derive the first hit or complete nonmatching prefix.
 Actual PIC and indirect comparator CALL/body/RET execute, and exhaustion writes
 the count before composing the checked memcpy code through its actual CALL/RET.
 The return contract gives the first-match/insertion result, exact insertion
 memory (including nested saves and allowed prior callback effects), original
 key bytes in the append buffer, count cell, complete four-register ABI frame,
 permissions, original return address, stack pop and original DF. Count increment
 and element addresses use32-bit modular arithmetic; a matching address may be
 zero, so zero does not imply absence without additional object bounds.
 Partial correctness; no termination or concrete memory-access success claim.
 The lifter and instruction semantics remain trusted inputs.
 *)
(* Full lsearch composition; public documentation follows after private validation. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_binary_call i386_termios_speed pc_thunk_ax_i386.
From Picinae.coqettu.codex.x86 Require Import lsearch_i386 i386_array_search i386_linear_search lsearch_memory lsearch_initial lsearch_world lsearch_program lsearch_support lsearch_extend lsearch_scan lsearch_arguments lsearch_indirect_call lsearch_copy_result lsearch_copy_contents lsearch_insertion lsearch_copy_site lsearch_copy_return lsearch_entry.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma lsearch_linked_caller:forall s0 order body,prog_subset lsearch_i386(lsearch_linked s0 order body).
Proof. intros s0 order body s a q H;apply lsearch_linked_static;apply lsearch_static_linked_caller;exact H. Qed.
Lemma lsearch_pic_caller:prog_subset lsearch_i386 lsearch_pic_program.
Proof.
 intros s a q H;unfold lsearch_pic_program,updateall2,updateall,lsearch_i386,pc_thunk_ax_i386 in *.
 destruct a as[|a];[discriminate|];repeat(destruct a as[a|a|];cbn in *;try reflexivity;try congruence).
Qed.
Lemma lsearch_linked_pic:forall s0 order body,prog_subset lsearch_pic_program(lsearch_linked s0 order body).
Proof.
 intros s0 order body s a q H;apply lsearch_linked_static;unfold lsearch_pic_program,updateall2,updateall in H.
 destruct(pc_thunk_ax_i386 s a) as[[sz st]|]eqn:T.
 - apply lsearch_static_linked_thunk;rewrite T;exact H.
 - apply lsearch_static_linked_caller;exact H.
Qed.
Lemma lsearch_pic_extend:forall s0 order body b t,
 nextinv' lsearch_pic_program(lsearch_invs s0 order)lsearch_exit b t ->nextinv(lsearch_linked s0 order body)(lsearch_invs s0 order)lsearch_exit b t.
Proof.
 intros s0 order body b t SEG XP;eapply nextinv'_pmono;[apply lsearch_linked_pic| |exact SEG].
 intros a s tl EX NO;assert(RAW:lsearch_i386 s a=None).
 { destruct(lsearch_i386 s a)as[q|]eqn:R;[|reflexivity].
   rewrite(lsearch_pic_caller s a q R)in NO;discriminate. }
 exact(proj1(lsearch_cuts_supported s0 order ((Addr a,s)::tl)RAW)).
Qed.
Lemma lsearch_caller_precondition:forall s0 order(body:lsearch_body s0 order)a s tl,
 true_inv(get_precondition(lsearch_linked s0 order body)(lsearch_invs s0 order)lsearch_exit a s tl) ->
 true_inv(get_precondition lsearch_i386(lsearch_invs s0 order)lsearch_exit a s tl).
Proof.
 intros s0 order body a s tl PRE;unfold get_precondition in *.
 destruct(lsearch_exit((Addr a,s)::tl));[contradiction|].
 destruct(lsearch_i386 s a)as[q|]eqn:RAW.
 - rewrite(lsearch_linked_caller s0 order body s a q RAW)in PRE;exact PRE.
 - pose proof(proj1(lsearch_cuts_supported s0 order((Addr a,s)::tl)RAW))as NONE.
   rewrite NONE in PRE;destruct(lsearch_linked s0 order body s a);contradiction.
Qed.
Theorem lsearch_correct_local:forall s0 order(body:lsearch_body s0 order),lsearch_pre s0 ->
 (linear_prefix order(linear_count s0) ->lsearch_insert_pre s0) ->forall t xs,
 startof t xs=(Addr 0x6e0d0,s0) ->satisfies_all(lsearch_linked s0 order body)(lsearch_invs s0 order)lsearch_exit(xs::t).
Proof.
 intros s0 order body PRE0 INSERT t xs ENTRY;apply prove_invs.
 - rewrite ostartof_cons.
   assert(AT:nextinv(lsearch_linked s0 order body)(lsearch_invs s0 order)lsearch_exit true((Addr 0x6e0d0,s0)::nil))by(eapply nextinv_here;reflexivity).
   exact(eq_rect_r(fun initial=>nextinv(lsearch_linked s0 order body)(lsearch_invs s0 order)lsearch_exit true(initial::nil))AT ENTRY).
 - intros t1 a s t2 UT SPL PRE.
   assert(START:startof t1(Addr a,s)=(Addr 0x6e0d0,s0))by(rewrite <-(startof_prefix _ _ _ _ _ SPL);exact ENTRY).
   eapply models_at_invariant;[exact(proj1 PRE0)|apply lsearch_linked_welltyped|exact START|].
   intro MDL;clear - PRE PRE0 INSERT MDL.
   apply(lsearch_caller_precondition s0 order body a s t1)in PRE;destruct_inv 32 PRE.
   all: first[solve[subst s;apply lsearch_pic_extend;apply lsearch_entry_segment;exact(proj1 PRE0)]|
    solve[eapply lsearch_indirect_call;eassumption]|
    solve[eapply lsearch_copy_callsite;[exact PRE0|apply INSERT;exact(proj1 PRE)|exact MDL|exact PRE]]|
    eapply lsearch_segment_extend;[apply lsearch_linked_caller|]].
   all: first[solve[apply lsearch_setup_segment;assumption]|solve[apply lsearch_loop_segment;exact PRE]|
    solve[apply lsearch_advance_segment;exact PRE]|solve[apply lsearch_compared_segment;exact PRE]|
    solve[apply lsearch_arguments_segment;exact PRE]|
    solve[apply lsearch_insertion_segment;[exact PRE0|apply INSERT;exact(proj2(proj1 PRE))|exact PRE]]|
    solve[apply lsearch_after_copy_segment;exact PRE]|solve[apply lsearch_restore_segment;assumption]].
Qed.
Theorem lsearch_correct:forall s0 order(body:lsearch_body s0 order)prog,
 prog_subset(lsearch_linked s0 order body)prog ->lsearch_pre s0 ->(linear_prefix order(linear_count s0) ->lsearch_insert_pre s0) ->forall t xs,
 startof t xs=(Addr 0x6e0d0,s0) ->satisfies_all prog(lsearch_invs s0 order)lsearch_exit(xs::t).
Proof.
 intros s0 order body prog EXT PRE INSERT t xs ENTRY;eapply satisfies_all_pmono;[exact EXT| |].
 - intros a s tl EX NO;assert(RAW:lsearch_i386 s a=None).
   { destruct(lsearch_i386 s a)as[q|]eqn:LOOK;[|reflexivity].
     rewrite(lsearch_linked_caller s0 order body s a q LOOK)in NO;discriminate. }
   exact(proj1(lsearch_cuts_supported s0 order((Addr a,s)::tl)RAW)).
 - intros xs' t' START;apply lsearch_correct_local;[exact PRE|exact INSERT|exact(eq_trans START ENTRY)].
Qed.
Lemma lsearch_effects_result:forall s0 order value m,lsearch_pre s0 ->
 (linear_prefix order(linear_count s0) ->lsearch_insert_pre s0) ->lsearch_effects s0 order value m ->
 linear_insert_result order(linear_count s0)(binary_arg2 s0)(linear_width s0)value(getmem 32 LittleE 4 m(linear_count_pointer s0)).
Proof.
 intros s0 order value m PRE INSERT [(k & LT & PREFIX & EQ & VAL & WORLD)|(PREFIX & VAL & seed & sc & WORLD & F & CPRE & MM)].
 - left;exists k;split;[exact LT|];split;[exact PREFIX|];split;[exact EQ|];split;[exact VAL|exact(proj1(proj2(proj2 WORLD)))].
 - right;split;[exact PREFIX|];split;[exact VAL|];rewrite MM;apply(lsearch_memcpy_count s0 seed sc PRE(INSERT PREFIX)F).
Qed.
Lemma lsearch_effects_contents:forall s0 order value m,lsearch_pre s0 ->
 (linear_prefix order(linear_count s0) ->lsearch_insert_pre s0) ->lsearch_effects s0 order value m ->
 linear_prefix order(linear_count s0) ->forall j,j<linear_width s0 ->
 getmem 32 LittleE 1 m(linear_element s0(linear_count s0)+j)=getmem 32 LittleE 1(s0 V_MEM32)(cdecl_arg s0+j).
Proof.
 intros s0 order value m PRE INSERT EFFECTS PREFIX j J.
 destruct EFFECTS as[(k & LT & KP & EQ & VAL & WORLD)|(NP & VAL & seed & sc & WORLD & F & CPRE & MM)].
 - exfalso;exact(PREFIX k LT EQ).
 - rewrite MM;exact(lsearch_appended_bytes s0 seed sc PRE(INSERT PREFIX)WORLD F j J).
Qed.
Theorem lsearch_returns:forall s0 order(body:lsearch_body s0 order)prog,
 prog_subset(lsearch_linked s0 order body)prog ->lsearch_pre s0 ->(linear_prefix order(linear_count s0) ->lsearch_insert_pre s0) ->forall t s x sr,
 startof t(Addr 0x6e14e,s)=(Addr 0x6e0d0,s0) ->exec_prog prog((x,sr)::(Addr 0x6e14e,s)::t) ->unterminated lsearch_exit t ->
 exists value,linear_insert_result order(linear_count s0)(binary_arg2 s0)(linear_width s0)value(getmem 32 LittleE 4(sr V_MEM32)(linear_count_pointer s0)) /\
 (linear_prefix order(linear_count s0) ->forall j,j<linear_width s0 ->getmem 32 LittleE 1(sr V_MEM32)(linear_element s0(linear_count s0)+j)=getmem 32 LittleE 1(s0 V_MEM32)(cdecl_arg s0+j)) /\
 lsearch_effects s0 order value(sr V_MEM32) /\lsearch_final_memory s0(sr V_MEM32) /\
 cdecl_returned(s0[V_MEM32:=sr V_MEM32])value x sr /\sr R_DF=s0 R_DF /\x=Addr(getmem 32 LittleE 4(s0 V_MEM32)(s0 R_ESP)).
Proof.
 intros s0 order body prog EXT PRE INSERT t s x sr ENTRY XP UT.
 pose proof(lsearch_correct s0 order body prog EXT PRE INSERT t(Addr 0x6e14e,s)ENTRY)as SA.
 pose proof(satall_trueif_inv prog _ _ _ SA(exec_prog_tail _ _ _ XP)UT)as INV.
 change(lsearch_post s0 order s)in INV;destruct INV as(value & EFFECTS & FINAL & LEAF & DF).
 assert(LOOK:prog s 0x6e14e=Some(1,i386_ret))by(apply EXT;apply lsearch_linked_caller;reflexivity).
 pose proof(exec_prog_final _ _ _ _ XP)as STEP.
 pose proof(cdecl_ret_step _ 0x6e14e _ value s _ _ LOOK LEAF STEP)as RETURN.
 pose proof(termios_return_df _ 0x6e14e s _ _ LOOK STEP)as RDF.
 assert(MEM:sr V_MEM32=s V_MEM32).
 { unfold cdecl_returned in RETURN;psimpl in RETURN;exact(proj1(proj2(proj2(proj2 RETURN)))). }
 exists value;rewrite MEM;split;[apply lsearch_effects_result;assumption|];split;[apply(lsearch_effects_contents s0 order value (s V_MEM32) PRE INSERT EFFECTS)|];split;[exact EFFECTS|];split;[exact FINAL|];split;[exact RETURN|];split;[rewrite RDF;exact DF|].
 pose proof(proj1 RETURN)as PC;psimpl in PC;pose proof(proj1(proj2 FINAL))as RA;rewrite RA in PC;exact PC.
Qed.
