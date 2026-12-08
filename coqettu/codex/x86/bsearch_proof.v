(* bsearch -- musl i386, binary intervals and executed comparator calls

 SPECIFICATION
 void *bsearch(const void *key,const void *base,size_t n,size_t width,
               int (*compare)(const void *,const void *));
 Search a sorted array for key. Return an element comparing equal, choosing any
 duplicate, or zero if none compares equal. Source: local Linux man-pages6.9.1,
 bsearch(3),2024-06-15, paraphrased.

 PROVENANCE
 musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
 SHA256:8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
 ELF0x65073/global0x75073,size86,38 instructions,RET0x750c8.
 Ghidra12.0 PUBLIC, pinned Codex strict global-address typed lifter.
 Model: Written by Codex (OpenAI); checked by Rocq.

 INPUT / OUTPUT
 Original key/base/count/width/comparator are the five cdecl stack arguments.
 For a nonempty array, key bytes and all original element bytes avoid the
 72-byte caller/argument window beginning at entryESP-48. Empty searches need
 neither readable array/key bytes nor a callable comparator. No alignment,
 positive width, supplied hit/stop index, or DF0 requirement is imposed.

 The key-relative comparison order is monotone across original indices. The
 comparator is a proof-carrying typed Picinae program, disjoint from caller
 instructions, with its own complete invariant proof and actual i386 RET.
 Its contract preserves the original key/array bytes and protected caller
 frame, and returns a signed word with the specified comparison sign. Other
 callback memory effects are allowed. This is an explicit callback interface,
 not an assumed implementation or a supplied search result. Concrete returning
 and empty-array callback witnesses are checked separately.

 Executed instructions establish the midpoint, signed-product low word,
 indirect CALL, comparator body/RET, shrinking intervals, base-argument slot
 update and complete four-register ABI restore. Results use original indices
 and 32-bit modular addresses. A matching modular address may itself be zero;
 the contract does not claim that zero implies absence without object bounds.
 The original return address, stack pop, permissions and arbitrary typed DF
 are preserved. Partial correctness only; no termination or concrete access-
 safety claim. The lifter and instruction semantics remain trusted inputs.
 *)
(* Full bsearch correctness with executed proof-carrying comparator calls. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_binary_call i386_termios_speed.
From Picinae.coqettu.codex.x86 Require Import bsearch_i386 i386_array_search bsearch_memory bsearch_world bsearch_support bsearch_extend bsearch_initial bsearch_candidate bsearch_indirect_call bsearch_branches bsearch_right.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma bsearch_caller_precondition:forall s0 order (body:bsearch_body s0 order) a s tl,
 true_inv(get_precondition (bsearch_linked s0 order body) (bsearch_invs s0 order) bsearch_exit a s tl) ->
 true_inv(get_precondition bsearch_i386 (bsearch_invs s0 order) bsearch_exit a s tl).
Proof.
 intros s0 order body a s tl PRE;unfold get_precondition in *.
 destruct (bsearch_exit ((Addr a,s)::tl));[contradiction|].
 destruct (bsearch_i386 s a) as [q|] eqn:RAW.
 - rewrite (bsearch_linked_caller s0 order body s a q RAW) in PRE;exact PRE.
 - pose proof (proj1 (bsearch_cuts_supported s0 order ((Addr a,s)::tl) RAW)) as NONE.
   rewrite NONE in PRE;destruct (bsearch_linked s0 order body s a);contradiction.
Qed.
Theorem bsearch_correct_local:forall s0 order (body:bsearch_body s0 order),
 bsearch_pre s0 ->key_ordered order (search_count s0) ->forall t xs,
 startof t xs=(Addr 0x75073,s0) ->
 satisfies_all (bsearch_linked s0 order body) (bsearch_invs s0 order) bsearch_exit (xs::t).
Proof.
 intros s0 order body PRE0 SORT t xs ENTRY;apply prove_invs.
 - rewrite ostartof_cons.
   assert (AT:nextinv (bsearch_linked s0 order body) (bsearch_invs s0 order) bsearch_exit true ((Addr 0x75073,s0)::nil)) by (eapply nextinv_here;[reflexivity|reflexivity]).
   exact (eq_rect_r (fun initial=>nextinv (bsearch_linked s0 order body) (bsearch_invs s0 order) bsearch_exit true (initial::nil)) AT ENTRY).
 - intros t1 a s t2 UT SPL PRE.
   assert (START:startof t1 (Addr a,s)=(Addr 0x75073,s0)).
   { rewrite <-(startof_prefix _ _ _ _ _ SPL);exact ENTRY. }
   eapply models_at_invariant;[exact (proj1 PRE0)|apply bsearch_linked_welltyped|exact START|].
   intro MDL;clear - PRE PRE0 SORT MDL.
   apply (bsearch_caller_precondition s0 order body a s t1) in PRE.
   destruct_inv 32 PRE.
   all: first [solve [eapply bsearch_indirect_call;eassumption]|
    eapply bsearch_segment_extend;[apply bsearch_linked_caller|]].
   all: first [solve [subst s;apply bsearch_entry_segment]|
    solve [eapply bsearch_setup_segment;[exact PRE0|exact(proj1 PRE)|exact(proj1(proj2 PRE))|exact(proj1(proj2(proj2 PRE)))|exact(proj1(proj2(proj2(proj2 PRE))))|exact(proj2(proj2(proj2(proj2 PRE))))]]|
    solve [apply bsearch_loop_segment;exact PRE]|
    solve [apply bsearch_candidate_segment;exact PRE]|
    solve [apply bsearch_arguments_segment;exact PRE]|
    solve [apply bsearch_compared_segment;assumption]|
    solve [apply bsearch_left_segment;exact PRE]|
    solve [apply bsearch_right_segment;assumption]|
    solve [apply bsearch_empty_segment;exact PRE]|
    solve [apply bsearch_restore_segment;assumption]].
Qed.
Theorem bsearch_correct:forall s0 order (body:bsearch_body s0 order) prog,
 prog_subset (bsearch_linked s0 order body) prog ->bsearch_pre s0 ->key_ordered order (search_count s0) ->forall t xs,
 startof t xs=(Addr 0x75073,s0) ->satisfies_all prog (bsearch_invs s0 order) bsearch_exit (xs::t).
Proof.
 intros s0 order body prog EXT PRE SORT t xs ENTRY.
 eapply satisfies_all_pmono;[exact EXT| |].
 - intros a s tl EX NO.
   assert (RAW:bsearch_i386 s a=None).
   { destruct (bsearch_i386 s a) as [q|] eqn:LOOK;[|reflexivity].
     rewrite (bsearch_linked_caller s0 order body s a q LOOK) in NO;discriminate. }
   exact (proj1 (bsearch_cuts_supported s0 order ((Addr a,s)::tl) RAW)).
 - intros xs' t' START;apply bsearch_correct_local;[exact PRE|exact SORT|exact (eq_trans START ENTRY)].
Qed.
Theorem bsearch_returns:forall s0 order (body:bsearch_body s0 order) prog,
 prog_subset (bsearch_linked s0 order body) prog ->bsearch_pre s0 ->key_ordered order (search_count s0) ->forall t s x sr,
 startof t (Addr 0x750c8,s)=(Addr 0x75073,s0) ->
 exec_prog prog ((x,sr)::(Addr 0x750c8,s)::t) ->unterminated bsearch_exit t ->
 exists lo value,lo<=search_count s0 /\array_search_result order (search_count s0) (binary_arg2 s0) (search_width s0) value /\
 bsearch_world s0 lo (sr V_MEM32) /\cdecl_returned (s0[V_MEM32:=sr V_MEM32]) value x sr /\sr R_DF=s0 R_DF /\
 x=Addr(getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
 intros s0 order body prog EXT PRE SORT t s x sr ENTRY XP UT.
 pose proof (bsearch_correct s0 order body prog EXT PRE SORT t (Addr 0x750c8,s) ENTRY) as SA.
 pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as INV.
 change (bsearch_post s0 order s) in INV.
 destruct INV as (lo & value & LIMIT & RESULT & WORLD & LEAF & DF).
 assert (LOOK:prog s 0x750c8=Some(1,i386_ret)) by (apply EXT;apply bsearch_linked_caller;reflexivity).
 pose proof (exec_prog_final _ _ _ _ XP) as STEP.
 pose proof (cdecl_ret_step _ 0x750c8 _ value s _ _ LOOK LEAF STEP) as RETURN.
 pose proof (termios_return_df _ 0x750c8 s _ _ LOOK STEP) as RDF.
 assert (MEM:sr V_MEM32=s V_MEM32).
 { unfold cdecl_returned in RETURN;psimpl in RETURN;exact (proj1(proj2(proj2(proj2 RETURN)))). }
 exists lo,value;split;[exact LIMIT|];split;[exact RESULT|];rewrite MEM;split;[exact WORLD|];split;[exact RETURN|];split;[rewrite RDF;exact DF|].
 pose proof (proj1 RETURN) as PC;psimpl in PC.
 destruct WORLD as [_ [[RA _] _]];rewrite RA in PC;exact PC.
Qed.
