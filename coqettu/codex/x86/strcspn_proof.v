(* strcspn -- musl i386, original reject-set prefix length

 SPECIFICATION
 size_t strcspn(const char *s,const char *reject);
 Return the initial input prefix containing no byte from reject, stopping at
 the first reject member or input NUL. Source: local strcspn(3), Linux
 man-pages6.9.1,2024-05-02 (paraphrased; shared strspn/strcspn page).

 PROVENANCE
 musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
 SHA256:8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
 ELF0x2f440/global0x3f440,RET0x3f47a,image base0x10000,57 reachable instructions.
 Ghidra12.0 PUBLIC, pinned Codex strict global-address typed lifter.
 Model: Written by Codex (OpenAI); checked by Rocq.

 INPUT / OUTPUT
 Original input/reject pointers at ESP+4/+8, declared register widths and DF0.
 Original input4-byte reads through each nonzero prefix and reject byte reads
 through each nonzero prefix avoid the112-byte enclosing write frame belowESP.
 No caller length, reject-set size, stopping witness or alignment premise.
 The executed short-reject CALLstrchrnul includes its NUL/strlen path. The main
 path composes CALLmemset(table,0,32), constructs all256 character membership
 bits, and scans the original input to its first NUL or original reject member.
 Execution derives the stopping index, its32-bit bound and exact EAX length.
 Memory outside the enclosing frame is unchanged, original reached input/reject
 bytes are preserved, saved ESI/BX and all ABI registers/permissions/DF0 restored,
 original return address retained, and RET pops4 bytes. Partial correctness in
 any containing linked program; no termination or concrete access-success claim.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_strings i386_binary_call i386_memory i386_calls i386_zero_call memset_i386 strchrnul_i386 strchrnul_support strlen_i386 pc_thunk_bx_i386.
From Picinae.coqettu.codex.x86 Require Import i386_byte_set i386_string_span i386_span_stack strcspn_i386 strcspn_support
 strcspn_paths_initial strcspn_paths_setup strcspn_paths_branch strcspn_paths_table strcspn_paths_scan strcspn_paths_bit strcspn_paths_return strcspn_paths_calls.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Theorem strcspn_correct_local:forall s0 (PRE0:span_pre s0) t xs (ENTRY:startof t xs=(Addr 0x3f440,s0)),
 satisfies_all strcspn_linked (strcspn_invs s0) strcspn_exit (xs::t).
Proof.
 intros s0 PRE0 t xs ENTRY;apply prove_invs.
 - simpl;rewrite ENTRY;x86_step;reflexivity.
 - intros t1 a s t2 UT SPL PRE.
   assert (START:startof t1 (Addr a,s)=(Addr 0x3f440,s0)) by (rewrite <-(startof_prefix _ _ _ _ _ SPL);exact ENTRY).
   eapply models_at_invariant;[exact (proj1 PRE0)|apply strcspn_linked_welltyped|exact START|].
   intro MDL;clear - PRE PRE0 MDL;destruct_inv 32 PRE.
   all: try solve [subst s;apply strcspn_entry_segment;exact PRE0].
   all: eauto using strcspn_pic_segment,strcspn_setup_segment,strcspn_branch_segment,strcspn_fill_setup_segment,
    strcspn_short_setup_segment,strcspn_actual_fill_segment,strcspn_actual_search_segment,
    strcspn_filled_segment,strcspn_build_segment,strcspn_scan_setup_segment,strcspn_scan_load_segment,
    strcspn_scan_bit_segment,strcspn_count_segment,strcspn_short_count_segment,strcspn_restore_segment.
Qed.
Theorem strcspn_correct:forall prog (EXT:prog_subset strcspn_linked prog) s0 (PRE0:span_pre s0) t xs
 (ENTRY:startof t xs=(Addr 0x3f440,s0)),satisfies_all prog (strcspn_invs s0) strcspn_exit (xs::t).
Proof.
 intros prog EXT s0 PRE0 t xs ENTRY;eapply satisfies_all_pmono;[exact EXT| |].
 - intros a s tl EX NO;unfold strcspn_invs,strcspn_linked,strchrnul_linked,updateall2,updateall,strcspn_i386,memset_i386,strchrnul_i386,strlen_i386,pc_thunk_bx_i386 in *.
   destruct a as [|a];[reflexivity|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
 - intros xs' t' START;apply strcspn_correct_local;[exact PRE0|rewrite START;exact ENTRY].
Qed.
Theorem strcspn_returns:forall prog (EXT:prog_subset strcspn_linked prog) s0 (PRE0:span_pre s0) t s x s'
 (ENTRY:startof t (Addr 0x3f47a,s)=(Addr 0x3f440,s0))
 (XP:exec_prog prog ((x,s')::(Addr 0x3f47a,s)::t)) (UT:unterminated strcspn_exit t),
 exists m k,string_span_stop (s0 V_MEM32) (cdecl_arg s0) (binary_arg2 s0) k /\k<2^32 /\
 span_memory_frame s0 m /\cdecl_returned (s0[V_MEM32:=m]) k x s' /\s' R_DF=0 /\
 x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
 intros prog EXT s0 PRE0 t s x s' ENTRY XP UT.
 pose proof (strcspn_correct prog EXT s0 PRE0 t (Addr 0x3f47a,s) ENTRY) as SA.
 pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as INV.
 change (strcspn_post s0 s) in INV;destruct INV as (k & MF & POST & DF & STOP).
 assert (LOOK:prog s 0x3f47a=Some (1,i386_ret)) by (apply EXT;apply strcspn_linked_caller;reflexivity).
 pose proof (exec_prog_final _ _ _ _ XP) as STEP.
 pose proof (cdecl_ret_step prog 0x3f47a _ _ s x s' LOOK POST STEP) as RETURN.
 exists (s V_MEM32),k;split;[exact STOP|]. split;[exact (string_span_stop_bound (s0 V_MEM32) (cdecl_arg s0) (binary_arg2 s0) k STOP)|].
 split;[exact MF|]. split;[exact RETURN|]. split;[exact (zero_ret_step_df prog 0x3f47a s x s' LOOK DF STEP)|].
 pose proof (proj1 RETURN) as PC;simpl_stores in PC.
 pose proof (span_above_read s0 (s V_MEM32) 0 MF ltac:(clear;lia)) as RA;rewrite N.add_0_l in RA;rewrite RA in PC;exact PC.
Qed.
Lemma strcspn_original_inputs_preserved:forall s0 m,span_pre s0 ->span_memory_frame s0 m ->
 (forall k,nonzero_prefix (s0 V_MEM32) (cdecl_arg s0) k ->getmem 32 LittleE 1 m (cdecl_arg s0+k)=getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+k)) /\
 (forall r,nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) r ->getmem 32 LittleE 1 m (binary_arg2 s0+r)=getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+r)).
Proof. intros s0 m PRE FRAME;split;intros;[apply span_input_read|apply span_reject_read];assumption. Qed.
