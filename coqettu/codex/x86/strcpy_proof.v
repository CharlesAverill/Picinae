(* strcpy -- musl i386, composition with checked stpcpy

   SPECIFICATION
   char *strcpy(char *restrict dst,const char *restrict src);
   Copy the original source through its first NUL and return dst.
   Source: local Linux man-pages6.9.1, strcpy/stpcpy(3),2024-06-15,
   paraphrased (/usr/share/man/man3/strcpy.3.gz).

   PROVENANCE
   musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
   SHA256:8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
   ELF0x66082/global0x76082, RET0x76099, image base0x10000.
   Ghidra12.0 PUBLIC, pinned Codex strict global-address typed lifter.
   Model: Written by Codex (OpenAI); checked by Rocq.

   INPUT / OUTPUT
   Original destination/source at entry ESP+4/+8 and declared register widths.
   Destination through each reached nonzero source prefix avoids the56-byte
   stack/argument window startingESP-40. Reached source word reads avoid the
   forty-byte write frame and preceding destination writes. No input length,
   stopping witness, arbitrary size bound or alignment restriction is assumed.
   Compose the direct CALLstpcpy, including all byte/word-copy paths. Execution
   supplies the first NUL and copy length. Exact memory contains three argument/
   call words, ESI/BX saves, frozen-source byte copy and terminating NUL.
   Prove original-source contents, EAXdst, all saved registers, original return
   address, ESP adjustment and permissions in arbitrary containing programs.
   Partial correctness; no termination or concrete access-success claim.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import
 i386_common i386_stack i386_stack2 i386_deep_stack i386_strings i386_binary_call
 i386_string_copy i386_byte_copy i386_copy_call i386_calls stpcpy_i386 stpcpy_proof strcpy_i386.
From Picinae.coqettu.codex.x86 Require Import strcpy_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Theorem strcpy_correct_local:forall s0 (PRE0:strcpy_pre s0) t xs
 (ENTRY:startof t xs=(Addr 0x76082,s0)),
 satisfies_all strcpy_linked (strcpy_invs s0) strcpy_exit (xs::t).
Proof.
 intros s0 PRE0 t xs ENTRY. apply prove_invs.
 - simpl. rewrite ENTRY. x86_step;reflexivity.
 - intros t1 a s t2 UT SPL PRE.
   assert (START:startof t1 (Addr a,s)=(Addr 0x76082,s0)).
   { rewrite <-(startof_prefix _ _ _ _ _ SPL);exact ENTRY. }
   eapply models_at_invariant;[exact (proj1 PRE0)|apply strcpy_linked_welltyped|exact START|].
   intro MDL. clear - PRE PRE0 MDL. destruct_inv 32 PRE.
   + subst s. repeat x86_step.
     unfold copy_call_frame,strcpy_m2,strcpy_m1;psimpl.
     unfold cdecl_arg,binary_arg2. repeat split;reflexivity.
   + ISA_invseek. eapply models_after_steps with (t1:=nil);
       [exact MDL|apply strcpy_linked_welltyped|].
     intro CMDL. apply strcpy_stpcpy_call;[exact PRE0|exact CMDL|].
     unfold copy_call_frame in *. destruct PRE as (MEM & SP & BX & SI & DI & BP & RD & WR).
     unfold strcpy_entry;psimpl. rewrite MEM,SP;psimpl.
     repeat split;first[reflexivity|assumption].
   + destruct PRE as (k & F & FIRST). unfold copy_call_frame in F.
     destruct F as (MEM & SP & BX & SI & DI & BP & RD & WR).
     pose proof (proj1 PRE0 R_ESP 32 eq_refl) as SPB.
     pose proof (strcpy_endmem_stack s0 k 4 PRE0 (proj1 (proj2 FIRST)) ltac:(lia)) as ARG.
     repeat x86_step. unfold strcpy_post,cdecl_leaf_post,cdecl_leaf_frame;psimpl.
     exists k. split;[exact FIRST|].
     rewrite ?getmem_mod_l. rewrite ARG.
     try rewrite (N.mod_small (s0 R_ESP) (2^32) SPB).
     unfold cdecl_arg. repeat split;first[reflexivity|assumption].
Qed.
Theorem strcpy_correct:forall prog (EXT:prog_subset strcpy_linked prog)
 s0 (PRE0:strcpy_pre s0) t xs (ENTRY:startof t xs=(Addr 0x76082,s0)),
 satisfies_all prog (strcpy_invs s0) strcpy_exit (xs::t).
Proof.
 intros prog EXT s0 PRE0 t xs ENTRY. eapply satisfies_all_pmono;[exact EXT| |].
 - intros a s tl EX NO. unfold strcpy_invs,strcpy_linked,updateall2,updateall,strcpy_i386,stpcpy_i386 in *.
   destruct a as [|a];[reflexivity|].
   repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
 - intros xs' t' START. apply strcpy_correct_local;[exact PRE0|]. rewrite START;exact ENTRY.
Qed.
Theorem strcpy_returns:forall prog (EXT:prog_subset strcpy_linked prog)
 s0 (PRE0:strcpy_pre s0) t s x s'
 (ENTRY:startof t (Addr 0x76099,s)=(Addr 0x76082,s0))
 (XP:exec_prog prog ((x,s')::(Addr 0x76099,s)::t)) (UT:unterminated strcpy_exit t),
 exists k,first_nul (s0 V_MEM32) (binary_arg2 s0) k /\string_copy_contents s0 k (s' V_MEM32) /\
 cdecl_returned (s0[V_MEM32:=strcpy_endmem s0 k]) (cdecl_arg s0) x s' /\
 x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
 intros prog EXT s0 PRE0 t s x s' ENTRY XP UT.
 pose proof (strcpy_correct prog EXT s0 PRE0 t (Addr 0x76099,s) ENTRY) as SA.
 pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as INV.
 change (strcpy_post s0 s) in INV. destruct INV as [k [FIRST POST]].
 assert (RETURN:cdecl_returned (s0[V_MEM32:=strcpy_endmem s0 k]) (cdecl_arg s0) x s').
 { eapply cdecl_ret_step with (p:=prog) (ret:=0x76099) (s:=s).
   - apply EXT. apply strcpy_linked_caller;reflexivity.
   - exact POST.
   - exact (exec_prog_final _ _ _ _ XP). }
 exists k. split;[exact FIRST|]. split.
 - rewrite (proj1 (proj2 (proj2 (proj2 RETURN)))). simpl_stores.
   apply strcpy_contents;[exact PRE0|exact (proj1 (proj2 FIRST))].
 - split;[exact RETURN|]. pose proof (proj1 RETURN) as ADDRESS. simpl_stores in ADDRESS.
   pose proof (strcpy_endmem_stack s0 k 0 PRE0 (proj1 (proj2 FIRST)) ltac:(lia)) as RA.
   rewrite N.add_0_l in RA. rewrite RA in ADDRESS;exact ADDRESS.
Qed.
