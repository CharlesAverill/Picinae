(* atoll -- musl i386, original-memory ASCII decimal parsing

 SPECIFICATION
 long long atoll(const char *nptr);
 Skip initial ASCII whitespace (9..13 or32), one optional '+'/'-', then the
 maximal decimal digit prefix. No digits gives0. Source: local Linux man-pages
 6.9.1, atoi(3),2024-06-15, paraphrased. Exact machine behavior is signed
 modular64-bit accumulation; mathematical agreement is proved when representable.

 PROVENANCE
 musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
 SHA256:8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
 ELF0x20d80/global0x30d80, RET0x30dfd, image base0x10000.
 Ghidra12.0 PUBLIC, pinned Codex strict global-address typed lifter.
 Model: Written by Codex (OpenAI); checked by Rocq.

 INPUT / OUTPUT
 Original input pointer at entry ESP+4, architectural register widths. Original
 input through each nonzero prefix and the following byte avoids the16 saved
 bytes at entryESP-16. No caller length, stopping witness, alignment restriction
 or artificial value bound. Execution derives original whitespace/sign/digit
 indices. The64-bit value is returned in EDX:EAX, with exact four-register-save
 memory and full callee-saved-register, stack, permissions and original-address
 return contract. Partial correctness in arbitrary containing programs.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_stack4 i386_strings i386_bits i386_abs64.
From Picinae.coqettu.codex.x86 Require Import i386_decimal i386_decimal64 i386_decimal_tests i386_decimal_math i386_decimal_pair
 atoll_i386 atoll_support atoll_paths_space atoll_paths_sign atoll_paths_digits atoll_paths_step atoll_paths_return.
From Stdlib Require Import NArith ZArith Lia Bool.
Import X86Notations.
Open Scope N.
Theorem atoll_correct_local:forall s0 (PRE0:decimal64_pre s0) t xs
 (ENTRY:startof t xs=(Addr 0x30d80,s0)),satisfies_all atoll_i386 (atoll_invs s0) atoll_exit (xs::t).
Proof.
 intros s0 PRE0 t xs ENTRY;apply prove_invs.
 - simpl;rewrite ENTRY;x86_step;reflexivity.
 - intros t1 a s t2 UT SPL PRE;clear - PRE PRE0;destruct_inv 32 PRE.
   all: try solve [subst s;apply atoll_entry_segment].
   all: eauto using atoll_setup_segment,atoll_spaces_segment,atoll_sign_segment,atoll_start_segment,
     atoll_digit_load_segment,atoll_digit_step_segment,atoll_finish_segment,atoll_pop_segment.
Qed.
Theorem atoll_correct:forall prog (EXT:prog_subset atoll_i386 prog) s0 (PRE0:decimal64_pre s0) t xs
 (ENTRY:startof t xs=(Addr 0x30d80,s0)),satisfies_all prog (atoll_invs s0) atoll_exit (xs::t).
Proof.
 intros prog EXT s0 PRE0 t xs ENTRY;eapply satisfies_all_pmono;[exact EXT| |].
 - intros a s tl EX NO;unfold atoll_invs,atoll_i386 in *.
   destruct a as [|a];[reflexivity|]. repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
 - intros xs' t' START;apply atoll_correct_local;[exact PRE0|];rewrite START;exact ENTRY.
Qed.
Theorem atoll_returns:forall prog (EXT:prog_subset atoll_i386 prog) s0 (PRE0:decimal64_pre s0) t s x s'
 (ENTRY:startof t (Addr 0x30dfd,s)=(Addr 0x30d80,s0))
 (XP:exec_prog prog ((x,s')::(Addr 0x30dfd,s)::t)) (UT:unterminated atoll_exit t),
 exists w step neg k,decimal_outcome (s0 V_MEM32) (cdecl_arg s0) w step neg k /\
 cdecl_returned (decimal64_reference s0) (s R_EAX) x s' /\
 decimal_pair (s' R_EAX) (s' R_EDX)=decimal_result 64 (s0 V_MEM32) (cdecl_arg s0) w step neg k /\
 x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
 intros prog EXT s0 PRE0 t s x s' ENTRY XP UT.
 pose proof (atoll_correct prog EXT s0 PRE0 t (Addr 0x30dfd,s) ENTRY) as SA.
 pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as INV.
 change (decimal64_post s0 s) in INV;destruct INV as (w & step & neg & k & OUTCOME & POST & PAIR).
 assert (LOOK:prog s 0x30dfd=Some (1,i386_ret)) by (apply EXT;reflexivity).
 pose proof (exec_prog_final _ _ _ _ XP) as STEP.
 pose proof (cdecl_ret_step prog 0x30dfd _ _ s x s' LOOK POST STEP) as RETURN.
 pose proof (cdecl_ret_preserves_edx prog 0x30dfd s x s' LOOK STEP) as DX.
 exists w,step,neg,k;split;[exact OUTCOME|]. split;[exact RETURN|]. split.
 - rewrite (proj1 (proj2 RETURN)),DX;exact PAIR.
 - pose proof (proj1 RETURN) as ADDRESS;unfold decimal64_reference in ADDRESS;simpl_stores in ADDRESS.
   pose proof (save4_stack_word s0 None 0 ltac:(lia)) as RA;unfold save4_memory in RA.
   rewrite N.add_0_l in RA;rewrite RA in ADDRESS;exact ADDRESS.
Qed.
Theorem atoll_result_math:forall m p w step (neg:bool) k,
 (if neg then decimal_value m p (w+step) k<=2^63 else decimal_value m p (w+step) k<2^63) ->
 toZ 64 (decimal_result 64 m p w step neg k)=
 (if neg then -Z.of_N (decimal_value m p (w+step) k) else Z.of_N (decimal_value m p (w+step) k))%Z.
Proof. intros;unfold decimal_result;apply decimal_signed_result64;assumption. Qed.
