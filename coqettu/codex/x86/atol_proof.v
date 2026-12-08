(* atol -- musl i386, original-input ASCII decimal parsing

 SPECIFICATION
 long atol(const char *nptr);
 Skip initial ASCII whitespace (9..13 or32), consume at most one '+'/'-', then
 the maximal decimal digit prefix. Return its signed value; no digits means0.
 Source: local Linux man-pages6.9.1, atol(3),2024-06-15, paraphrased. This binary
 performs no overflow checks. The machine contract covers exact modulo2^32
 results even on overflow; a value corollary gives the mathematical signed
 integer whenever representable, including LONG_MIN.

 PROVENANCE
 musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
 SHA256:8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
 ELF0x2ece0/global0x3ece0, RET0x3ed3c, image base0x10000.
 Ghidra12.0 PUBLIC, pinned Codex strict global-address typed lifter.
 Model: Written by Codex (OpenAI); checked by Rocq.

 INPUT / OUTPUT
 Original input pointer at entry ESP+4; declared register widths. The original
 input through each nonzero prefix and its next byte avoids the saved EBX word
 at entryESP-4. No input length, digit count, stopping witness, alignment or
 artificial value bound is assumed. All byte representations are covered.
 Execution supplies whitespace length, optional sign and digit count in the
 original memory. EAX is the exact signed modular value. Memory records only
 the EBX save; saved registers, stack, permissions and original return address
 are proved, including the RET pop. Partial correctness in arbitrary containing
 programs; no termination or concrete access-success claim.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_strings i386_bits.
From Picinae.coqettu.codex.x86 Require Import i386_decimal i386_decimal32 i386_decimal_tests i386_decimal_math
 atol_i386 atol_support atol_paths_space atol_paths_sign atol_paths_digits atol_paths_return.
From Stdlib Require Import NArith ZArith Lia Bool.
Import X86Notations.
Open Scope N.
Theorem atol_correct_local:forall s0 (PRE0:decimal32_pre s0) t xs
 (ENTRY:startof t xs=(Addr 0x3ece0,s0)),satisfies_all atol_i386 (atol_invs s0) atol_exit (xs::t).
Proof.
 intros s0 PRE0 t xs ENTRY;apply prove_invs.
 - simpl;rewrite ENTRY;x86_step;reflexivity.
 - intros t1 a s t2 UT SPL PRE;clear - PRE PRE0;destruct_inv 32 PRE.
   all: try solve [subst s;apply atol_entry_segment].
   all: eauto using atol_setup_segment,atol_spaces_segment,atol_sign_segment,atol_start_segment,
     atol_digit_load_segment,atol_digit_step_segment,atol_finish_segment,atol_pop_segment.
Qed.
Theorem atol_correct:forall prog (EXT:prog_subset atol_i386 prog) s0 (PRE0:decimal32_pre s0) t xs
 (ENTRY:startof t xs=(Addr 0x3ece0,s0)),satisfies_all prog (atol_invs s0) atol_exit (xs::t).
Proof.
 intros prog EXT s0 PRE0 t xs ENTRY;eapply satisfies_all_pmono;[exact EXT| |].
 - intros a s tl EX NO;unfold atol_invs,atol_i386 in *.
   destruct a as [|a];[reflexivity|]. repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
 - intros xs' t' START;apply atol_correct_local;[exact PRE0|];rewrite START;exact ENTRY.
Qed.
Theorem atol_returns:forall prog (EXT:prog_subset atol_i386 prog) s0 (PRE0:decimal32_pre s0) t s x s'
 (ENTRY:startof t (Addr 0x3ed3c,s)=(Addr 0x3ece0,s0))
 (XP:exec_prog prog ((x,s')::(Addr 0x3ed3c,s)::t)) (UT:unterminated atol_exit t),
 exists w step neg k,decimal_outcome (s0 V_MEM32) (cdecl_arg s0) w step neg k /\
 cdecl_returned (save_ebx_reference s0) (decimal_result 32 (s0 V_MEM32) (cdecl_arg s0) w step neg k) x s' /\
 x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
 intros prog EXT s0 PRE0 t s x s' ENTRY XP UT.
 pose proof (atol_correct prog EXT s0 PRE0 t (Addr 0x3ed3c,s) ENTRY) as SA.
 pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as INV.
 change (decimal32_post s0 s) in INV;destruct INV as (w & step & neg & k & OUTCOME & POST).
 assert (RETURN:cdecl_returned (save_ebx_reference s0)
  (decimal_result 32 (s0 V_MEM32) (cdecl_arg s0) w step neg k) x s').
 { eapply cdecl_ret_step with (p:=prog) (ret:=0x3ed3c) (s:=s);
   [apply EXT;reflexivity|exact POST|exact (exec_prog_final _ _ _ _ XP)]. }
 exists w,step,neg,k;split;[exact OUTCOME|]. split;[exact RETURN|].
 pose proof (proj1 RETURN) as ADDRESS;unfold save_ebx_reference in ADDRESS;simpl_stores in ADDRESS.
 pose proof (save_ebx_stack_word s0 0 ltac:(lia)) as RA;rewrite N.add_0_l in RA;rewrite RA in ADDRESS;exact ADDRESS.
Qed.
Theorem atol_result_math:forall m p w step (neg:bool) k,
 (if neg then decimal_value m p (w+step) k<=2^31 else decimal_value m p (w+step) k<2^31) ->
 toZ 32 (decimal_result 32 m p w step neg k)=
 (if neg then -Z.of_N (decimal_value m p (w+step) k) else Z.of_N (decimal_value m p (w+step) k))%Z.
Proof. intros;unfold decimal_result;apply decimal_signed_result32;assumption. Qed.
