(* setjmp (also _setjmp, __setjmp) -- musl 1.2.6 (Alpine 1.2.6-r6), aarch64,
   hand-written assembly (src/setjmp/aarch64/setjmp.s)

   SEMANTICS
   ---------
   musl's src/setjmp/aarch64/setjmp.s:
       setjmp: stp x19,x20,[x0,#0]   ... stp x27,x28,[x0,#64]
               stp x29,x30,[x0,#80]; mov x2,sp; str x2,[x0,#104]
               stp d8,d9,[x0,#112]   ... stp d14,d15,[x0,#160]
               mov x0,#0; ret
   i.e. the callee-saved integer registers x19..x28, the frame pointer x29,
   the return address x30, the stack pointer and the low 64 bits of the
   callee-saved FP/SIMD registers v8..v15 (d8..d15) are stored into the
   jmp_buf at x0 (offsets 0..0x58, 0x68, 0x70..0xa8; offset 0x60 is not
   written), and 0 is returned.  The "returns again" behaviour is
   longjmp's (proofs/longjmp_proof.v); this file specifies the direct call.

   SPECIFICATION (man 3 setjmp, Linux man-pages 6.9.1)
   ---------------------------------------------------
     SYNOPSIS
            int setjmp(jmp_buf env);
     DESCRIPTION
            The setjmp() function saves various information about the calling
            environment (typically, the stack pointer, the instruction pointer,
            possibly the values of other registers and the signal mask) in the
            buffer env for later use by longjmp().  In this case, setjmp()
            returns 0.
     RETURN VALUE
            setjmp() and sigsetjmp() return 0 when called directly; on the
            "fake" return that occurs after longjmp() or siglongjmp(), the
            nonzero value specified in val is returned.

   PROVENANCE
   ----------
   Binary:  alpine_musl/aarch64/lib/libc.musl-aarch64.so.1 (symlink to
            ld-musl-aarch64.so.1), from musl-1.2.6-r6.apk (Alpine aarch64,
            apk sha256 180b2e52dbd452919c3271ed9dddf06826cee9a387650c81c00c7ac393031c5b)
            sha256 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
            setjmp = _setjmp = __setjmp at 0x51c0c (ELF vaddr); 0x151c0c in Ghidra
            (image base 0x100000)
   Lifter:  Ghidra 12.0 PUBLIC (headless, pyghidraRun) + pcode2coq_headless.py,
            our copy in ../lifter (picinae-llm tools/ghidra-lifter at a4bae9c +
            local fixes, see ../lifter/README_GROK.md), options
            --globalAddressing --typeCheck, project aarch64/ghidra2;
            see ../lifted/setjmp_armv8.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS64)
   ------------------------------------
   Input:   entry store s0 (X0 = env pointer a = s0 R_X0, memory s0 V_MEM64).
   Output:  at RET (0x151c40): X0 = 0, SP = s0 R_SP, X30 = s0 R_X30 and
            memory = sj_env s0 = s0's memory with the 8-byte stores
              a+8i := x(19+i) (i = 0..10, x29 at a+80), a+88 := x30,
              a+104 := sp, a+112+8j := low 64 bits of z(8+j) (j = 0..7)
            (addresses modulo 2^64; a store keeps the low 64 bits of its value).
            Separately: setjmp writes no AAPCS64 callee-saved register
            (setjmp_preserves_callee_saved).  Partial correctness only.
 *)

From Stdlib Require Import Utf8 NArith ZArith Lia List.
Require Import Picinae_armv8.
From Grok.lifted Require Import setjmp_armv8.
From Grok.lib Require Import GrokCommon GrokStep.
Import ARM8Notations.
Open Scope N.

Theorem setjmp_welltyped: welltyped_prog arm8typctx setjmp_armv8.
Proof. Picinae_typecheck. Qed.

Theorem setjmp_preserves_callee_saved:
  ∀ r, In r aapcs64_callee_saved ->
  forall_endstates setjmp_armv8 (fun _ s _ s' => s r = s' r).
Proof. prove_regs_noassign. Qed.

Definition sj_env (s0: store) : memory :=
  let a := s0 R_X0 in
  s0 V_MEM64 [Ⓠ a := s0 R_X19] [Ⓠ 8 + a := s0 R_X20] [Ⓠ 16 + a := s0 R_X21] [Ⓠ 24 + a := s0 R_X22]
    [Ⓠ 32 + a := s0 R_X23] [Ⓠ 40 + a := s0 R_X24] [Ⓠ 48 + a := s0 R_X25] [Ⓠ 56 + a := s0 R_X26]
    [Ⓠ 64 + a := s0 R_X27] [Ⓠ 72 + a := s0 R_X28] [Ⓠ 80 + a := s0 R_X29] [Ⓠ 88 + a := s0 R_X30]
    [Ⓠ 104 + a := s0 R_SP]
    [Ⓠ 112 + a := s0 R_Z8] [Ⓠ 120 + a := s0 R_Z9] [Ⓠ 128 + a := s0 R_Z10] [Ⓠ 136 + a := s0 R_Z11]
    [Ⓠ 144 + a := s0 R_Z12] [Ⓠ 152 + a := s0 R_Z13] [Ⓠ 160 + a := s0 R_Z14] [Ⓠ 168 + a := s0 R_Z15].

Section Invariants.
  Variable s0 : store.
  Definition invs T (Inv Post: inv_type T) (NoInv:T) (s:store) (x:addr) : T :=
    match x with
    | 0x151c0c => Inv 0 (s = s0)
    | 0x151c40 => Post 0 (s R_X0 = 0 /\ s R_SP = s0 R_SP /\ s R_X30 = s0 R_X30 /\ s V_MEM64 = sj_env s0)
    | _ => NoInv
    end.
  Definition setjmp_exits := make_exits 0 setjmp_armv8 invs.
  Definition setjmp_invs := make_invs 0 setjmp_armv8 invs.
End Invariants.

Theorem setjmp_partial_correctness:
  ∀ prog s t xs'
    (PROG: prog_subset setjmp_armv8 prog)
    (ENTRY: startof t xs' = (Addr 0x151c0c, s))
    (MDL: models arm8typctx s),
  satisfies_all prog (setjmp_invs s) (setjmp_exits s) (xs'::t).
Proof.
  intros.
  eapply satisfies_all_pmono with (p1:=setjmp_armv8). exact PROG.
    intros x s1 t1 EXIT NOCODE. unfold setjmp_invs, make_invs. rewrite NOCODE. reflexivity.
    intros xs1 t1 START. rewrite ENTRY in START.
    clear - MDL START. rename t1 into t. rename xs1 into xs'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. arm8_step. reflexivity.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply setjmp_welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  subst s1.
  repeat arm8_step.
  split. reflexivity. split. reflexivity. split. reflexivity.
  unfold sj_env. reflexivity.
Qed.
