(* longjmp (also _longjmp) -- musl 1.2.6 (Alpine 1.2.6-r6), aarch64,
   hand-written assembly (src/setjmp/aarch64/longjmp.s)

   SEMANTICS
   ---------
   musl's src/setjmp/aarch64/longjmp.s:
       longjmp: ldp x19,x20,[x0,#0]  ... ldp x27,x28,[x0,#64]
                ldp x29,x30,[x0,#80]; ldr x2,[x0,#104]; mov sp,x2
                ldp d8,d9,[x0,#112]  ... ldp d14,d15,[x0,#160]
                cmp w1,0; csinc w0,w1,wzr,ne; br x30
   i.e. it reloads everything setjmp (proofs/setjmp_proof.v) saved in the
   jmp_buf at x0 and branches to the saved return address with
   W0 = val, or 1 if val is 0.  Reached from the buffer written by setjmp,
   this makes setjmp "return again" with that value.

   SPECIFICATION (man 3 longjmp, Linux man-pages 6.9.1)
   ----------------------------------------------------
     SYNOPSIS
            [[noreturn]] void longjmp(jmp_buf env, int val);
     DESCRIPTION
            The longjmp() function uses the information saved in env to
            transfer control back to the point where setjmp() was called and
            to restore ("rewind") the stack to its state at the time of the
            setjmp() call.  In addition, and depending on implementation, the
            values of some other registers and the process signal mask may be
            restored to their state at the time of the setjmp() call.
            Following a successful longjmp(), execution continues as if
            setjmp() had returned for a second time.  This "fake" return can
            be distinguished from a true setjmp() call because the "fake"
            return returns the value provided in val.  If the programmer
            mistakenly passes the value 0 in val, the "fake" return will
            instead return 1.
     RETURN VALUE
            These functions never return.

   PROVENANCE
   ----------
   Binary:  alpine_musl/aarch64/lib/libc.musl-aarch64.so.1 (symlink to
            ld-musl-aarch64.so.1), from musl-1.2.6-r6.apk (Alpine aarch64,
            apk sha256 180b2e52dbd452919c3271ed9dddf06826cee9a387650c81c00c7ac393031c5b)
            sha256 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
            longjmp = _longjmp at 0x51bd0 (ELF vaddr); 0x151bd0 in Ghidra
            (image base 0x100000)
   Lifter:  Ghidra 12.0 PUBLIC (headless, pyghidraRun) + pcode2coq_headless.py,
            our copy in ../lifter (picinae-llm tools/ghidra-lifter at a4bae9c +
            local fixes, see ../lifter/README_GROK.md), options
            --globalAddressing --typeCheck, project aarch64/ghidra2;
            see ../lifted/longjmp_armv8.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS64)
   ------------------------------------
   Input:   entry store s0: X0 = env pointer a = s0 R_X0, X1 = val, memory m = s0 V_MEM64.
   Output:  at the final BR X30 (0x151c08), before control leaves:
            X0 = lj_val s0 = (val mod 2^32 if that is nonzero, else 1);
            lj_regs s0 s: X19..X28 = m[a+0..a+72], X29 = m[a+80], X30 = m[a+88]
            (the branch target), SP = m[a+104], Z8..Z15 = m[a+112..a+168]
            (8-byte little-endian reads, addresses mod 2^64; the lift writes
            each d register as the zero-extended 64-bit load);
            memory unchanged.  Partial correctness only.
 *)

From Stdlib Require Import Utf8 NArith ZArith Lia List.
Require Import Picinae_armv8.
From Grok.lifted Require Import longjmp_armv8.
From Grok.lib Require Import GrokCommon GrokStep.
Import ARM8Notations.
Open Scope N.

Theorem longjmp_welltyped: welltyped_prog arm8typctx longjmp_armv8.
Proof. Picinae_typecheck. Qed.



Definition lj_val (s0: store) : N := if s0 R_X1 mod 2^32 =? 0 then 1 else s0 R_X1 mod 2^32.
Definition lj_regs (s0 s: store) : Prop :=
  let m := s0 V_MEM64 in let a := s0 R_X0 in
  s R_X19 = m Ⓠ[a] /\ s R_X20 = m Ⓠ[8 + a] /\ s R_X21 = m Ⓠ[16 + a] /\ s R_X22 = m Ⓠ[24 + a] /\
  s R_X23 = m Ⓠ[32 + a] /\ s R_X24 = m Ⓠ[40 + a] /\ s R_X25 = m Ⓠ[48 + a] /\ s R_X26 = m Ⓠ[56 + a] /\
  s R_X27 = m Ⓠ[64 + a] /\ s R_X28 = m Ⓠ[72 + a] /\ s R_X29 = m Ⓠ[80 + a] /\ s R_X30 = m Ⓠ[88 + a] /\
  s R_SP = m Ⓠ[104 + a] /\
  s R_Z8 = m Ⓠ[112 + a] /\ s R_Z9 = m Ⓠ[120 + a] /\ s R_Z10 = m Ⓠ[128 + a] /\ s R_Z11 = m Ⓠ[136 + a] /\
  s R_Z12 = m Ⓠ[144 + a] /\ s R_Z13 = m Ⓠ[152 + a] /\ s R_Z14 = m Ⓠ[160 + a] /\ s R_Z15 = m Ⓠ[168 + a].

Section Invariants.
  Variable s0 : store.
  Definition invs T (Inv Post: inv_type T) (NoInv:T) (s:store) (x:addr) : T :=
    match x with
    | 0x151bd0 => Inv 0 (s = s0)
    | 0x151c08 => Post 0 (s R_X0 = lj_val s0 /\ lj_regs s0 s /\ s V_MEM64 = s0 V_MEM64)
    | _ => NoInv
    end.
  Definition longjmp_exits := make_exits 0 longjmp_armv8 invs.
  Definition longjmp_invs := make_invs 0 longjmp_armv8 invs.
End Invariants.

Theorem longjmp_partial_correctness:
  ∀ prog s t xs'
    (PROG: prog_subset longjmp_armv8 prog)
    (ENTRY: startof t xs' = (Addr 0x151bd0, s))
    (MDL: models arm8typctx s),
  satisfies_all prog (longjmp_invs s) (longjmp_exits s) (xs'::t).
Proof.
  intros.
  eapply satisfies_all_pmono with (p1:=longjmp_armv8). exact PROG.
    intros x s1 t1 EXIT NOCODE. unfold longjmp_invs, make_invs. rewrite NOCODE. reflexivity.
    intros xs1 t1 START. rewrite ENTRY in START.
    clear - MDL START. rename t1 into t. rename xs1 into xs'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. arm8_step. reflexivity.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply longjmp_welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  subst s1.
  repeat arm8_step.
  all: unfold lj_val, lj_regs; repeat split; try reflexivity.
  all: rewrite BC; reflexivity.
Qed.

