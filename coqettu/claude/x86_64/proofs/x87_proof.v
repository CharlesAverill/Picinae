(* conjl, creall, nanl -- long double conjugate, real part, NaN (musl x86_64, C)

   SEMANTICS
   ---------
   musl src/complex/conjl.c, creall.c and src/math/nanl.c:

       long double complex conjl(long double complex z) { return CMPLXL(creall(z), -cimagl(z)); }
       long double creall(long double complex z)        { return z; }
       long double nanl(const char *s)                  { return NAN; }

   A long double complex argument is passed on the stack (real part at
   rsp+8, imaginary part at rsp+24, 10 significant bytes each); a long
   double result is returned in ST0, a long double complex in ST0 (real) and
   ST1 (imaginary).  conjl is FLD imag; FCHS; FLD real.  nanl loads the
   32-bit constant at 0x1a0c5c (0x7fc00000, a quiet NaN), which FLD converts
   exactly to 80 bits.  Picinae's R_STi is the 80-bit register ST(i).

   SPECIFICATION (C11 7.3.9.4, 7.3.9.6, 7.12.11.2, paraphrased)
   ------------------------------------------------------------
     The conj functions compute the complex conjugate of z, by reversing the
     sign of its imaginary part.  The creal functions compute the real part
     of z.  The nan functions return a quiet NaN.

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            conjl at 0x3f299, creall at 0x3f55c, nanl at 0x51fdd (Ghidra image
            base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq with Claude's private overlay
            tools/lifter/pcode2coq_private.py (FCHS as complementing bit 79;
            FLD m32 as the exact single-to-extended conversion; x87
            instruction-pointer bookkeeping dropped; see its header).
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   conjl, creall: the argument on the stack as above; nanl: the 4
            bytes at 0x1a0c5c are 0x7fc00000.  RSP = rsp; m = memory.  (The
            x87 stack is assumed to have room; overflow is not modeled.)
   Output:  At the RET: creall: ST0 = the 10 bytes at rsp+8.  conjl: ST0 = the
            10 bytes at rsp+8, ST1 = the 10 bytes at rsp+24 with bit 79 (the
            sign) complemented.  nanl: ST0 = 0x7fffc000000000000000, the
            default quiet NaN.  Memory, RSP and RBX, RBP, R12-R15 unchanged.
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.conjl_amd64 CoqEtTu.programs.creall_amd64 CoqEtTu.programs.nanl_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi.
Open Scope N.

Definition x87_exit (r:N) (t:trace) := match t with (Addr a,_)::_ => a =? r | _ => false end.

Definition x87_invs (e r:N) (post:store -> Prop) (s0:store) (m:N) (t:trace) :=
  match t with (Addr a,s)::_ =>
    if a =? e then Some (s V_MEM64 = m /\ s R_RSP = s0 R_RSP /\ callee_saved_eq s0 s)
    else if a =? r then Some (post s /\ s V_MEM64 = m /\ s R_RSP = s0 R_RSP /\ callee_saved_eq s0 s)
    else None
  | _ => None end.

Ltac x87_tac wt P ENTRY :=
  eapply satisfies_all_pmono; [exact P| |];
  [ intros a s1 t1 EXIT NOCODE; unfold x87_invs, x87_exit in *;
    repeat match goal with |- context [a =? ?e] => destruct (N.eqb_spec a e) as [->|_] end;
    first [discriminate NOCODE | discriminate EXIT | reflexivity] | ];
  intros [x1 s1] t1 START; rewrite ENTRY in START;
  apply prove_invs;
  [ cbn [ostartof]; rewrite START; x64_step; conj_tac; apply callee_saved_eq_refl
  | intros tt1 aa1 ss1 tt2 UT SPL PRE;
    erewrite startof_prefix in START; try eassumption;
    eapply models_at_invariant; try eassumption; [exact wt|]; intro MDL1;
    destruct_inv 64 PRE; destruct PRE as (MEM' & RSP & CS); repeat x64_step ].

Theorem creall_correct:
  forall prog s0 t s' x' m (P: prog_subset creall_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x13f55c, s0)) (MDL: models x64typctx s0) (MEM: s0 V_MEM64 = m),
  satisfies_all prog (x87_invs 0x13f55c 0x13f560 (fun s => s R_ST0 = getmem 64 LittleE 10 m (8 + s0 R_RSP)) s0 m)
                (x87_exit 0x13f560) ((x',s')::t).
Proof. intros prog s0 t s' x' m P ENTRY MDL MEM. x87_tac creall_amd64.welltyped P ENTRY. conj_tac. Qed.

Theorem conjl_correct:
  forall prog s0 t s' x' m (P: prog_subset conjl_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x13f299, s0)) (MDL: models x64typctx s0) (MEM: s0 V_MEM64 = m),
  satisfies_all prog (x87_invs 0x13f299 0x13f2a3 (fun s => s R_ST0 = getmem 64 LittleE 10 m (8 + s0 R_RSP) /\
                                                       s R_ST1 = getmem 64 LittleE 10 m (24 + s0 R_RSP) .^ 2^79) s0 m)
                (x87_exit 0x13f2a3) ((x',s')::t).
Proof. intros prog s0 t s' x' m P ENTRY MDL MEM. x87_tac conjl_amd64.welltyped P ENTRY. conj_tac. Qed.

Lemma low3: forall (m:memory) a, getmem 64 LittleE 3 m a = m Ⓓ[a] mod 2^24.
Proof.
  intros m a. apply N.bits_inj. intro b. rewrite getmem_spec.
  destruct (N.lt_ge_cases b 24) as [B|B].
  - rewrite N.mod_pow2_bits_low, getmem_spec by exact B.
    rewrite !(proj2 (N.ltb_lt b _)) by lia. reflexivity.
  - rewrite N.mod_pow2_bits_high by exact B. rewrite (proj2 (N.ltb_ge b (3 * 8))) by lia. reflexivity.
Qed.

Theorem nanl_correct:
  forall prog s0 t s' x' m (P: prog_subset nanl_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x151fdd, s0)) (MDL: models x64typctx s0) (MEM: s0 V_MEM64 = m)
         (NANF: m Ⓓ[0x1a0c5c] = 0x7fc00000),
  satisfies_all prog (x87_invs 0x151fdd 0x151fe3 (fun s => s R_ST0 = 0x7fffc000000000000000) s0 m)
                (x87_exit 0x151fe3) ((x',s')::t).
Proof.
  intros prog s0 t s' x' m P ENTRY MDL MEM NANF. x87_tac nanl_amd64.welltyped P ENTRY.
  rewrite NANF, (low3 m 0x1a0c5c), NANF.
  split; [vm_compute; reflexivity | conj_tac].
Qed.
