(* creal, crealf, __signbitl -- complex real part and long double sign bit
   (musl x86_64, C)

   SEMANTICS
   ---------
   musl src/complex/creal.c, crealf.c and src/math/__signbitl.c:

       double creal(double complex z)  { return z; }      (implicit conversion)
       float crealf(float complex z)   { return z; }
       int __signbitl(long double x)   { union ldshape u = {x}; return u.i.se >> 15; }

   In the System V ABI a double complex is passed in XMM0 (real part, low 64
   bits) and XMM1 (imaginary part), a float complex packed in the low 64
   bits of XMM0 (real part in bits 0..31); the double/float result is
   returned in the low bits of XMM0.  So creal and crealf compile to a bare
   RET: the real part is already in place.  Their contract is therefore
   stated at the RET (the first instruction): XMM0 (Picinae's R_YMM0) holds
   the argument's real part, and nothing else changes.  A long double
   argument is passed in memory on the stack (16 bytes at rsp+8, the sign
   and exponent in the 16-bit word at rsp+16); __signbitl loads that word
   and shifts.  (The lifter does not model x87 or SSE arithmetic, but none
   is used here.)

   SPECIFICATION (C11 7.3.9.6, 7.12.3.6 / musl documentation, paraphrased)
   -----------------------------------------------------------------------
     The creal functions compute the real part of z.
     __signbitl is musl's implementation of signbit for long double: it
     returns the sign bit of x (nonzero iff x is negative).

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            creal at 0x3f55a, crealf at 0x3f55b, __signbitl at 0x48029
            (Ghidra image base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq (tools/ghidra-lifter) with
            --globalAddressing; see programs/<f>_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   creal/crealf: XMM0 = z's real part (and, for crealf, its
            imaginary part in bits 32..63).  __signbitl: the long double at
            rsp+8.  RSP = rsp; m = memory.
   Output:  creal/crealf: at the RET, R_YMM0, memory, RSP and RBX, RBP,
            R12-R15 are as on entry.  __signbitl: at the RET (0x148035), RAX =
            m[rsp+16 .. rsp+17] >> 15 (the sign bit), memory, RSP and the
            callee-saved registers unchanged.
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.creal_amd64 CoqEtTu.programs.crealf_amd64 CoqEtTu.programs.__signbitl_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi.
Open Scope N.

Definition ret_exit (r:N) (t:trace) :=
  match t with (Addr a,_)::_ => a =? r | _ => false end.

(* the state at a RET that is also the entry *)
Definition ret_invs (r:N) (s0:store) (m:N) (t:trace) :=
  match t with (Addr a,s)::_ =>
    if a =? r then Some (s R_YMM0 = s0 R_YMM0 /\ s V_MEM64 = m /\ s R_RSP = s0 R_RSP /\ callee_saved_eq s0 s)
    else None
  | _ => None end.

Ltac ret_tac :=
  intros prog s0 t s' x' m P ENTRY MDL MEM;
  eapply satisfies_all_pmono; [exact P| |];
  [ intros a s1 t1 EXIT NOCODE; unfold ret_invs, ret_exit in *;
    destruct (a =? _); [discriminate EXIT | reflexivity]
  | ];
  intros [x1 s1] t1 START; rewrite ENTRY in START;
  apply prove_invs;
  [ simpl; rewrite START; x64_step; repeat split; exact MEM
  | intros tt1 aa1 ss1 tt2 UT SPL PRE; destruct_inv 64 PRE ].

Theorem creal_correct:
  forall prog s t s' x' m (P: prog_subset creal_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x13f55a, s)) (MDL: models x64typctx s) (MEM: s V_MEM64 = m),
  satisfies_all prog (ret_invs 0x13f55a s m) (ret_exit 0x13f55a) ((x',s')::t).
Proof. ret_tac. Qed.

Theorem crealf_correct:
  forall prog s t s' x' m (P: prog_subset crealf_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x13f55b, s)) (MDL: models x64typctx s) (MEM: s V_MEM64 = m),
  satisfies_all prog (ret_invs 0x13f55b s m) (ret_exit 0x13f55b) ((x',s')::t).
Proof. ret_tac. Qed.

Definition signbitl_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x148035 => true
  | _ => false end | _ => false end.

Definition signbitl_invs (s0:store) (m:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0x148029 => Some (s V_MEM64 = m /\ s R_RSP = s0 R_RSP /\ callee_saved_eq s0 s)
  | 0x148035 => Some (s R_RAX = m Ⓦ[16 + s0 R_RSP] >> 15 /\ s V_MEM64 = m /\ s R_RSP = s0 R_RSP /\
                      callee_saved_eq s0 s)
  | _ => None
  end | _ => None end.

Theorem __signbitl_correct:
  forall prog s t s' x' m (P: prog_subset __signbitl_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x148029, s)) (MDL: models x64typctx s) (MEM: s V_MEM64 = m),
  satisfies_all prog (signbitl_invs s m) signbitl_exit ((x',s')::t).
Proof.
  intros prog s0 t s' x' m P ENTRY MDL MEM.
  eapply satisfies_all_pmono with (p1:=__signbitl_amd64); [exact P| |].
    intros a s1 t1 EXIT NOCODE. unfold signbitl_invs.
    repeat first
    [ reflexivity | discriminate EXIT | discriminate NOCODE
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  intros [x1 s1] t1 START. rewrite ENTRY in START.
  apply prove_invs.
  simpl. rewrite START. x64_step. conj_tac. apply callee_saved_eq_refl.
  intros.
  erewrite startof_prefix in START; try eassumption.
  eapply models_at_invariant; try eassumption. apply __signbitl_amd64.welltyped. intro MDL1.
  destruct_inv 64 PRE.
  destruct PRE as [MEM' [RSP CS]].
  repeat x64_step.
  conj_tac.
Qed.
