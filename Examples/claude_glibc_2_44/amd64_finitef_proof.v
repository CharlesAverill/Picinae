(* finitef -- IEEE-754 classification

   SEMANTICS
   ---------
   finitef(x) returns nonzero iff the float x is neither infinite nor a
   NaN.  glibc 2.44 moves XMM0 to EAX (MOVD; 2.35 spilled it to [rsp-4])
   and computes
   ((bits & 0x7f800000) - 0x7f800000) >> 31 in 32-bit arithmetic.

   SPECIFICATION (Linux man-pages 5.10, Ubuntu 22.04)
   --------------------------------------------------

     int finitef(float x);

     The finite() functions return a nonzero value if x is neither infinite
     nor a "not-a-number" (NaN) value, and 0 otherwise.

   REPAIR NOTES (glibc 2.35 -> 2.44)
   ---------------------------------
   Ported from ../claude/amd64_finitef_proof.v (the glibc 2.35 proof of finitef_amd64)
   by repair/port_proof.py.  Unchanged instructions: 4 of 7.
   Mechanical change (addresses only): the code addresses in the invariant,
   exit and table matches and the entry point were moved to the 2.44 lift:
     0x1417f0 -> 0x145330, 0x14180b -> 0x145345
   Hand changes: 2.44 reads XMM0 with MOVD EAX,XMM0; AND EAX,0x7f800000
   (2.35: MOVD [RSP-4],XMM0; MOV EAX,0x7f800000; AND EAX,[RSP-4]), so the
   function no longer writes below RSP.  The memory conjunct of the exit
   invariant (and the Output/SEMANTICS text) changed from m [Ⓓ rsp ⊖ 4 := x]
   to m.  Proof script unchanged.

   PROVENANCE
   ----------
   Binary:  /usr/lib/x86_64-linux-gnu/libc.so.6, glibc 2.44-1ubuntu2 (Ubuntu 26.10)
            sha256 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
            symbol finitef at Ghidra address 0x145330 (image base 0x100000)
   Lifter:  Ghidra 12.1 (headless, PyGhidra) with the x86 SLEIGH patch in
            lifter/sleigh, + the pcode2coq copy in lifter/pcode2coq (l35 IL style,
            which reproduces the IL of the 2.35 lifts), driven by lifter/lift.ps1;
            see finitef_amd64.v (global addresses).
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   XMM0 holds x; its low 32 bits are the binary32 pattern.
   Output:  RAX = 1 if exp32 x <> 255, else 0.  RSP is unchanged; memory
            is unchanged (2.35: the 4 bytes below RSP held the bits of x).
 *)

Require Import Picinae_amd64.
Require Import finitef_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Require Import amd64_common amd64_ieee.
Import ListNotations.
Open Scope N.

Theorem finitef_nwc: forall s2 s1, finitef_amd64 s1 = finitef_amd64 s2.
Proof. reflexivity. Qed.

Theorem finitef_welltyped: welltyped_prog x64typctx finitef_amd64.
Proof. Picinae_typecheck. Qed.

Theorem finitef_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates finitef_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition finitef_exit (t:trace) :=
  match t with (Addr 0x145345,_)::_ => true | _ => false end.

Definition finitef_invs (m:memory) (x rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0x145330 => Some (s R_YMM0 = x /\ s V_MEM64 = m /\ s R_RSP = rsp)
  | 0x145345 => Some (s R_RAX = (if is_finite32 x then 1 else 0) /\ s R_RSP = rsp /\ s V_MEM64 = m)
  | _ => None
  end | _ => None end.

Theorem finitef_correct:
  forall s t s' x' m x rsp
         (ENTRY: startof t (x',s') = (Addr 0x145330, s))
         (MDL: models x64typctx s)
         (X: s R_YMM0 = x)  (MEM: s V_MEM64 = m) (RSP: s R_RSP = rsp) ,
  satisfies_all finitef_amd64 (finitef_invs m x rsp) finitef_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply finitef_welltyped. intro MDL1.
  clear - PRE MDL1 . rename t1 into t.
  destruct_inv 64 PRE.
  destruct PRE as [X [MEM RSP]].
  repeat x64_step.
  split; [|split; [first [reflexivity | assumption] | first [reflexivity | assumption]]].
  rewrite shr_msub32, finite32_iff. reflexivity.
  eapply N.le_lt_trans. apply N.land_le_r. reflexivity. reflexivity.
Qed.
