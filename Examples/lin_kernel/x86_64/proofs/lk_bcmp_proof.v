(* bcmp -- Compare memory for equality
   (Linux 6.18.67, lib/string.c, x86_64)

   SEMANTICS
   ---------
   Compare memory for equality. bcmp(a, b, len) is memcmp(a, b, len) in this build
   (lib/string.c defines it as return memcmp(a, b, len)); the compiler emitted a tail jump.

   SPECIFICATION (see ../POSTCONDITIONS.md, "bcmp")
   ------------------------------------------
   bcmp reaches memcmp's entry 0xffffffff81ec5740 with memory, RDI, RSI, RDX and RSP
   unchanged, so memcmp_correct (lk_memcmp_proof.v) gives its result.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol bcmp at 0xffffffff81ec5780 (2 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_bcmp_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: RDI = a, RSI = b, RDX = len, RSP = rsp, memory m. Output: at 0xffffffff81ec5740
   the same memory, RDI, RSI, RDX and RSP.
   Proof:
     no loop; the single JMP is stepped.
   bcmp_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_bcmp_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset lk_scan lk_bitmap.
Open Scope N.

Theorem bcmp_nwc: forall s2 s1, lk_bcmp_amd64 s1 = lk_bcmp_amd64 s2.
Proof. reflexivity. Qed.

Theorem bcmp_welltyped: welltyped_prog x64typctx lk_bcmp_amd64.
Proof. exact welltyped. Qed.

Theorem bcmp_preserves_memory:
  forall_endstates lk_bcmp_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem bcmp_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_bcmp_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition bcmp_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81ec5740 => true
  | _ => false
  end | _ => false end.

(* bcmp tail-calls memcmp with its arguments and stack unchanged *)
Definition bcmp_invs (m p q n rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81ec5780 | 0xffffffff81ec5740 => Some (s V_MEM64 = m /\ s R_RDI = p /\ s R_RSI = q /\ s R_RDX = n /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem bcmp_correct_lift:
  forall s t s' x' m p q n rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81ec5780,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (P: s R_RDI = p) (Q: s R_RSI = q) (Hn: s R_RDX = n) (RSP: s R_RSP = rsp),
  satisfies_all lk_bcmp_amd64 (bcmp_invs m p q n rsp) bcmp_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  destruct PRE as [MEM [P [Q [Hn RSP]]]].
  repeat x64_step; repeat split; assumption.
Qed.

Theorem bcmp_correct:
  forall prog (SUB: lk_bcmp_amd64 ⊆2 prog)
         s t s' x' m p q n rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81ec5780,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (P: s R_RDI = p) (Q: s R_RSI = q) (Hn: s R_RDX = n) (RSP: s R_RSP = rsp),
  satisfies_all prog (bcmp_invs m p q n rsp) bcmp_exit ((x',s')::t).
Proof. intros. lift_to_prog lk_bcmp_amd64 bcmp_invs bcmp_correct_lift. Qed.
