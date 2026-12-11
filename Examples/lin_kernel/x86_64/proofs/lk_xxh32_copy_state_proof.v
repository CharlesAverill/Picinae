(* xxh32_copy_state -- Copy an xxh32 hash state
   (Linux 6.18.67, lib/xxhash.c, x86_64)

   SEMANTICS
   ---------
   Copy an xxh32 hash state. xxh32_copy_state(dst, src) is memcpy(dst, src, sizeof *dst)
   with sizeof(struct xxh32_state) = 44 (eleven u32 fields). The compiler emits five 8-byte
   load/store pairs and one 4-byte pair. Source lib/xxhash.c:79, kdoc
   include/linux/xxhash.h:218.

   SPECIFICATION (see ../POSTCONDITIONS.md, "xxh32_copy_state")
   ------------------------------------------------------
   Memory at the RET = xxh32_copy_state_mem m dst src: the 8-byte stores dst+8i := (current
   memory)[src+8i], i = 0..4, then the 4-byte store dst+40 := (current memory)[src+40],
   applied in program order. So when [src, src+44) and [dst, dst+44) do not overlap
   (memcpy's contract), dst receives exactly the 44 bytes of src.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol xxh32_copy_state at 0xffffffff81645cf0 (45 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_xxh32_copy_state_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: RDI = dst, RSI = src, RSP = rsp, memory m. No preconditions. Output: memory as
   above and RSP = rsp at the RET 0xffffffff81645d1c. Callee-saved registers are unchanged.
   Proof:
     Straight-line code: no invariants beyond entry and exit.
   xxh32_copy_state_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_xxh32_copy_state_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_scan.
Open Scope N.

Theorem xxh32_copy_state_nwc: forall s2 s1, lk_xxh32_copy_state_amd64 s1 = lk_xxh32_copy_state_amd64 s2.
Proof. reflexivity. Qed.

Theorem xxh32_copy_state_welltyped: welltyped_prog x64typctx lk_xxh32_copy_state_amd64.
Proof. exact welltyped. Qed.

Theorem xxh32_copy_state_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_xxh32_copy_state_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* sequential copy, in program order: each 8-byte (and final 4-byte) load reads the memory
   as updated by the earlier stores *)
Definition xxh32_copy_state_mem (m:memory) d s :=
  let m0 := m in
  let m1 := m0 [Ⓠ d := m0 Ⓠ[s]] in
  let m2 := m1 [Ⓠ 8 + d := m1 Ⓠ[8 + s]] in
  let m3 := m2 [Ⓠ 16 + d := m2 Ⓠ[16 + s]] in
  let m4 := m3 [Ⓠ 24 + d := m3 Ⓠ[24 + s]] in
  let m5 := m4 [Ⓠ 32 + d := m4 Ⓠ[32 + s]] in
  let m6 := m5 [Ⓓ 40 + d := m5 Ⓓ[40 + s]] in
  m6.

Definition xxh32_copy_state_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81645d1c => true
  | _ => false
  end | _ => false end.

Definition xxh32_copy_state_invs (m dst src rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81645cf0 => Some (s V_MEM64 = m /\ s R_RDI = dst /\ s R_RSI = src /\ s R_RSP = rsp)
  | 0xffffffff81645d1c => Some (s V_MEM64 = xxh32_copy_state_mem m dst src /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.


Theorem xxh32_copy_state_correct_lift:
  forall s t s' x' m dst src rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81645cf0,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (D: s R_RDI = dst) (S: s R_RSI = src) (RSP: s R_RSP = rsp),
  satisfies_all lk_xxh32_copy_state_amd64 (xxh32_copy_state_invs m dst src rsp) xxh32_copy_state_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  destruct PRE as [MEM [D [S RSP]]].
  repeat x64_step; scan_subst.
  split; [|reflexivity]. unfold xxh32_copy_state_mem. reflexivity.
Qed.

Theorem xxh32_copy_state_correct:
  forall prog (SUB: lk_xxh32_copy_state_amd64 ⊆2 prog)
         s t s' x' m dst src rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81645cf0,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (D: s R_RDI = dst) (S: s R_RSI = src) (RSP: s R_RSP = rsp),
  satisfies_all prog (xxh32_copy_state_invs m dst src rsp) xxh32_copy_state_exit ((x',s')::t).
Proof. intros. lift_to_prog lk_xxh32_copy_state_amd64 xxh32_copy_state_invs xxh32_copy_state_correct_lift. Qed.
