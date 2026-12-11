(* xxh64_reset -- Initialize an xxHash64 state
   (Linux 6.18.67, lib/xxhash.c, x86_64)

   SEMANTICS
   ---------
   Initialize an xxHash64 state. xxh64_reset(statePtr, seed) builds a zeroed state with v1 =
   seed + PRIME64_1 + PRIME64_2, v2 = seed + PRIME64_2, v3 = seed, v4 = seed - PRIME64_1 on
   the stack and copies all 80 bytes to statePtr.

   SPECIFICATION (see ../POSTCONDITIONS.md, "xxh64_reset")
   -------------------------------------------------
   Memory at the RET is xxh64_reset_mem m st seed: the ten 8-byte words of the state written
   in program order (total_len 0, v1..v4 as above mod 2^64, mem64[0..3] 0, memsize word 0).
   RSP = rsp (the 80-byte stack frame is released; the compiler never touches it).

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol xxh64_reset at 0xffffffff81645ff0 (111 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_xxh64_reset_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: RDI = st, RSI = seed, RSP = rsp, memory m. No preconditions. Output: memory and
   RSP as above at the RET 0xffffffff8164605e. Callee-saved registers are unchanged.
   Proof:
     straight-line code; the compiled constants are shown equal to the PRIME64 forms mod
     2^64 (qmod).
   xxh64_reset_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_xxh64_reset_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset lk_scan lk_bitmap.
Open Scope N.

Theorem xxh64_reset_nwc: forall s2 s1, lk_xxh64_reset_amd64 s1 = lk_xxh64_reset_amd64 s2.
Proof. reflexivity. Qed.

Theorem xxh64_reset_welltyped: welltyped_prog x64typctx lk_xxh64_reset_amd64.
Proof. exact welltyped. Qed.

Theorem xxh64_reset_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_xxh64_reset_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition PRIME64_1 := 0x9E3779B185EBCA87.
Definition PRIME64_2 := 0xC2B2AE3D27D4EB4F.

(* struct xxh64_state { u64 total_len, v1, v2, v3, v4, mem64[4]; u32 memsize; } (80 bytes with padding):
   all zero except v1 = seed + P1 + P2, v2 = seed + P2, v3 = seed, v4 = seed - P1 (mod 2^64), stored in program order *)
Definition xxh64_reset_mem (m:memory) st seed :=
  m [Ⓠ st := 0] [Ⓠ 24 + st := seed] [Ⓠ 8 + st := (seed + PRIME64_1 + PRIME64_2) mod 2^64]
    [Ⓠ 16 + st := (seed + PRIME64_2) mod 2^64] [Ⓠ 32 + st := msub 64 seed PRIME64_1]
    [Ⓠ 40 + st := 0] [Ⓠ 48 + st := 0] [Ⓠ 56 + st := 0] [Ⓠ 64 + st := 0] [Ⓠ 72 + st := 0].

Definition xxh64_reset_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff8164605e => true
  | _ => false
  end | _ => false end.

Definition xxh64_reset_invs (m st seed rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81645ff0 => Some (s V_MEM64 = m /\ s R_RDI = st /\ s R_RSI = seed /\ s R_RSP = rsp)
  | 0xffffffff8164605e => Some (s V_MEM64 = xxh64_reset_mem m st seed /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Lemma qmod: forall (mem:memory) a v w, v mod 2^64 = w mod 2^64 -> mem [Ⓠ a := v] = mem [Ⓠ a := w].
Proof. intros. rewrite <- (setmem_mod_r _ _ 8 _ _ v), <- (setmem_mod_r _ _ 8 _ _ w). change (2^(8*8)) with (2^64). rewrite H. reflexivity. Qed.

Ltac m64 := unfold msub, PRIME64_1, PRIME64_2; change (2^64) with 18446744073709551616; lia.

Theorem xxh64_reset_correct_lift:
  forall s t s' x' m st seed rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81645ff0,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (ST: s R_RDI = st) (SD: s R_RSI = seed) (RSP: s R_RSP = rsp),
  satisfies_all lk_xxh64_reset_amd64 (xxh64_reset_invs m st seed rsp) xxh64_reset_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  destruct PRE as [MEM [ST [SD RSP]]].
  assert (RB: rsp < 2^64) by (rewrite <- RSP; apply MDL1 with (v:=R_RSP); reflexivity).
  repeat x64_step; scan_subst.
  split; [|reflexivity]. unfold xxh64_reset_mem.
  rewrite (qmod _ _ (6983438078262162902 + seed) ((seed + PRIME64_1 + PRIME64_2) mod 2^64)) by m64.
  rewrite (qmod _ _ (msub 64 seed 4417276706812531889) ((seed + PRIME64_2) mod 2^64)) by m64.
  rewrite (qmod _ _ (7046029288634856825 + seed) (msub 64 seed PRIME64_1)) by m64.
  reflexivity.
Qed.

Theorem xxh64_reset_correct:
  forall prog (SUB: lk_xxh64_reset_amd64 ⊆2 prog)
         s t s' x' m st seed rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81645ff0,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (ST: s R_RDI = st) (SD: s R_RSI = seed) (RSP: s R_RSP = rsp),
  satisfies_all prog (xxh64_reset_invs m st seed rsp) xxh64_reset_exit ((x',s')::t).
Proof. intros. lift_to_prog lk_xxh64_reset_amd64 xxh64_reset_invs xxh64_reset_correct_lift. Qed.
