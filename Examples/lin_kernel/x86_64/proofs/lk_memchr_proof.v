(* memchr -- Find a byte in a memory area
   (Linux 6.18.67, lib/string.c, x86_64)

   SEMANTICS
   ---------
   Find a byte in a memory area. memchr(s, c, n) returns a pointer to the first of the n
   bytes at s equal to (unsigned char)c, or NULL.

   SPECIFICATION (see ../POSTCONDITIONS.md, "memchr")
   --------------------------------------------
   memchr_post at each RET: either RAX = s ⊕ k with k < n, no byte of s[0, k) equal to c mod
   2^8 and s[k] = c mod 2^8, or RAX = 0 and no byte of s[0, n) equals c mod 2^8. Byte
   addresses are taken mod 2^64 (s + i is the address s ⊕ i).

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol memchr at 0xffffffff81ec58a0 (29 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_memchr_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: RDI = s, RSI = c, RDX = n, RSP = rsp, memory m. No preconditions. Output:
   memchr_post m s c n RAX and RSP = rsp at the RETs 0xffffffff81ec58b8 and ...58bc. Memory
   and the callee-saved registers are unchanged.
   Proof:
     invariant at the end-pointer test 0xffffffff81ec58b1 (RDX = s ⊕ n, RDI = s ⊕ k, k <= n,
     n < 2^64).
   memchr_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_memchr_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_scan.
Open Scope N.

Theorem memchr_nwc: forall s2 s1, lk_memchr_amd64 s1 = lk_memchr_amd64 s2.
Proof. reflexivity. Qed.

Theorem memchr_welltyped: welltyped_prog x64typctx lk_memchr_amd64.
Proof. exact welltyped. Qed.

Theorem memchr_preserves_memory:
  forall_endstates lk_memchr_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem memchr_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_memchr_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition memchr_post (m:memory) s c n (rax:N) :=
  (exists k, k < n /\ rax = s ⊕ k /\ all_before m s k (fun b => b <> c mod 2^8) /\ m Ⓑ[s + k] = c mod 2^8) \/
  (rax = 0 /\ all_before m s n (fun b => b <> c mod 2^8)).

Definition memchr_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81ec58b8 | 0xffffffff81ec58bc => true
  | _ => false
  end | _ => false end.

Definition memchr_invs (m s c n rsp:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0xffffffff81ec58a0 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSI = c /\ st R_RDX = n /\ st R_RSP = rsp)
  | 0xffffffff81ec58b1 => Some (st V_MEM64 = m /\ st R_RSI = c /\ st R_RSP = rsp /\ st R_RDX = s ⊕ n /\ n < 2^64 /\
       exists k, k <= n /\ st R_RDI = s ⊕ k /\ all_before m s k (fun b => b <> c mod 2^8))
  | 0xffffffff81ec58b8 | 0xffffffff81ec58bc => Some (memchr_post m s c n (st R_RAX) /\ st R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem memchr_correct_lift:
  forall st t st' x' m s c n rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81ec58a0,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (C: st R_RSI = c) (Hn: st R_RDX = n) (RSP: st R_RSP = rsp),
  satisfies_all lk_memchr_amd64 (memchr_invs m s c n rsp) memchr_exit ((x',st')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.

  { destruct PRE as [MEM [S [C [Hn RSP]]]].
    assert (SL: s < 2^64) by (rewrite <- S; apply (MDL1 R_RDI 64), eq_refl).
    assert (NL: n < 2^64) by (rewrite <- Hn; apply (MDL1 R_RDX 64), eq_refl).
    repeat x64_step; scan_subst; scan_bc.
    scan_refl. split. f_equal. apply N.add_comm. split. assumption.
    exists 0. split. lia. split. rewrite N.add_0_r, N.mod_small; trivial. apply all_before_0. }
  { destruct PRE as [MEM [C [RSP [DX [NL [k [KN [DI AB]]]]]]]].
    repeat x64_step; scan_subst; scan_bc.
      split; [|reflexivity]. right. split. reflexivity.
        replace n with k. assumption. rewrite <- BC. symmetry. apply N.mod_small. lia.
      split; [|reflexivity]. left. exists k. split. apply scan_lt_ne. assumption. intro E. apply BC. rewrite N.mod_small; lia.
        split. reflexivity. split. assumption. assumption.
      scan_refl. exists (k+1). split. assert (k <> n) by (intro E; apply BC; rewrite N.mod_small; lia). lia.
        split. scan_next. apply all_before_S. assumption. assumption. }
Qed.

Theorem memchr_correct:
  forall prog (SUB: lk_memchr_amd64 ⊆2 prog)
         st t st' x' m s c n rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81ec58a0,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (C: st R_RSI = c) (Hn: st R_RDX = n) (RSP: st R_RSP = rsp),
  satisfies_all prog (memchr_invs m s c n rsp) memchr_exit ((x',st')::t).
Proof. intros. lift_to_prog lk_memchr_amd64 memchr_invs memchr_correct_lift. Qed.
