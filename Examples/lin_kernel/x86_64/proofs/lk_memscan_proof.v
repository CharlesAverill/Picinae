(* memscan -- Find a byte in a memory area, or its end
   (Linux 6.18.67, lib/string.c, x86_64)

   SEMANTICS
   ---------
   Find a byte in a memory area, or its end. memscan(addr, c, size) returns a pointer to the
   first of the size bytes equal to (unsigned char)c, or addr + size if there is none.

   SPECIFICATION (see ../POSTCONDITIONS.md, "memscan")
   ---------------------------------------------
   memscan_post at the RET: RAX = s ⊕ k with k <= size, no byte of s[0, k) equal to c mod
   2^8, and k = size or s[k] = c mod 2^8. Byte addresses are taken mod 2^64 (s + i is the
   address s ⊕ i).

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol memscan at 0xffffffff81ec5790 (28 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_memscan_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: RDI = s, RSI = c, RDX = size, RSP = rsp, memory m. No preconditions. Output:
   memscan_post m s c size RAX and RSP = rsp at the RET 0xffffffff81ec57ab. Memory and the
   callee-saved registers are unchanged.
   Proof:
     invariant at the compare 0xffffffff81ec57a6 (RDX = s ⊕ size, RAX = s ⊕ k, k < size);
     the compiled exit test RAX + 1 = RDX is decided with size < 2^64.
   memscan_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_memscan_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_scan.
Open Scope N.

Theorem memscan_nwc: forall s2 s1, lk_memscan_amd64 s1 = lk_memscan_amd64 s2.
Proof. reflexivity. Qed.

Theorem memscan_welltyped: welltyped_prog x64typctx lk_memscan_amd64.
Proof. exact welltyped. Qed.

Theorem memscan_preserves_memory:
  forall_endstates lk_memscan_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem memscan_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_memscan_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition memscan_post (m:memory) s c n (rax:N) :=
  exists k, k <= n /\ rax = s ⊕ k /\ all_before m s k (fun b => b <> c mod 2^8) /\
            (k = n \/ m Ⓑ[s + k] = c mod 2^8).

Definition memscan_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81ec57ab => true
  | _ => false
  end | _ => false end.

Definition memscan_invs (m s c n rsp:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0xffffffff81ec5790 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSI = c /\ st R_RDX = n /\ st R_RSP = rsp)
  | 0xffffffff81ec57a6 => Some (st V_MEM64 = m /\ st R_RSI = c /\ st R_RSP = rsp /\ st R_RDX = s ⊕ n /\ n < 2^64 /\
       exists k, k < n /\ st R_RAX = s ⊕ k /\ all_before m s k (fun b => b <> c mod 2^8))
  | 0xffffffff81ec57ab => Some (memscan_post m s c n (st R_RAX) /\ st R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem memscan_correct_lift:
  forall st t st' x' m s c n rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81ec5790,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (C: st R_RSI = c) (Hn: st R_RDX = n) (RSP: st R_RSP = rsp),
  satisfies_all lk_memscan_amd64 (memscan_invs m s c n rsp) memscan_exit ((x',st')::t).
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
      split; [|reflexivity]. exists 0. split. lia. split. rewrite N.add_0_r, N.mod_small; trivial.
        split. apply all_before_0. left. symmetry. assumption.
      scan_refl. split. f_equal. apply N.add_comm. split. assumption.
        exists 0. split. lia. split. rewrite N.add_0_r, N.mod_small; trivial. apply all_before_0. }
  { destruct PRE as [MEM [C [RSP [DX [NL [k [KN [AX AB]]]]]]]].
    repeat x64_step; scan_subst; scan_bc.
      split; [|reflexivity]. exists k. split. lia. split. reflexivity. split. assumption. right. assumption.
      split; [|reflexivity]. exists (k+1).
        assert (K1: k + 1 = n). rewrite N.mod_small, scan_msub1 in BC0 by lia. lia.
        split. lia. split. scan_next. split. apply all_before_S. assumption. assumption. left. assumption.
      scan_refl. exists (k+1).
        assert (K1: k + 1 <> n). intro E. apply BC0. rewrite N.mod_small, scan_msub1 by lia. lia.
        split. lia. split. scan_next. apply all_before_S. assumption. assumption. }
Qed.

Theorem memscan_correct:
  forall prog (SUB: lk_memscan_amd64 ⊆2 prog)
         st t st' x' m s c n rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81ec5790,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (C: st R_RSI = c) (Hn: st R_RDX = n) (RSP: st R_RSP = rsp),
  satisfies_all prog (memscan_invs m s c n rsp) memscan_exit ((x',st')::t).
Proof. intros. lift_to_prog lk_memscan_amd64 memscan_invs memscan_correct_lift. Qed.
