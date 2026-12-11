(* ucs2_strnlen -- Length of a length-limited UCS-2 string
   (Linux 6.18.67, lib/ucs2_string.c, x86_64)

   SEMANTICS
   ---------
   Length of a length-limited UCS-2 string. ucs2_strnlen(s, maxlength) counts the 16-bit
   units of s before the first 0 unit, stopping at maxlength.

   SPECIFICATION (see ../POSTCONDITIONS.md, "ucs2_strnlen")
   --------------------------------------------------
   ucs2_strnlen_post at each RET: RAX <= maxlength, the units s[0, RAX) are nonzero, and RAX
   = maxlength or s[RAX] = 0. Unit i is the 16-bit little-endian word at address s + 2i (mod
   2^64).

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol ucs2_strnlen at 0xffffffff81674e70 (33 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_ucs2_strnlen_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: RDI = s, RSI = maxlength, RSP = rsp, memory m. No preconditions. Output:
   ucs2_strnlen_post m s maxlength RAX and RSP = rsp at the RETs 0xffffffff81674e8f and
   ...4e90. Memory and the callee-saved registers are unchanged.
   Proof:
     invariant at the unit test 0xffffffff81674e85 (RDX = k < maxlength, RAX = maxlength,
     units s[0, k) nonzero).
   ucs2_strnlen_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_ucs2_strnlen_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_scan.
Open Scope N.

Theorem ucs2_strnlen_nwc: forall s2 s1, lk_ucs2_strnlen_amd64 s1 = lk_ucs2_strnlen_amd64 s2.
Proof. reflexivity. Qed.

Theorem ucs2_strnlen_welltyped: welltyped_prog x64typctx lk_ucs2_strnlen_amd64.
Proof. exact welltyped. Qed.

Theorem ucs2_strnlen_preserves_memory:
  forall_endstates lk_ucs2_strnlen_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem ucs2_strnlen_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_ucs2_strnlen_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition ucs2_strnlen_post (m:memory) s n (rax:N) :=
  rax <= n /\ (forall i, i < rax -> m Ⓦ[s + 2*i] <> 0) /\ (rax = n \/ m Ⓦ[s + 2*rax] = 0).

Definition ucs2_strnlen_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81674e8f | 0xffffffff81674e90 => true
  | _ => false
  end | _ => false end.

Definition ucs2_strnlen_invs (m s n rsp:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0xffffffff81674e70 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSI = n /\ st R_RSP = rsp)
  | 0xffffffff81674e85 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RAX = n /\ st R_RSP = rsp /\ n < 2^64 /\
       exists k, k < n /\ st R_RDX = k /\ forall i, i < k -> m Ⓦ[s + 2*i] <> 0)
  | 0xffffffff81674e8f | 0xffffffff81674e90 => Some (ucs2_strnlen_post m s n (st R_RAX) /\ st R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem ucs2_strnlen_correct_lift:
  forall st t st' x' m s n rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81674e70,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (N: st R_RSI = n) (RSP: st R_RSP = rsp),
  satisfies_all lk_ucs2_strnlen_amd64 (ucs2_strnlen_invs m s n rsp) ucs2_strnlen_exit ((x',st')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 . rename t1 into t.
  destruct_inv 64 PRE.

  { destruct PRE as [MEM [S [Hn RSP]]].
    assert (NL: n < 2^64) by (rewrite <- Hn; apply (MDL1 R_RSI 64), eq_refl).
    repeat x64_step; scan_subst; scan_bc.
      split; [|reflexivity]. subst n. split. reflexivity. split. intros; lia. left; reflexivity.
      scan_refl. exists 0. split. lia. split. reflexivity. intros. lia. }
  { destruct PRE as [MEM [S [AX [RSP [NL [k [KN [DX NZ]]]]]]]].
    repeat x64_step; scan_subst; scan_bc; rewrite ?(N.mul_comm k 2) in *.
      split; [|reflexivity]. split. lia. split. assumption. right. assumption.
      assert (K1: k + 1 = (n)). rewrite scan_msub1 in BC0 by lia. lia.
        split; [|reflexivity]. split. lia. split; [|left; reflexivity].
        intros i I. destruct (N.lt_ge_cases i k). apply NZ; assumption. replace i with k by lia. assumption.
      assert (K1: k + 1 <> (n)). intro E. apply BC0. rewrite scan_msub1 by lia. lia.
        scan_refl. exists (k+1). rewrite N.add_comm, N.mod_small by lia. split. lia. split. reflexivity.
        intros i I. destruct (N.lt_ge_cases i k). apply NZ; assumption. replace i with k by lia. assumption. }
Qed.

Theorem ucs2_strnlen_correct:
  forall prog (SUB: lk_ucs2_strnlen_amd64 ⊆2 prog)
         st t st' x' m s n rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81674e70,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (N: st R_RSI = n) (RSP: st R_RSP = rsp),
  satisfies_all prog (ucs2_strnlen_invs m s n rsp) ucs2_strnlen_exit ((x',st')::t).
Proof. intros. lift_to_prog lk_ucs2_strnlen_amd64 ucs2_strnlen_invs ucs2_strnlen_correct_lift. Qed.
