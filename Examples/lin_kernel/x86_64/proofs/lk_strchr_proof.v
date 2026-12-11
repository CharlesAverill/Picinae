(* strchr -- Find the first occurrence of a character in a string
   (Linux 6.18.67, lib/string.c, x86_64)

   SEMANTICS
   ---------
   Find the first occurrence of a character in a string. strchr(s, c) returns a pointer to
   the first byte equal to (char)c (which may be the terminating NUL when c mod 2^8 = 0), or
   NULL.

   SPECIFICATION (see ../POSTCONDITIONS.md, "strchr")
   --------------------------------------------
   strchr_post at each RET: either RAX = s ⊕ k where s[0, k) has no NUL and no c mod 2^8 and
   s[k] = c mod 2^8, or RAX = 0, c mod 2^8 <> 0 and s[k] = 0 for a k such that s[0, k) has
   no NUL and no c. Byte addresses are taken mod 2^64, so s + i below is the address s ⊕ i;
   the statements are partial correctness and need no bound on the string length.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol strchr at 0xffffffff81ec5550 (35 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_strchr_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: RDI = s, RSI = c, RSP = rsp, memory m. No preconditions. Output: strchr_post m s c
   RAX and RSP = rsp at the RETs 0xffffffff81ec556e and ...5572. Memory and the callee-saved
   registers are unchanged.
   Proof:
     invariant at the NUL test 0xffffffff81ec5568 (RDI = s ⊕ k, RAX = s[k] <> c, RDX = c mod
     2^32).
   strchr_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_strchr_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_scan.
Open Scope N.

Theorem strchr_nwc: forall s2 s1, lk_strchr_amd64 s1 = lk_strchr_amd64 s2.
Proof. reflexivity. Qed.

Theorem strchr_welltyped: welltyped_prog x64typctx lk_strchr_amd64.
Proof. exact welltyped. Qed.

Theorem strchr_preserves_memory:
  forall_endstates lk_strchr_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem strchr_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_strchr_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition strchr_post (m:memory) s c (rax:N) :=
  (exists k, rax = s ⊕ k /\ all_before m s k (fun b => b <> 0 /\ b <> c mod 2^8) /\ m Ⓑ[s + k] = c mod 2^8) \/
  (rax = 0 /\ exists k, all_before m s k (fun b => b <> 0 /\ b <> c mod 2^8) /\ m Ⓑ[s + k] = 0 /\ c mod 2^8 <> 0).

Definition strchr_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81ec556e | 0xffffffff81ec5572 => true
  | _ => false
  end | _ => false end.

Definition strchr_invs (m s c rsp:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0xffffffff81ec5550 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSI = c /\ st R_RSP = rsp)
  | 0xffffffff81ec5568 => Some (st V_MEM64 = m /\ st R_RDX = c mod 2^32 /\ st R_RSP = rsp /\
       exists k, st R_RDI = s ⊕ k /\ st R_RAX = m Ⓑ[s + k] /\ m Ⓑ[s + k] <> c mod 2^8 /\
                 all_before m s k (fun b => b <> 0 /\ b <> c mod 2^8))
  | 0xffffffff81ec556e | 0xffffffff81ec5572 => Some (strchr_post m s c (st R_RAX) /\ st R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem strchr_correct_lift:
  forall st t st' x' m s c rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81ec5550,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (C: st R_RSI = c) (RSP: st R_RSP = rsp),
  satisfies_all lk_strchr_amd64 (strchr_invs m s c rsp) strchr_exit ((x',st')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.

  { destruct PRE as [MEM [S [C RSP]]].
    assert (SL: s < 2^64) by (rewrite <- S; apply (MDL1 R_RDI 64), eq_refl).
    repeat x64_step; scan_subst; scan_bc.
      split; [|reflexivity]. left. exists 0. split. rewrite N.add_0_r, N.mod_small; trivial.
        split. apply all_before_0. rewrite N.add_0_r. assumption.
      scan_refl. exists 0. split. rewrite N.add_0_r, N.mod_small; trivial. rewrite N.add_0_r.
        split. reflexivity. split. assumption. apply all_before_0. }
  { destruct PRE as [MEM [DX [RSP [k [DI [AX [NC AB]]]]]]].
    repeat x64_step; scan_subst; scan_bc; rewrite ?scan_mod32_8 in *.
      split; [|reflexivity]. right. split. reflexivity. exists k. split. assumption.
        assert (Z: m Ⓑ[s + k] = 0) by assumption.
        split. assumption. intro E. apply NC. rewrite Z, E. reflexivity.
      split; [|reflexivity]. left. exists (k+1). split. scan_next. split.
        apply all_before_S. assumption. split; [|assumption]. intro Z. apply BC. rewrite Z. reflexivity.
        first [assumption | symmetry; assumption].
      scan_refl. exists (k+1). split. scan_next. split. reflexivity. split. assumption. apply all_before_S. assumption. split; assumption. }
Qed.

Theorem strchr_correct:
  forall prog (SUB: lk_strchr_amd64 ⊆2 prog)
         st t st' x' m s c rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81ec5550,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (C: st R_RSI = c) (RSP: st R_RSP = rsp),
  satisfies_all prog (strchr_invs m s c rsp) strchr_exit ((x',st')::t).
Proof. intros. lift_to_prog lk_strchr_amd64 strchr_invs strchr_correct_lift. Qed.
