(* strnchr -- Find a character in a length-limited string
   (Linux 6.18.67, lib/string.c, x86_64)

   SEMANTICS
   ---------
   Find a character in a length-limited string. strnchr(s, count, c) scans at most count
   bytes of s, stopping after a NUL, and returns a pointer to the first byte equal to
   (char)c, or NULL.

   SPECIFICATION (see ../POSTCONDITIONS.md, "strnchr")
   ---------------------------------------------
   strnchr_post at each RET: either RAX = s ⊕ k with k < count, s[0, k) free of NUL and c
   mod 2^8, and s[k] = c mod 2^8; or RAX = 0 and, for some k <= count with s[0, k) free of
   NUL and c, k = count or (s[k] = 0 and c mod 2^8 <> 0). Byte addresses are taken mod 2^64,
   so s + i below is the address s ⊕ i; the statements are partial correctness and need no
   bound on the string length.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol strnchr at 0xffffffff81ec55c0 (32 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_strnchr_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: RDI = s, RSI = count, RDX = c, RSP = rsp, memory m. No preconditions. Output:
   strnchr_post m s count c RAX and RSP = rsp at the RETs 0xffffffff81ec55db and ...55df.
   Memory and the callee-saved registers are unchanged.
   Proof:
     invariant at the bound test 0xffffffff81ec55d4 (RSI = s ⊕ count, RDI = s ⊕ k, k <=
     count). The end-pointer comparison s ⊕ k = s ⊕ count is decided with count < 2^64.
   strnchr_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_strnchr_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_scan.
Open Scope N.

Theorem strnchr_nwc: forall s2 s1, lk_strnchr_amd64 s1 = lk_strnchr_amd64 s2.
Proof. reflexivity. Qed.

Theorem strnchr_welltyped: welltyped_prog x64typctx lk_strnchr_amd64.
Proof. exact welltyped. Qed.

Theorem strnchr_preserves_memory:
  forall_endstates lk_strnchr_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem strnchr_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_strnchr_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition strnchr_post (m:memory) s n c (rax:N) :=
  (exists k, k < n /\ rax = s ⊕ k /\ all_before m s k (fun b => b <> 0 /\ b <> c mod 2^8) /\ m Ⓑ[s + k] = c mod 2^8) \/
  (rax = 0 /\ exists k, k <= n /\ all_before m s k (fun b => b <> 0 /\ b <> c mod 2^8) /\
              (k = n \/ (m Ⓑ[s + k] = 0 /\ c mod 2^8 <> 0))).

Definition strnchr_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81ec55db | 0xffffffff81ec55df => true
  | _ => false
  end | _ => false end.

Definition strnchr_invs (m s n c rsp:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0xffffffff81ec55c0 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSI = n /\ st R_RDX = c /\ st R_RSP = rsp)
  | 0xffffffff81ec55d4 => Some (st V_MEM64 = m /\ st R_RDX = c /\ st R_RSP = rsp /\ st R_RSI = s ⊕ n /\ n < 2^64 /\
       exists k, k <= n /\ st R_RDI = s ⊕ k /\ all_before m s k (fun b => b <> 0 /\ b <> c mod 2^8))
  | 0xffffffff81ec55db | 0xffffffff81ec55df => Some (strnchr_post m s n c (st R_RAX) /\ st R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem strnchr_correct_lift:
  forall st t st' x' m s n c rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81ec55c0,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (Hn: st R_RSI = n) (C: st R_RDX = c) (RSP: st R_RSP = rsp),
  satisfies_all lk_strnchr_amd64 (strnchr_invs m s n c rsp) strnchr_exit ((x',st')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.

  { destruct PRE as [MEM [S [Hn [C RSP]]]].
    assert (SL: s < 2^64) by (rewrite <- S; apply (MDL1 R_RDI 64), eq_refl).
    assert (NL: n < 2^64) by (rewrite <- Hn; apply (MDL1 R_RSI 64), eq_refl).
    repeat x64_step; scan_subst; scan_bc.
    scan_refl. split. f_equal. apply N.add_comm. split. assumption.
    exists 0. split. lia. split. rewrite N.add_0_r, N.mod_small; trivial. apply all_before_0. }
  { destruct PRE as [MEM [C [RSP [SI [NL [k [KN [DI AB]]]]]]]].
    repeat x64_step; scan_subst; scan_bc.
      split; [|reflexivity]. right. split. reflexivity. exists k. split. assumption. split. assumption.
        left. rewrite <- BC. symmetry. apply N.mod_small. lia.
      split; [|reflexivity]. left. exists k. split. apply scan_lt_ne. assumption. intro E. apply BC. rewrite N.mod_small; lia.
        split. reflexivity. split. assumption. assumption.
      split; [|reflexivity]. right. split. reflexivity. exists k. split. assumption. split. assumption.
        right. split. assumption. rewrite <- BC1. intro E. apply BC0. symmetry. assumption.
      scan_refl. exists (k+1). split. assert (k <> n) by (intro E; apply BC; rewrite N.mod_small; lia). lia.
        split. scan_next. apply all_before_S. assumption. split. assumption. intro E. apply BC0. assumption. }
Qed.

Theorem strnchr_correct:
  forall prog (SUB: lk_strnchr_amd64 ⊆2 prog)
         st t st' x' m s n c rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81ec55c0,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (Hn: st R_RSI = n) (C: st R_RDX = c) (RSP: st R_RSP = rsp),
  satisfies_all prog (strnchr_invs m s n c rsp) strnchr_exit ((x',st')::t).
Proof. intros. lift_to_prog lk_strnchr_amd64 strnchr_invs strnchr_correct_lift. Qed.
