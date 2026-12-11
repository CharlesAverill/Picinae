(* strrchr -- Find the last occurrence of a character in a string
   (Linux 6.18.67, lib/string.c, x86_64)

   SEMANTICS
   ---------
   Find the last occurrence of a character in a string. strrchr(s, c) returns a pointer to
   the last byte of s, the terminating NUL included, equal to (char)c, or NULL.

   SPECIFICATION (see ../POSTCONDITIONS.md, "strrchr")
   ---------------------------------------------
   strrchr_post at the RET: for the length K of s (s[0, K) nonzero, s[K] = 0), last_upto m s
   c (K+1) RAX: either RAX = 0 and no byte of s[0, K] equals c mod 2^8, or RAX = s ⊕ j for
   the largest j <= K with s[j] = c mod 2^8. Byte addresses are taken mod 2^64, so s + i
   below is the address s ⊕ i; the statements are partial correctness and need no bound on
   the string length.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol strrchr at 0xffffffff81ec55a0 (25 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_strrchr_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: RDI = s, RSI = c, RSP = rsp, memory m. No preconditions. Output: strrchr_post m s
   c RAX and RSP = rsp at the RET 0xffffffff81ec55b8. Memory and the callee-saved registers
   are unchanged.
   Proof:
     invariant at the loop head 0xffffffff81ec55a3 (RDI = s ⊕ k, s[0, k) nonzero, last_upto
     m s c k R8): the CMOVE keeps R8 the last match seen.
   strrchr_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_strrchr_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_scan.
Open Scope N.

Theorem strrchr_nwc: forall s2 s1, lk_strrchr_amd64 s1 = lk_strrchr_amd64 s2.
Proof. reflexivity. Qed.

Theorem strrchr_welltyped: welltyped_prog x64typctx lk_strrchr_amd64.
Proof. exact welltyped. Qed.

Theorem strrchr_preserves_memory:
  forall_endstates lk_strrchr_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem strrchr_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_strrchr_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* r is the last address s ⊕ j (j < k) holding c, or 0 if none does *)
Definition last_upto (m:memory) s c k (r:N) :=
  (r = 0 /\ forall i, i < k -> m Ⓑ[s + i] <> c mod 2^8) \/
  (exists j, j < k /\ r = s ⊕ j /\ m Ⓑ[s + j] = c mod 2^8 /\
             forall i, j < i < k -> m Ⓑ[s + i] <> c mod 2^8).
Definition strrchr_post (m:memory) s c (rax:N) :=
  exists K, all_before m s K (fun b => b <> 0) /\ m Ⓑ[s + K] = 0 /\ last_upto m s c (K+1) rax.

Lemma last_upto_0: forall m s c, last_upto m s c 0 0.
Proof. left. split. reflexivity. intros. lia. Qed.

Lemma last_upto_hit: forall (m:memory) s c k, m Ⓑ[s + k] = c mod 2^8 -> last_upto m s c (k+1) (s ⊕ k).
Proof. intros. right. exists k. repeat split; try assumption. lia. intros. lia. Qed.

Lemma last_upto_miss: forall (m:memory) s c k r, m Ⓑ[s + k] <> c mod 2^8 -> last_upto m s c k r ->
  last_upto m s c (k+1) r.
Proof.
  intros m s c k r NE [[R0 H]|[j [J [R [E H]]]]].
    left. split. assumption. intros i I. destruct (N.lt_ge_cases i k). apply H; assumption. replace i with k by lia. assumption.
    right. exists j. split. lia. split. assumption. split. assumption. intros i I.
      destruct (N.lt_ge_cases i k). apply H; lia. replace i with k by lia. assumption.
Qed.

Definition strrchr_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81ec55b8 => true
  | _ => false
  end | _ => false end.

Definition strrchr_invs (m s c rsp:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0xffffffff81ec55a0 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSI = c /\ st R_RSP = rsp)
  | 0xffffffff81ec55a3 => Some (st V_MEM64 = m /\ st R_RSI = c /\ st R_RSP = rsp /\
       exists k, st R_RDI = s ⊕ k /\ all_before m s k (fun b => b <> 0) /\ last_upto m s c k (st R_R8))
  | 0xffffffff81ec55b8 => Some (strrchr_post m s c (st R_RAX) /\ st R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem strrchr_correct_lift:
  forall st t st' x' m s c rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81ec55a0,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (C: st R_RSI = c) (RSP: st R_RSP = rsp),
  satisfies_all lk_strrchr_amd64 (strrchr_invs m s c rsp) strrchr_exit ((x',st')::t).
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
    scan_refl. exists 0. split. rewrite N.add_0_r, N.mod_small; trivial. split. apply all_before_0. apply last_upto_0. }
  { destruct PRE as [MEM [C [RSP [k [DI [AB LU]]]]]].
    repeat x64_step; scan_subst; scan_bc.
      split; [|reflexivity]. exists k. split. assumption. split. assumption. apply last_upto_hit; assumption.
      scan_refl. exists (k+1). split. scan_next. split. apply all_before_S; assumption. apply last_upto_hit; assumption.
      split; [|reflexivity]. exists k. split. assumption. split. assumption. apply last_upto_miss; assumption.
      scan_refl. exists (k+1). split. scan_next. split. apply all_before_S; assumption. apply last_upto_miss; assumption. }
Qed.

Theorem strrchr_correct:
  forall prog (SUB: lk_strrchr_amd64 ⊆2 prog)
         st t st' x' m s c rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81ec55a0,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (C: st R_RSI = c) (RSP: st R_RSP = rsp),
  satisfies_all prog (strrchr_invs m s c rsp) strrchr_exit ((x',st')::t).
Proof. intros. lift_to_prog lk_strrchr_amd64 strrchr_invs strrchr_correct_lift. Qed.
