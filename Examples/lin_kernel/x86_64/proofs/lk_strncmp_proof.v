(* strncmp -- Compare at most n bytes of two strings
   (Linux 6.18.67, lib/string.c, x86_64)

   SEMANTICS
   ---------
   Compare at most n bytes of two strings. strncmp(cs, ct, count) returns 0 if they agree up
   to count bytes or a common NUL, else -1 or 1 by the first differing byte as unsigned
   char.

   SPECIFICATION (see ../POSTCONDITIONS.md, "strncmp")
   ---------------------------------------------
   strncmp_post: there is an i such that bytes 0..i-1 of s1 and s2 are equal and nonzero
   (same_upto), and either i = n and RAX = 0; or i < n, both bytes at i are NUL and RAX = 0;
   or i < n, the bytes at i differ and RAX = 0xffffffff (-1 as int, upper half zero) if
   s1[i] < s2[i] unsigned, else 1. Addresses are taken mod 2^64; no termination claim
   (partial correctness).

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol strncmp at 0xffffffff81ec5520 (40 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_strncmp_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: RDI = s1, RSI = s2, RDX = n (size_t), RSP = rsp, memory m. No preconditions.
   Output: strncmp_post and RSP = rsp at the RETs 0xffffffff81ec5544 and ...5547. Memory and
   callee-saved registers are unchanged.
   Proof:
     invariant at the loop head 0xffffffff81ec5536: RAX = k < n and same_upto m s1 s2 k.
   strncmp_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_strncmp_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset lk_scan lk_bitmap.
Open Scope N.

Theorem strncmp_nwc: forall s2 s1, lk_strncmp_amd64 s1 = lk_strncmp_amd64 s2.
Proof. reflexivity. Qed.

Theorem strncmp_welltyped: welltyped_prog x64typctx lk_strncmp_amd64.
Proof. exact welltyped. Qed.

Theorem strncmp_preserves_memory:
  forall_endstates lk_strncmp_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem strncmp_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_strncmp_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* the first k bytes of s1 and s2 agree and none of them is NUL *)
Definition same_upto (m:memory) s1 s2 k := forall j, j < k -> m Ⓑ[s1 + j] = m Ⓑ[s2 + j] /\ m Ⓑ[s1 + j] <> 0.

Definition strncmp_post (m:memory) s1 s2 n rax :=
  exists i, same_upto m s1 s2 i /\
   (i = n /\ rax = 0 \/
    i < n /\ m Ⓑ[s1 + i] = 0 /\ m Ⓑ[s2 + i] = 0 /\ rax = 0 \/
    i < n /\ m Ⓑ[s1 + i] <> m Ⓑ[s2 + i] /\ rax = if m Ⓑ[s1 + i] <? m Ⓑ[s2 + i] then 2^32 - 1 else 1).

Definition strncmp_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81ec5544 | 0xffffffff81ec5547 => true
  | _ => false
  end | _ => false end.

Definition strncmp_invs (m s1 s2 n rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81ec5520 => Some (s V_MEM64 = m /\ s R_RDI = s1 /\ s R_RSI = s2 /\ s R_RDX = n /\ s R_RSP = rsp)
  | 0xffffffff81ec5536 => Some (s V_MEM64 = m /\ s R_RDI = s1 /\ s R_RSI = s2 /\ s R_RDX = n /\ s R_RSP = rsp /\
                            exists k, k < n /\ s R_RAX = k /\ same_upto m s1 s2 k)
  | 0xffffffff81ec5544 | 0xffffffff81ec5547 => Some (strncmp_post m s1 s2 n (s R_RAX) /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Lemma su_ext: forall m s1 s2 k, same_upto m s1 s2 k -> m Ⓑ[s1 + k] = m Ⓑ[s2 + k] -> m Ⓑ[s1 + k] <> 0 ->
  same_upto m s1 s2 (k+1).
Proof.
  intros m s1 s2 k SU E NZ j J. destruct (N.lt_ge_cases j k). apply SU; assumption.
  replace j with k by lia. split; assumption.
Qed.

Theorem strncmp_correct_lift:
  forall s t s' x' m s1 s2 n rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81ec5520,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (S1: s R_RDI = s1) (S2: s R_RSI = s2) (Hn: s R_RDX = n) (RSP: s R_RSP = rsp),
  satisfies_all lk_strncmp_amd64 (strncmp_invs m s1 s2 n rsp) strncmp_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  { destruct PRE as [MEM [S1 [S2 [Hn RSP]]]].
    repeat x64_step; scan_subst; scan_bc.
      split; [|reflexivity]. exists 0. split. intros j J; lia. left. split. symmetry; assumption. reflexivity.
      scan_refl. exists 0. split. lia. split. reflexivity. intros j J; lia. }
  { destruct PRE as [MEM [S1 [S2 [Hn [RSP [k [KN [AX SU]]]]]]]].
    assert (NB: n < 2^64) by (rewrite <- Hn; apply MDL1 with (v:=R_RDX); reflexivity) || idtac.
    repeat x64_step; scan_subst; scan_bc.
      split; [|reflexivity]. exists k. split. assumption. right. left.
        split. assumption. split. assumption. split. rewrite <- BC. assumption. reflexivity.
      split; [|reflexivity]. exists (k+1). split. apply su_ext; assumption. left.
        split. rewrite N.mod_small in BC1 by lia. lia. reflexivity.
      assert (K1: k + 1 <> n). intro E. apply BC1. rewrite N.mod_small by lia. lia.
        scan_refl. exists (k+1). split. lia. split. rewrite N.mod_small by lia. lia. apply su_ext; assumption.
      split; [|reflexivity]. exists k. split. assumption. right. right. split. assumption. split. assumption. reflexivity. }
Qed.

Theorem strncmp_correct:
  forall prog (SUB: lk_strncmp_amd64 ⊆2 prog)
         s t s' x' m s1 s2 n rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81ec5520,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (S1: s R_RDI = s1) (S2: s R_RSI = s2) (Hn: s R_RDX = n) (RSP: s R_RSP = rsp),
  satisfies_all prog (strncmp_invs m s1 s2 n rsp) strncmp_exit ((x',s')::t).
Proof. intros. lift_to_prog lk_strncmp_amd64 strncmp_invs strncmp_correct_lift. Qed.
