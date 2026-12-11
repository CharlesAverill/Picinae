(* ucs2_strncmp -- Compare at most len UCS-2 characters of two strings
   (Linux 6.18.67, lib/ucs2_string.c, x86_64)

   SEMANTICS
   ---------
   Compare at most len UCS-2 characters of two strings. ucs2_strncmp(a, b, len) returns 0 if
   they agree for len characters or up to a common NUL, else -1 or 1 by the first differing
   16-bit character (unsigned).

   SPECIFICATION (see ../POSTCONDITIONS.md, "ucs2_strncmp")
   --------------------------------------------------
   ucs2_strncmp_post: there is an i such that characters 0..i-1 (16-bit little-endian words
   at a + 2j, b + 2j) are equal and nonzero, and either i = len and RAX = 0; or i < len,
   both characters NUL and RAX = 0; or i < len, they differ and RAX = 0xffffffff if a[i] <
   b[i], else 1. Addresses mod 2^64; partial correctness.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol ucs2_strncmp at 0xffffffff81674ef0 (50 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_ucs2_strncmp_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: RDI = a, RSI = b, RDX = len, RSP = rsp, memory m. No preconditions. Output:
   ucs2_strncmp_post and RSP = rsp at the RETs 0xffffffff81674f18, ...4f1b, ...4f21. Memory
   and callee-saved registers are unchanged.
   Proof:
     invariant at the loop head 0xffffffff81674f09: RAX = k < len, wsame_upto m a b k.
   ucs2_strncmp_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_ucs2_strncmp_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset lk_scan lk_bitmap.
Open Scope N.

Theorem ucs2_strncmp_nwc: forall s2 s1, lk_ucs2_strncmp_amd64 s1 = lk_ucs2_strncmp_amd64 s2.
Proof. reflexivity. Qed.

Theorem ucs2_strncmp_welltyped: welltyped_prog x64typctx lk_ucs2_strncmp_amd64.
Proof. exact welltyped. Qed.

Theorem ucs2_strncmp_preserves_memory:
  forall_endstates lk_ucs2_strncmp_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem ucs2_strncmp_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_ucs2_strncmp_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition wsame_upto (m:memory) a b k := forall j, j < k -> m Ⓦ[a + 2*j] = m Ⓦ[b + 2*j] /\ m Ⓦ[a + 2*j] <> 0.

Definition ucs2_strncmp_post (m:memory) a b n rax :=
  exists i, wsame_upto m a b i /\
   (i = n /\ rax = 0 \/
    i < n /\ m Ⓦ[a + 2*i] = 0 /\ m Ⓦ[b + 2*i] = 0 /\ rax = 0 \/
    i < n /\ m Ⓦ[a + 2*i] <> m Ⓦ[b + 2*i] /\ rax = if m Ⓦ[a + 2*i] <? m Ⓦ[b + 2*i] then 2^32 - 1 else 1).

Definition ucs2_strncmp_exit (t:trace) :=
  match t with (Addr x,_)::_ => match x with
  | 0xffffffff81674f18 | 0xffffffff81674f1b | 0xffffffff81674f21 => true
  | _ => false
  end | _ => false end.

Definition ucs2_strncmp_invs (m a b n rsp:N) (t:trace) :=
  match t with (Addr x,s)::_ => match x with
  | 0xffffffff81674ef0 => Some (s V_MEM64 = m /\ s R_RDI = a /\ s R_RSI = b /\ s R_RDX = n /\ s R_RSP = rsp)
  | 0xffffffff81674f09 => Some (s V_MEM64 = m /\ s R_RDI = a /\ s R_RSI = b /\ s R_RDX = n /\ s R_RSP = rsp /\ n < 2^64 /\
                            exists k, k < n /\ s R_RAX = k /\ wsame_upto m a b k)
  | 0xffffffff81674f18 | 0xffffffff81674f1b | 0xffffffff81674f21 => Some (ucs2_strncmp_post m a b n (s R_RAX) /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Lemma wsu_ext: forall m a b k, wsame_upto m a b k -> m Ⓦ[a + 2*k] = m Ⓦ[b + 2*k] -> m Ⓦ[a + 2*k] <> 0 ->
  wsame_upto m a b (k+1).
Proof.
  intros m a b k SU E NZ j J. destruct (N.lt_ge_cases j k). apply SU; assumption.
  replace j with k by lia. split; assumption.
Qed.

Theorem ucs2_strncmp_correct_lift:
  forall s t s' x' m a b n rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81674ef0,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (A: s R_RDI = a) (B: s R_RSI = b) (Hn: s R_RDX = n) (RSP: s R_RSP = rsp),
  satisfies_all lk_ucs2_strncmp_amd64 (ucs2_strncmp_invs m a b n rsp) ucs2_strncmp_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  { destruct PRE as [MEM [A [B [Hn RSP]]]].
    assert (NB: n < 2^64) by (rewrite <- Hn; apply MDL1 with (v:=R_RDX); reflexivity).
    repeat x64_step; scan_subst; scan_bc.
      split; [|reflexivity]. exists 0. split. intros j J; lia. left. split. symmetry; assumption. reflexivity.
      scan_refl. exists 0. split. lia. split. reflexivity. intros j J; lia. }
  { destruct PRE as [MEM [A [B [Hn [RSP [NB [k [KN [AX SU]]]]]]]]].
    repeat x64_step; scan_subst; scan_bc; rewrite ?(N.mul_comm k 2) in *.
      split; [|reflexivity]. exists k. split. assumption. right. right. split. assumption. split. lia.
        rewrite (proj2 (N.ltb_lt _ _) BC). reflexivity.
      split; [|reflexivity]. exists k. split. assumption. right. left.
        split. assumption. split. assumption. split. rewrite <- BC0. assumption. reflexivity.
      split; [|reflexivity]. exists (k+1). split. apply wsu_ext; assumption. left.
        split. rewrite N.mod_small in BC2 by lia. lia. reflexivity.
      assert (K1: k + 1 <> n). intro E. apply BC2. rewrite N.mod_small by lia. lia.
        scan_refl. exists (k+1). split. lia. split. rewrite N.mod_small by lia. lia. apply wsu_ext; assumption.
      split; [|reflexivity]. exists k. split. assumption. right. right. split. assumption. split. assumption.
        rewrite (proj2 (N.ltb_ge _ _) BC). reflexivity. }
Qed.

Theorem ucs2_strncmp_correct:
  forall prog (SUB: lk_ucs2_strncmp_amd64 ⊆2 prog)
         s t s' x' m a b n rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81674ef0,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (A: s R_RDI = a) (B: s R_RSI = b) (Hn: s R_RDX = n) (RSP: s R_RSP = rsp),
  satisfies_all prog (ucs2_strncmp_invs m a b n rsp) ucs2_strncmp_exit ((x',s')::t).
Proof. intros. lift_to_prog lk_ucs2_strncmp_amd64 ucs2_strncmp_invs ucs2_strncmp_correct_lift. Qed.
