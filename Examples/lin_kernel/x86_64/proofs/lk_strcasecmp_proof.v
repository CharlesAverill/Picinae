(* strcasecmp -- Compare two strings ignoring case
   (Linux 6.18.67, lib/string.c, x86_64)

   SEMANTICS
   ---------
   Compare two strings ignoring case. strcasecmp(s1, s2) lowers each byte with tolower and
   stops at the first differing pair or at a NUL, returning c1 - c2.

   SPECIFICATION (see ../POSTCONDITIONS.md, "strcasecmp")
   ------------------------------------------------
   strcasecmp_post: there is an i such that the lowered bytes 0..i-1 of s1 and s2 are equal
   and nonzero (same_ci), the lowered bytes at i differ or the one from s1 is NUL, and RAX =
   (c1 - c2) mod 2^32 for the lowered bytes c1, c2 at i. tolower is klower: the byte + 32
   (mod 256) when bit 0 (_U) of _ctype[b] at 0xffffffff82188620 is set, else the byte. The
   table contents are not fixed by the spec. Addresses are mod 2^64; partial correctness.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol strcasecmp at 0xffffffff81ec5410 (72 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_strcasecmp_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: RDI = s1, RSI = s2, RSP = rsp, memory m. No preconditions. Output: strcasecmp_post
   and RSP = rsp at the RET 0xffffffff81ec5457. Memory and callee-saved registers are
   unchanged.
   Proof:
     invariant at the loop head 0xffffffff81ec5413: R8 = k mod 2^64 and same_ci m s1 s2 k
     (the index register may wrap).
   strcasecmp_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_strcasecmp_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset lk_scan lk_bitmap.
Open Scope N.

Theorem strcasecmp_nwc: forall s2 s1, lk_strcasecmp_amd64 s1 = lk_strcasecmp_amd64 s2.
Proof. reflexivity. Qed.

Theorem strcasecmp_welltyped: welltyped_prog x64typctx lk_strcasecmp_amd64.
Proof. exact welltyped. Qed.

Theorem strcasecmp_preserves_memory:
  forall_endstates lk_strcasecmp_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem strcasecmp_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_strcasecmp_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition ctype_tab := 0xffffffff82188620.

(* the kernel's tolower: _ctype[b] & _U (bit 0) marks an upper-case byte, mapped to b + 32 *)
Definition klower (m:memory) b := if m Ⓑ[ctype_tab + b] mod 2 =? 0 then b else (32 + b) mod 2^8.

Definition same_ci (m:memory) s1 s2 k := forall j, j < k ->
  klower m (m Ⓑ[s1 + j]) = klower m (m Ⓑ[s2 + j]) /\ klower m (m Ⓑ[s1 + j]) <> 0.

Definition strcasecmp_post (m:memory) s1 s2 rax :=
  exists i, same_ci m s1 s2 i /\
    (klower m (m Ⓑ[s1 + i]) <> klower m (m Ⓑ[s2 + i]) \/ klower m (m Ⓑ[s1 + i]) = 0) /\
    rax = msub 32 (klower m (m Ⓑ[s1 + i])) (klower m (m Ⓑ[s2 + i])).

Definition strcasecmp_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81ec5457 => true
  | _ => false
  end | _ => false end.

Definition strcasecmp_invs (m s1 s2 rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81ec5410 => Some (s V_MEM64 = m /\ s R_RDI = s1 /\ s R_RSI = s2 /\ s R_RSP = rsp)
  | 0xffffffff81ec5413 => Some (s V_MEM64 = m /\ s R_RDI = s1 /\ s R_RSI = s2 /\ s R_RSP = rsp /\
                            exists k, s R_R8 = k mod 2^64 /\ same_ci m s1 s2 k)
  | 0xffffffff81ec5457 => Some (strcasecmp_post m s1 s2 (s R_RAX) /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Lemma ct_addr: forall (m:memory) b, m Ⓑ[msub 64 b 2112322016] = m Ⓑ[ctype_tab + b].
Proof.
  intros. unfold msub. rewrite getmem_mod_l. change (2112322016 mod 2^64) with 2112322016.
  f_equal. unfold ctype_tab. lia.
Qed.

Lemma byte_kmod: forall (m:memory) s k, m Ⓑ[s + k mod 2^64] = m Ⓑ[s + k].
Proof. intros. rewrite <- getmem_mod_l, N.add_mod_idemp_r, getmem_mod_l by discriminate. reflexivity. Qed.

Lemma inc_kmod: forall k, 1 ⊕ k mod 2^64 = (k + 1) mod 2^64.
Proof. intros. rewrite N.add_mod_idemp_r by discriminate. f_equal. lia. Qed.

Lemma ci_ext: forall m s1 s2 k, same_ci m s1 s2 k ->
  klower m (m Ⓑ[s1 + k]) = klower m (m Ⓑ[s2 + k]) -> klower m (m Ⓑ[s1 + k]) <> 0 -> same_ci m s1 s2 (k+1).
Proof. intros m s1 s2 k SU E NZ j J. destruct (N.lt_ge_cases j k). apply SU; assumption. replace j with k by lia. split; assumption. Qed.

Lemma kl_lo: forall (m:memory) a, m Ⓑ[ctype_tab + m Ⓑ[a]] mod 2 = 0 -> m Ⓑ[a] = klower m (m Ⓑ[a]).
Proof. intros m a H. unfold klower. rewrite H. reflexivity. Qed.

Lemma kl_up: forall (m:memory) a, m Ⓑ[ctype_tab + m Ⓑ[a]] mod 2 <> 0 -> (32 + m Ⓑ[a]) mod 2^8 = klower m (m Ⓑ[a]).
Proof. intros m a H. unfold klower. apply N.eqb_neq in H. rewrite H. reflexivity. Qed.

Ltac klfix := repeat match goal with
  | H: ?mm Ⓑ[ctype_tab + ?mm Ⓑ[?a]] mod 2 = 0 |- _ => let E := fresh "E" in pose proof (kl_lo mm a H) as E; clear H; rewrite E in *; clear E
  | H: ?mm Ⓑ[ctype_tab + ?mm Ⓑ[?a]] mod 2 <> 0 |- _ => let E := fresh "E" in pose proof (kl_up mm a H) as E; clear H; rewrite E in *; clear E
  end.

Theorem strcasecmp_correct_lift:
  forall s t s' x' m s1 s2 rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81ec5410,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (S1: s R_RDI = s1) (S2: s R_RSI = s2) (RSP: s R_RSP = rsp),
  satisfies_all lk_strcasecmp_amd64 (strcasecmp_invs m s1 s2 rsp) strcasecmp_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  { destruct PRE as [MEM [S1 [S2 RSP]]].
    repeat x64_step; scan_subst; scan_bc.
    scan_refl. exists 0. split. reflexivity. intros j J; lia. }
  { destruct PRE as [MEM [S1 [S2 [RSP [k [R8 SU]]]]]].
    repeat x64_step; scan_subst; scan_bc; rewrite ?byte_kmod, ?ct_addr in *; klfix.
    all: first
      [ split; [|reflexivity]; exists k; split; [assumption|split; [first [left; assumption | right; assumption] | reflexivity]]
      | scan_refl; exists (k+1); split; [rewrite N.add_comm; reflexivity | apply ci_ext; assumption]
      ]. }
Qed.

Theorem strcasecmp_correct:
  forall prog (SUB: lk_strcasecmp_amd64 ⊆2 prog)
         s t s' x' m s1 s2 rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81ec5410,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (S1: s R_RDI = s1) (S2: s R_RSI = s2) (RSP: s R_RSP = rsp),
  satisfies_all prog (strcasecmp_invs m s1 s2 rsp) strcasecmp_exit ((x',s')::t).
Proof. intros. lift_to_prog lk_strcasecmp_amd64 strcasecmp_invs strcasecmp_correct_lift. Qed.
