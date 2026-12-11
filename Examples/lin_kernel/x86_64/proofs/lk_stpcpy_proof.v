(* stpcpy -- Copy a string and return a pointer to its end
   (Linux 6.18.67, lib/string.c, x86_64)

   SEMANTICS
   ---------
   Copy a string and return a pointer to its end. stpcpy(dest, src) copies src, its NUL
   included, to dest and returns a pointer to the copied NUL.

   SPECIFICATION (see ../POSTCONDITIONS.md, "stpcpy")
   --------------------------------------------
   At the RET: with K the length of src, RAX = dest ⊕ K, and the final memory is memi m' m
   dest src (K+1): byte dest + i is src[i] for i <= K, every other byte unchanged. Byte
   addresses are mod 2^64.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol stpcpy at 0xffffffff81ec54b0 (25 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_stpcpy_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: RDI = dest, RSI = src, RSP = rsp, memory m. Preconditions: src[0, K) nonzero and
   src[K] = 0; dest[0, K] and src[0, K] do not overlap. Output: RAX = dest ⊕ K, RSP = rsp
   and memi at the RET 0xffffffff81ec54c8. The callee-saved registers are unchanged.
   Proof:
     the entry is also the loop head; invariant at 0xffffffff81ec54b0 (RSI = src ⊕ i, RDI =
     dest ⊕ i, i <= K, dest[0, i) copied). Copy lemmas in lk_copy.v.
   stpcpy_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_stpcpy_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_scan lk_swar lk_copy.
Open Scope N.

Theorem stpcpy_nwc: forall s2 s1, lk_stpcpy_amd64 s1 = lk_stpcpy_amd64 s2.
Proof. reflexivity. Qed.

Theorem stpcpy_welltyped: welltyped_prog x64typctx lk_stpcpy_amd64.
Proof. exact welltyped. Qed.

Theorem stpcpy_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_stpcpy_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition stpcpy_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81ec54c8 => true
  | _ => false
  end | _ => false end.

Definition stpcpy_invs (m d s K rsp:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0xffffffff81ec54b0 => Some (st R_RSP = rsp /\
       exists i, i <= K /\ st R_RSI = s ⊕ i /\ st R_RDI = d ⊕ i /\ memi (st V_MEM64) m d s i)
  | 0xffffffff81ec54c8 => Some (st R_RAX = d ⊕ K /\ st R_RSP = rsp /\ memi (st V_MEM64) m d s (K+1))
  | _ => None
  end | _ => None end.

Theorem stpcpy_correct_lift:
  forall st t st' x' m d s K rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81ec54b0,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (D: st R_RDI = d) (S: st R_RSI = s) (RSP: st R_RSP = rsp)
         (SL: all_before m s K (fun b => b <> 0)) (SK: m Ⓑ[s + K] = 0)
         (NO: ~ overlap 64 d (K+1) s (K+1)),
  satisfies_all lk_stpcpy_amd64 (stpcpy_invs m d s K rsp) stpcpy_exit ((x',st')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. split. assumption. exists 0. split. lia.
    assert (s < 2^64) by (rewrite <- S; apply (MDL R_RSI 64), eq_refl).
    assert (d < 2^64) by (rewrite <- D; apply (MDL R_RDI 64), eq_refl).
    rewrite !N.add_0_r, !N.mod_small by assumption. split. assumption. split. assumption. apply memi_0. assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 SL SK NO. rename t1 into t.
  assert (KL: K < 2^64 - 1).
    pose proof (str_lt m s K SL SK). pose proof (src_far d s (K+1) 0 NO ltac:(lia)).
    pose proof (msub_lt (s+0) d). lia.
  destruct_inv 64 PRE.

  { destruct PRE as [RSP [i [IK [SI [DI MI]]]]].
    repeat x64_step; scan_subst; scan_bc;
      rewrite (src_read _ m d s (K+1) i i MI) in * by (assumption || lia).
      assert (IK': i = K). destruct (N.eq_dec i K). assumption. exfalso. apply (SL i). lia. assumption.
        subst i. scan_refl. rewrite (N.add_comm 1 K). apply cp_byte. assumption. lia. reflexivity.
      assert (i < K). destruct (N.eq_dec i K). subst. contradiction. lia.
        scan_refl. exists (i+1). split. lia. split. scan_next. split. scan_next. apply cp_byte. assumption. lia. reflexivity. }
Qed.

Theorem stpcpy_correct:
  forall prog (SUB: lk_stpcpy_amd64 ⊆2 prog)
         st t st' x' m d s K rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81ec54b0,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (D: st R_RDI = d) (S: st R_RSI = s) (RSP: st R_RSP = rsp)
         (SL: all_before m s K (fun b => b <> 0)) (SK: m Ⓑ[s + K] = 0)
         (NO: ~ overlap 64 d (K+1) s (K+1)),
  satisfies_all prog (stpcpy_invs m d s K rsp) stpcpy_exit ((x',st')::t).
Proof. intros. lift_to_prog lk_stpcpy_amd64 stpcpy_invs stpcpy_correct_lift. Qed.
