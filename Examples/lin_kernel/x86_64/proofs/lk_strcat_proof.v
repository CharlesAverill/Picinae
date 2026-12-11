(* strcat -- Append one string to another
   (Linux 6.18.67, lib/string.c, x86_64)

   SEMANTICS
   ---------
   Append one string to another. strcat(dest, src) finds the NUL of dest and copies src,
   with its NUL, there; it returns dest.

   SPECIFICATION (see ../POSTCONDITIONS.md, "strcat")
   --------------------------------------------
   strcat_post: memory = memi mem' m (d + L) s (K+1): the K+1 bytes of src (its NUL
   included) are copied to d + L and every other byte is unchanged, where L is the length of
   dest and K the length of src. RAX = d.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol strcat at 0xffffffff81ec54d0 (41 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_strcat_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: RDI = d, RSI = s, RSP = rsp, memory m. Pre: d is a string of length L (bytes
   0..L-1 nonzero, byte L NUL), s a string of length K, and the K+1 bytes at d + L do not
   overlap the K+1 bytes of s. Output: RAX = d, strcat_post and RSP = rsp at the RET
   0xffffffff81ec54f8. Callee-saved registers are unchanged.
   Proof:
     invariants at the scan loop 0xffffffff81ec54db (RCX = d + k, bytes 0..k nonzero) and
     the copy loop 0xffffffff81ec54e6 (RCX = d + L, RDX = i <= K, memi .. i). find_len pins
     the scan's stopping point to L.
   strcat_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_strcat_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_scan lk_swar lk_copy.
Open Scope N.

Theorem strcat_nwc: forall s2 s1, lk_strcat_amd64 s1 = lk_strcat_amd64 s2.
Proof. reflexivity. Qed.

Theorem strcat_welltyped: welltyped_prog x64typctx lk_strcat_amd64.
Proof. exact welltyped. Qed.

Theorem strcat_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_strcat_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition strcat_post (m mem':memory) d s L K := memi mem' m (d ⊕ L) s (K+1).

Definition strcat_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81ec54f8 => true
  | _ => false
  end | _ => false end.

Definition strcat_invs (m d s L K rsp:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0xffffffff81ec54d0 => Some (st V_MEM64 = m /\ st R_RDI = d /\ st R_RSI = s /\ st R_RSP = rsp)
  | 0xffffffff81ec54db => Some (st V_MEM64 = m /\ st R_RAX = d /\ st R_RSI = s /\ st R_RSP = rsp /\
       exists k, st R_RCX = d ⊕ k /\ all_before m d (k+1) (fun b => b <> 0))
  | 0xffffffff81ec54e6 => Some (st R_RAX = d /\ st R_RSI = s /\ st R_RSP = rsp /\ st R_RCX = d ⊕ L /\
       exists i, i <= K /\ st R_RDX = i /\ memi (st V_MEM64) m (d ⊕ L) s i)
  | 0xffffffff81ec54f8 => Some (st R_RAX = d /\ st R_RSP = rsp /\ strcat_post m (st V_MEM64) d s L K)
  | _ => None
  end | _ => None end.

Lemma find_len: forall (m:memory) d L k, all_before m d k (fun b => b <> 0) -> m Ⓑ[d + k] = 0 ->
  all_before m d L (fun b => b <> 0) -> m Ⓑ[d + L] = 0 -> k = L.
Proof.
  intros m d L k AK ZK AL ZL. destruct (N.lt_trichotomy k L) as [H|[H|H]].
  exfalso. apply (AL k H ZK). assumption. exfalso. apply (AK L H ZL).
Qed.

Lemma st_addr: forall (mem:memory) d L i v, mem [Ⓑ d + L + i := v] = mem [Ⓑ d ⊕ L + i := v].
Proof.
  intros. rewrite <- (setmem_mod_l _ _ _ _ (d ⊕ L + i)), <- (setmem_mod_l _ _ _ _ (d + L + i)).
  rewrite N.add_mod_idemp_l by discriminate. reflexivity.
Qed.

Theorem strcat_correct_lift:
  forall st t st' x' m d s L K rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81ec54d0,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (D: st R_RDI = d) (S: st R_RSI = s) (RSP: st R_RSP = rsp)
         (DL: all_before m d L (fun b => b <> 0)) (DK: m Ⓑ[d + L] = 0)
         (SL: all_before m s K (fun b => b <> 0)) (SK: m Ⓑ[s + K] = 0)
         (NO: ~ overlap 64 (d ⊕ L) (K+1) s (K+1)),
  satisfies_all lk_strcat_amd64 (strcat_invs m d s L K rsp) strcat_exit ((x',st')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 DL DK SL SK NO. rename t1 into t.
  assert (KL: K < 2^64 - 1).
    pose proof (str_lt m s K SL SK). pose proof (src_far (d ⊕ L) s (K+1) 0 NO ltac:(lia)).
    pose proof (msub_lt (s+0) (d ⊕ L)). lia.
  destruct_inv 64 PRE.

  { destruct PRE as [MEM [D [S RSP]]].
    assert (DB: d < 2^64) by (rewrite <- D; apply MDL1 with (v:=R_RDI); reflexivity).
    repeat x64_step; scan_subst; scan_bc.
      assert (L0: L = 0) by (symmetry; apply (find_len m d L 0); [intros j J; lia | rewrite N.add_0_r; assumption | assumption | assumption]).
        subst L. scan_refl. split. rewrite N.add_0_r, N.mod_small; [reflexivity|assumption].
        exists 0. split. lia. split. reflexivity. apply memi_0; reflexivity.
      scan_refl. exists 0. split. rewrite N.add_0_r, N.mod_small; [reflexivity|assumption].
        intros j J. replace j with 0 by lia. rewrite N.add_0_r. assumption. }
  { destruct PRE as [MEM [AX [S [RSP [k [CX AB]]]]]].
    repeat x64_step; scan_subst; scan_bc.
      assert (LK: k + 1 = L) by (apply (find_len m d L (k+1)); assumption).
        scan_refl. split. rewrite <- LK. apply scan_addr1.
        exists 0. split. lia. split. reflexivity. apply memi_0; reflexivity.
      scan_refl. exists (k+1). split. apply scan_addr1.
        intros j J. destruct (N.lt_ge_cases j (k+1)). apply AB; assumption. replace j with (k+1) by lia. assumption. }
  { destruct PRE as [AX [S [RSP [CX [i [IK [DX MI]]]]]]].
    repeat x64_step; scan_subst; scan_bc;
      rewrite (src_read _ m (d ⊕ L) s (K+1) i i MI) in * by (assumption || lia); rewrite ?st_addr.
      assert (IK': i = K). destruct (N.eq_dec i K). assumption. exfalso. apply (SL i). lia. assumption.
        subst i. split. reflexivity. split. reflexivity. apply cp_byte. assumption. lia. reflexivity.
      assert (i < K). destruct (N.eq_dec i K). subst. contradiction. lia.
        scan_refl. exists (i+1). split. lia. split. rewrite N.add_comm. apply N.mod_small. lia.
        apply cp_byte. assumption. lia. reflexivity. }
Qed.

Theorem strcat_correct:
  forall prog (SUB: lk_strcat_amd64 ⊆2 prog)
         st t st' x' m d s L K rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81ec54d0,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (D: st R_RDI = d) (S: st R_RSI = s) (RSP: st R_RSP = rsp)
         (DL: all_before m d L (fun b => b <> 0)) (DK: m Ⓑ[d + L] = 0)
         (SL: all_before m s K (fun b => b <> 0)) (SK: m Ⓑ[s + K] = 0)
         (NO: ~ overlap 64 (d ⊕ L) (K+1) s (K+1)),
  satisfies_all prog (strcat_invs m d s L K rsp) strcat_exit ((x',st')::t).
Proof. intros. lift_to_prog lk_strcat_amd64 strcat_invs strcat_correct_lift. Qed.
