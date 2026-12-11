(* strcpy -- Copy a NUL-terminated string
   (Linux 6.18.67, lib/string.c, x86_64)

   SEMANTICS
   ---------
   Copy a NUL-terminated string. strcpy(dest, src) copies src, its NUL included, to dest and
   returns dest.

   SPECIFICATION (see ../POSTCONDITIONS.md, "strcpy")
   --------------------------------------------
   strcpy_post at the RET: with K the length of src (src[0, K) nonzero, src[K] = 0), the
   final memory is memi m' m dest src (K+1): byte dest + i is src[i] for i <= K and every
   other byte is unchanged. RAX = dest. Byte addresses are mod 2^64.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol strcpy at 0xffffffff81ec5460 (21 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_strcpy_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: RDI = dest, RSI = src, RSP = rsp, memory m. Preconditions: src has a NUL at K
   (src[0, K) nonzero, src[K] = 0), and dest[0, K] and src[0, K] do not overlap. Output: RAX
   = dest, RSP = rsp and strcpy_post at the RET 0xffffffff81ec5474. The callee-saved
   registers are unchanged.
   Proof:
     invariant at the copy loop 0xffffffff81ec5465 (RDX = i <= K, memory = memi m dest src
     i: dest[0, i) copied). K < 2^64 - 1 follows from the NUL and the disjointness (str_lt,
     src_far). The copy lemmas are in lk_copy.v.
   strcpy_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_strcpy_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_scan lk_swar lk_copy.
Open Scope N.

Theorem strcpy_nwc: forall s2 s1, lk_strcpy_amd64 s1 = lk_strcpy_amd64 s2.
Proof. reflexivity. Qed.

Theorem strcpy_welltyped: welltyped_prog x64typctx lk_strcpy_amd64.
Proof. exact welltyped. Qed.

Theorem strcpy_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_strcpy_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* dest[0, K] holds src[0, K] (the string and its NUL); every other byte is unchanged *)
Definition strcpy_post (m mem':memory) d s K := memi mem' m d s (K+1).

Definition strcpy_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81ec5474 => true
  | _ => false
  end | _ => false end.

Definition strcpy_invs (m d s K rsp:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0xffffffff81ec5460 => Some (st V_MEM64 = m /\ st R_RDI = d /\ st R_RSI = s /\ st R_RSP = rsp)
  | 0xffffffff81ec5465 => Some (st R_RAX = d /\ st R_RSI = s /\ st R_RSP = rsp /\
       exists i, i <= K /\ st R_RDX = i /\ memi (st V_MEM64) m d s i)
  | 0xffffffff81ec5474 => Some (st R_RAX = d /\ st R_RSP = rsp /\ strcpy_post m (st V_MEM64) d s K)
  | _ => None
  end | _ => None end.

Theorem strcpy_correct_lift:
  forall st t st' x' m d s K rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81ec5460,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (D: st R_RDI = d) (S: st R_RSI = s) (RSP: st R_RSP = rsp)
         (SL: all_before m s K (fun b => b <> 0)) (SK: m Ⓑ[s + K] = 0)
         (NO: ~ overlap 64 d (K+1) s (K+1)),
  satisfies_all lk_strcpy_amd64 (strcpy_invs m d s K rsp) strcpy_exit ((x',st')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 SL SK NO. rename t1 into t.
  assert (KL: K < 2^64 - 1).
    pose proof (str_lt m s K SL SK). pose proof (src_far d s (K+1) 0 NO ltac:(lia)).
    pose proof (msub_lt (s+0) d). lia.
  destruct_inv 64 PRE.

  { destruct PRE as [MEM [D [S RSP]]].
    repeat x64_step; scan_subst.
    scan_refl. exists 0. split. lia. split. reflexivity. apply memi_0. reflexivity. }
  { destruct PRE as [AX [S [RSP [i [IK [DX MI]]]]]].
    repeat x64_step; scan_subst; scan_bc;
      rewrite (src_read _ m d s (K+1) i i MI) in * by (assumption || lia).
      assert (IK': i = K). destruct (N.eq_dec i K). assumption. exfalso. apply (SL i). lia. assumption.
        subst i. split. reflexivity. split. reflexivity. apply cp_byte. assumption. lia. reflexivity.
      assert (i < K). destruct (N.eq_dec i K). subst. contradiction. lia.
        scan_refl. exists (i+1). split. lia. split. rewrite N.add_comm. apply N.mod_small. lia.
        apply cp_byte. assumption. lia. reflexivity. }
Qed.

Theorem strcpy_correct:
  forall prog (SUB: lk_strcpy_amd64 ⊆2 prog)
         st t st' x' m d s K rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81ec5460,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (D: st R_RDI = d) (S: st R_RSI = s) (RSP: st R_RSP = rsp)
         (SL: all_before m s K (fun b => b <> 0)) (SK: m Ⓑ[s + K] = 0)
         (NO: ~ overlap 64 d (K+1) s (K+1)),
  satisfies_all prog (strcpy_invs m d s K rsp) strcpy_exit ((x',st')::t).
Proof. intros. lift_to_prog lk_strcpy_amd64 strcpy_invs strcpy_correct_lift. Qed.
