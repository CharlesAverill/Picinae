(* ucs2_strsize -- Size in bytes of a UCS-2 string
   (Linux 6.18.67, lib/ucs2_string.c, x86_64)

   SEMANTICS
   ---------
   Size in bytes of a UCS-2 string. ucs2_strsize(s, maxlength) = ucs2_strnlen(s, maxlength /
   2) * sizeof(ucs2_char_t), inlined.

   SPECIFICATION (see ../POSTCONDITIONS.md, "ucs2_strsize")
   --------------------------------------------------
   ucs2_strsize_post at each RET: RAX = 2l for some l <= maxlength / 2 such that the units
   s[0, l) are nonzero and l = maxlength / 2 or s[l] = 0. Unit i is the 16-bit little-endian
   word at address s + 2i (mod 2^64).

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol ucs2_strsize at 0xffffffff81674ec0 (38 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_ucs2_strsize_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: RDI = s, RSI = maxlength, RSP = rsp, memory m. No preconditions. Output:
   ucs2_strsize_post m s maxlength RAX and RSP = rsp at the RETs 0xffffffff81674ee0, ...4ee4
   and ...4ee5. Memory and the callee-saved registers are unchanged.
   Proof:
     invariant at the unit test 0xffffffff81674ed5 (RAX = maxlength / 2, RDX = k < maxlength
     / 2, units s[0, k) nonzero); the doubling RDX + RDX does not wrap since k < 2^63.
   ucs2_strsize_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_ucs2_strsize_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_scan.
Open Scope N.

Theorem ucs2_strsize_nwc: forall s2 s1, lk_ucs2_strsize_amd64 s1 = lk_ucs2_strsize_amd64 s2.
Proof. reflexivity. Qed.

Theorem ucs2_strsize_welltyped: welltyped_prog x64typctx lk_ucs2_strsize_amd64.
Proof. exact welltyped. Qed.

Theorem ucs2_strsize_preserves_memory:
  forall_endstates lk_ucs2_strsize_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem ucs2_strsize_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_ucs2_strsize_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* ucs2_strsize(s, maxlength) = 2 * ucs2_strnlen(s, maxlength / 2) *)
Definition ucs2_strsize_post (m:memory) s n (rax:N) :=
  exists l, rax = 2*l /\ l <= n/2 /\ (forall i, i < l -> m Ⓦ[s + 2*i] <> 0) /\ (l = n/2 \/ m Ⓦ[s + 2*l] = 0).

Definition ucs2_strsize_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81674ee0 | 0xffffffff81674ee4 | 0xffffffff81674ee5 => true
  | _ => false
  end | _ => false end.

Definition ucs2_strsize_invs (m s n rsp:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0xffffffff81674ec0 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSI = n /\ st R_RSP = rsp)
  | 0xffffffff81674ed5 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RAX = n/2 /\ st R_RSP = rsp /\ n < 2^64 /\
       exists k, k < n/2 /\ st R_RDX = k /\ forall i, i < k -> m Ⓦ[s + 2*i] <> 0)
  | 0xffffffff81674ee0 | 0xffffffff81674ee4 | 0xffffffff81674ee5 => Some (ucs2_strsize_post m s n (st R_RAX) /\ st R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem ucs2_strsize_correct_lift:
  forall st t st' x' m s n rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81674ec0,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (N: st R_RSI = n) (RSP: st R_RSP = rsp),
  satisfies_all lk_ucs2_strsize_amd64 (ucs2_strsize_invs m s n rsp) ucs2_strsize_exit ((x',st')::t).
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
    repeat x64_step; scan_subst; scan_bc; rewrite N.shiftr_div_pow2 in *; change (2^1) with 2 in *.
      split; [|reflexivity]. exists 0. split. rewrite BC; reflexivity. split. lia. split. intros; lia. left; symmetry; assumption.
      scan_refl. exists 0. split. lia. split. reflexivity. intros. lia. }
  { destruct PRE as [MEM [S [AX [RSP [NL [k [KN [DX NZ]]]]]]]].
    repeat x64_step; scan_subst; scan_bc; rewrite ?(N.mul_comm k 2) in *.
      split; [|reflexivity]. exists k. split. rewrite N.mod_small. lia. assert (k < 2^63) by (apply (N.lt_le_trans _ (n/2)); [assumption|apply N.Div0.div_le_upper_bound; lia]). lia. split. lia. split. assumption. right. assumption.
      assert (K1: k + 1 = (n/2)). rewrite scan_msub1 in BC0 by lia. lia.
        split; [|reflexivity]. exists (n/2). split. rewrite N.mod_small. lia. assert (2*(n/2) <= n) by apply N.Div0.mul_div_le. lia. split. lia. split; [|left; reflexivity].
        intros i I. destruct (N.lt_ge_cases i k). apply NZ; assumption. replace i with k by lia. assumption.
      assert (K1: k + 1 <> (n/2)). intro E. apply BC0. rewrite scan_msub1 by lia. lia.
        scan_refl. exists (k+1). rewrite N.add_comm, N.mod_small by lia. split. lia. split. reflexivity.
        intros i I. destruct (N.lt_ge_cases i k). apply NZ; assumption. replace i with k by lia. assumption. }
Qed.

Theorem ucs2_strsize_correct:
  forall prog (SUB: lk_ucs2_strsize_amd64 ⊆2 prog)
         st t st' x' m s n rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81674ec0,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (N: st R_RSI = n) (RSP: st R_RSP = rsp),
  satisfies_all prog (ucs2_strsize_invs m s n rsp) ucs2_strsize_exit ((x',st')::t).
Proof. intros. lift_to_prog lk_ucs2_strsize_amd64 ucs2_strsize_invs ucs2_strsize_correct_lift. Qed.
