(* ucs2_strlen -- Length of a UCS-2 string
   (Linux 6.18.67, lib/ucs2_string.c, x86_64)

   SEMANTICS
   ---------
   Length of a UCS-2 string. ucs2_strlen(s) is ucs2_strnlen(s, ~0UL), inlined: it counts the
   16-bit units of s before the first 0 unit, but at most 2^64 - 1.

   SPECIFICATION (see ../POSTCONDITIONS.md, "ucs2_strlen")
   -------------------------------------------------
   ucs2_strlen_post at the RET: RAX <= 2^64 - 1, the units s[0, RAX) are nonzero, and RAX =
   2^64 - 1 or s[RAX] = 0. Unit i is the 16-bit little-endian word at address s + 2i (mod
   2^64).

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol ucs2_strlen at 0xffffffff81674ea0 (20 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_ucs2_strlen_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: RDI = s, RSP = rsp, memory m. No preconditions. Output: ucs2_strlen_post m s RAX
   and RSP = rsp at the RET 0xffffffff81674eb3. Memory and the callee-saved registers are
   unchanged.
   Proof:
     invariant at the unit test 0xffffffff81674ea2 (RAX = k < 2^64 - 1, units s[0, k)
     nonzero). The compiled bound test RAX + 1 = -1 appears after simplification as (2 +
     RAX) mod 2^64 = 0, which holds exactly at RAX = 2^64 - 2 (ucs2_wrap).
   ucs2_strlen_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_ucs2_strlen_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_scan.
Open Scope N.

Theorem ucs2_strlen_nwc: forall s2 s1, lk_ucs2_strlen_amd64 s1 = lk_ucs2_strlen_amd64 s2.
Proof. reflexivity. Qed.

Theorem ucs2_strlen_welltyped: welltyped_prog x64typctx lk_ucs2_strlen_amd64.
Proof. exact welltyped. Qed.

Theorem ucs2_strlen_preserves_memory:
  forall_endstates lk_ucs2_strlen_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem ucs2_strlen_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_ucs2_strlen_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* ucs2_strlen is ucs2_strnlen(s, ~0UL) inlined *)
Definition ucs2_strlen_post (m:memory) s (rax:N) :=
  rax <= 2^64-1 /\ (forall i, i < rax -> m Ⓦ[s + 2*i] <> 0) /\ (rax = 2^64-1 \/ m Ⓦ[s + 2*rax] = 0).

Definition ucs2_strlen_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81674eb3 => true
  | _ => false
  end | _ => false end.

Definition ucs2_strlen_invs (m s rsp:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0xffffffff81674ea0 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSP = rsp)
  | 0xffffffff81674ea2 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSP = rsp /\
       exists k, k < 2^64-1 /\ st R_RAX = k /\ forall i, i < k -> m Ⓦ[s + 2*i] <> 0)
  | 0xffffffff81674eb3 => Some (ucs2_strlen_post m s (st R_RAX) /\ st R_RSP = rsp)
  | _ => None
  end | _ => None end.

Lemma ucs2_wrap: forall k, k < 2^64-1 -> ((2 + k) mod 2^64 = 0 <-> k = 2^64-2).
Proof.
  intros k K. destruct (N.lt_ge_cases (2+k) (2^64)).
    rewrite N.mod_small by assumption. lia.
    replace (2+k) with (2^64) by lia. rewrite N.Div0.mod_same. lia.
Qed.

Theorem ucs2_strlen_correct_lift:
  forall st t st' x' m s rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81674ea0,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (RSP: st R_RSP = rsp),
  satisfies_all lk_ucs2_strlen_amd64 (ucs2_strlen_invs m s rsp) ucs2_strlen_exit ((x',st')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 . rename t1 into t.
  destruct_inv 64 PRE.

  { destruct PRE as [MEM [S RSP]].
    repeat x64_step; scan_subst; scan_bc.
    scan_refl. exists 0. split. reflexivity. split. reflexivity. intros. lia. }
  { destruct PRE as [MEM [S [RSP [k [KL [AX NZ]]]]]].
    repeat x64_step; scan_subst; scan_bc; rewrite ?(N.mul_comm k 2) in *.
      split; [|reflexivity]. split. lia. split. assumption. right. assumption.
      apply ucs2_wrap in BC0; [|assumption]. subst k.
        split; [|reflexivity]. split. reflexivity. split; [|left; reflexivity].
        intros i I. change ((1 + (2^64-2)) mod 2^64) with (2^64-1) in I.
        destruct (N.lt_ge_cases i (2^64-2)). apply NZ; assumption. replace i with (2^64-2) by lia. assumption.
      assert (K: k <> 2^64-2) by (intro E; apply BC0, ucs2_wrap; assumption).
        scan_refl. exists (k+1). rewrite N.add_comm, N.mod_small by lia. split. lia. split. reflexivity.
        intros i I. destruct (N.lt_ge_cases i k). apply NZ; assumption. replace i with k by lia. assumption. }
Qed.

Theorem ucs2_strlen_correct:
  forall prog (SUB: lk_ucs2_strlen_amd64 ⊆2 prog)
         st t st' x' m s rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81674ea0,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (RSP: st R_RSP = rsp),
  satisfies_all prog (ucs2_strlen_invs m s rsp) ucs2_strlen_exit ((x',st')::t).
Proof. intros. lift_to_prog lk_ucs2_strlen_amd64 ucs2_strlen_invs ucs2_strlen_correct_lift. Qed.
