(* skip_spaces -- Skip leading white space
   (Linux 6.18.67, lib/string_helpers.c, x86_64)

   SEMANTICS
   ---------
   Skip leading white space. skip_spaces(str) returns a pointer to the first byte of str for
   which isspace() is false.

   SPECIFICATION (see ../POSTCONDITIONS.md, "skip_spaces")
   -------------------------------------------------
   skip_spaces_post at the RET: RAX = s ⊕ k where s[0, k) are white space and s[k] is not.
   White space is is_space: bytes 9..13, 32 and 160 (the _S class of lib/ctype.c). A NUL is
   not white space, so the scan always stops at the end of the string.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol skip_spaces at 0xffffffff81625770 (33 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_skip_spaces_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: RDI = s, RSP = rsp, memory m. Precondition ctype_s: bit 0x20 (_S) of the _ctype
   table entry for b (table at 0xffffffff82188620) is set exactly when is_space b, as in the
   6.18.67 table. Output: skip_spaces_post m s RAX and RSP = rsp at the RET
   0xffffffff81625790. Memory and the callee-saved registers are unchanged.
   Proof:
     invariant at the loop 0xffffffff8162577f (RAX = s ⊕ k, s[0, k] white space). The table
     address appears as b - 0x7de779e0 (mod 2^64) = 0xffffffff82188620 + b (ct_addr).
   skip_spaces_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_skip_spaces_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_scan lk_swar lk_copy.
Open Scope N.

Theorem skip_spaces_nwc: forall s2 s1, lk_skip_spaces_amd64 s1 = lk_skip_spaces_amd64 s2.
Proof. reflexivity. Qed.

Theorem skip_spaces_welltyped: welltyped_prog x64typctx lk_skip_spaces_amd64.
Proof. exact welltyped. Qed.

Theorem skip_spaces_preserves_memory:
  forall_endstates lk_skip_spaces_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem skip_spaces_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_skip_spaces_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition is_space (b:N) := ((9 <=? b) && (b <=? 13)) || (b =? 32) || (b =? 160).
Definition ctype_tab := 0xffffffff82188620.
(* the _S bit (0x20) of _ctype[b] marks exactly the white-space bytes (lib/ctype.c) *)
Definition ctype_s (m:memory) := forall b, b < 256 -> (N.land (m Ⓑ[ctype_tab + b]) 32 =? 0) = negb (is_space b).

Definition skip_spaces_post (m:memory) s (rax:N) :=
  exists k, rax = s ⊕ k /\ all_before m s k (fun b => is_space b = true) /\ is_space (m Ⓑ[s + k]) = false.

Definition skip_spaces_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81625790 => true
  | _ => false
  end | _ => false end.

Definition skip_spaces_invs (m s rsp:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0xffffffff81625770 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSP = rsp)
  | 0xffffffff8162577f => Some (st V_MEM64 = m /\ st R_RSP = rsp /\
       exists k, st R_RAX = s ⊕ k /\ all_before m s (k+1) (fun b => is_space b = true))
  | 0xffffffff81625790 => Some (skip_spaces_post m s (st R_RAX) /\ st R_RSP = rsp)
  | _ => None
  end | _ => None end.

Lemma ct_addr: forall (m:memory) b, m Ⓑ[msub 64 b 2112322016] = m Ⓑ[ctype_tab + b].
Proof.
  intros. unfold msub. rewrite getmem_mod_l. change (2112322016 mod 2^64) with 2112322016.
  f_equal. unfold ctype_tab. lia.
Qed.

Lemma sp_false: forall (m:memory) a, ctype_s m -> N.land (m Ⓑ[ctype_tab + m Ⓑ[a]]) 32 = 0 -> is_space (m Ⓑ[a]) = false.
Proof.
  intros m a CT Z. pose proof (CT (m Ⓑ[a]) (getmem_bound _ _ 1 _ _)) as H. rewrite Z in H.
  destruct (is_space _). discriminate. reflexivity.
Qed.

Lemma sp_true: forall (m:memory) a, ctype_s m -> N.land (m Ⓑ[ctype_tab + m Ⓑ[a]]) 32 <> 0 -> is_space (m Ⓑ[a]) = true.
Proof.
  intros m a CT Z. pose proof (CT (m Ⓑ[a]) (getmem_bound _ _ 1 _ _)) as H. apply N.eqb_neq in Z. rewrite Z in H.
  destruct (is_space _). reflexivity. discriminate.
Qed.

Theorem skip_spaces_correct_lift:
  forall st t st' x' m s rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81625770,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (RSP: st R_RSP = rsp) (CT: ctype_s m),
  satisfies_all lk_skip_spaces_amd64 (skip_spaces_invs m s rsp) skip_spaces_exit ((x',st')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 CT. rename t1 into t.
  destruct_inv 64 PRE.

  { destruct PRE as [MEM [S RSP]].
    assert (SL: s < 2^64) by (rewrite <- S; apply (MDL1 R_RDI 64), eq_refl).
    repeat x64_step; scan_subst; scan_bc; rewrite ?ct_addr in *.
      split; [|reflexivity]. exists 0. rewrite N.add_0_r. split. rewrite N.mod_small; trivial.
        split. apply all_before_0. apply sp_false; assumption.
      scan_refl. exists 0. split. rewrite N.add_0_r, N.mod_small; trivial.
        intros i I. replace i with 0 by lia. rewrite N.add_0_r. apply sp_true; assumption. }
  { destruct PRE as [MEM [RSP [k [AX AB]]]].
    repeat x64_step; scan_subst; scan_bc; rewrite ?ct_addr in *.
      split; [|reflexivity]. exists (k+1). split. scan_next. split. assumption. apply sp_false; assumption.
      scan_refl. exists (k+1). split. scan_next. apply all_before_S. assumption. apply sp_true; assumption. }
Qed.

Theorem skip_spaces_correct:
  forall prog (SUB: lk_skip_spaces_amd64 ⊆2 prog)
         st t st' x' m s rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81625770,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (RSP: st R_RSP = rsp) (CT: ctype_s m),
  satisfies_all prog (skip_spaces_invs m s rsp) skip_spaces_exit ((x',st')::t).
Proof. intros. lift_to_prog lk_skip_spaces_amd64 skip_spaces_invs skip_spaces_correct_lift. Qed.
