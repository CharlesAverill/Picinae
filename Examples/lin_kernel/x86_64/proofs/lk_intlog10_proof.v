(* intlog10 -- intlog10(v) = (intlog2(v) * 646456993) >> 31, 646456993 being log10(2) * 2^31; the call to intlog2 is composed with intlog2's own proof (lk_intlog2_proof
   (Linux 6.18.67, lib/math/int_log.c:111, x86_64)

   SEMANTICS
   ---------
   intlog10(v) = (intlog2(v) * 646456993) >> 31, 646456993 being log10(2) * 2^31; the call
   to intlog2 is composed with intlog2's own proof (lk_intlog2_proof.v) through call_leaf_ni
   (lk_compose.v)

   SPECIFICATION (see ../POSTCONDITIONS.md, "intlog10")
   ----------------------------------------------
   For v <> 0 returns il10_result m v = (il2_result m v * 646456993) >> 31 in rax, with rsp
   restored; the contract is for il10_code, the union of the intlog10 and intlog2 lifts

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol intlog10 at 0xffffffff81627620 (30 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_intlog10_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   edi = value; result in eax. Precondition: v <> 0 and the return-address slot rsp-8 does
   not overlap intlog2's 512-byte logtable
   Proof:
     entry; at the CALL; caller's RET. At the CALL, call_leaf_ni transports intlog2's
     contract and continues from intlog2's RET
   il10_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_intlog10_amd64 lk_intlog2_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List FunctionalExtensionality.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_compose lk_intlog2_proof.
Open Scope N.


(* intlog10 calls intlog2: the contract is stated for the union of the two lifted programs. *)
Definition il10_code := updateall2 lk_intlog10_amd64 lk_intlog2_amd64.

Lemma il10_disj: forall s a, lk_intlog10_amd64 s a <> None -> lk_intlog2_amd64 s a = None.
Proof.
  intros s a H. destruct (lk_intlog10_amd64 s a) eqn:L; [|contradiction]. clear H. revert L.
  unfold lk_intlog10_amd64.
  repeat first [ discriminate | match goal with |- context [match ?n with _ => _ end] => destruct n end ];
  intros; reflexivity.
Qed.

Lemma il10_caller_sub: prog_subset lk_intlog10_amd64 il10_code.
Proof. apply cb_subset, il10_disj. Qed.

Lemma il10_callee_sub: prog_subset lk_intlog2_amd64 il10_code.
Proof. apply prog_subset_updateall2. Qed.

Theorem il10_nwc: forall s2 s1, il10_code s1 = il10_code s2.
Proof. reflexivity. Qed.

Theorem il10_welltyped: welltyped_prog x64typctx il10_code.
Proof. apply cb_welltyped; [exact lk_intlog10_amd64.welltyped | exact il2_welltyped]. Qed.

Theorem il10_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates il10_code (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* log = intlog2(value); return (log * 646456993) >> 31  (646456993 = log10(2) * 2^31) *)
Definition il10_result (m:memory) v := (il2_result m v * 646456993) >> 31.

Lemma il2_result_frame: forall (m m':memory) v,
  (forall k, k < 256 -> m' Ⓦ[il2_T + 2*k] = m Ⓦ[il2_T + 2*k]) -> il2_result m' v = il2_result m v.
Proof.
  intros m m' v H. unfold il2_result, il2_interp, il2_lt.
  rewrite !H by (try unfold il2_e; apply N.mod_lt; discriminate). reflexivity.
Qed.

Definition il10_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81627636 => true
  | _ => false
  end | _ => false end.

Definition il10_invs (m v rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81627620 => Some (s V_MEM64 = m /\ s R_RDI mod 2^32 = v /\ s R_RSP = rsp)
  | 0xffffffff81627624 => Some (s V_MEM64 = m /\ s R_RDI mod 2^32 = v /\ s R_RSP = rsp)
  | 0xffffffff81627636 => Some (s R_RAX = il10_result m v /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem il10_correct_lift:
  forall s t s' x' m v rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81627620,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (RDI: s R_RDI mod 2^32 = v) (RSP: s R_RSP = rsp)
         (NZ: v <> 0) (NOV: ~ overlap 64 (rsp ⊖ 8) 8 il2_T 512),
  satisfies_all il10_code (il10_invs m v rsp) il10_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply il10_welltyped. intro MDL1.
  clear - PRE MDL1 NZ NOV. rename t1 into t.
  destruct_inv 64 PRE.
  { destruct PRE as [MEM [RDI RSP]].
    repeat x64_step.
    - apply NZ. rewrite <- RDI. apply N.eqb_eq. assumption.
    - repeat split; assumption. }
  { destruct PRE as [MEM [RDI RSP]].
    assert (RB: rsp < 2^64) by (rewrite <- RSP; apply (MDL1 R_RSP 64); reflexivity).
    x64_step.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s3 := S) end.
    apply (models_after_steps _ _ _ _ _ s3 nil _ s1 _ MDL1 il10_welltyped). intro MDL3.
    assert (S3M: s3 V_MEM64 = m [Ⓠ rsp ⊖ 8 := 0xffffffff81627629]) by reflexivity.
    assert (S3R: s3 R_RSP = rsp ⊖ 8) by reflexivity.
    eapply (call_leaf_ni il10_code lk_intlog2_amd64 _ _ (il2_invs (s3 V_MEM64) v (s3 R_RSP)) il2_exit).
    - exact il10_callee_sub.
    - intros a st t' EXIT NOCODE. unfold il2_invs. unfold lk_intlog2_amd64 in NOCODE.
      repeat first
      [ reflexivity | discriminate EXIT | discriminate NOCODE
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    - intros t' [x'' s''] START. eapply il2_correct.
      intros ? ? ? E; exact E. exact START. exact MDL3. reflexivity. exact RDI. reflexivity. exact NZ.
    - intros a st t' NC. unfold il10_invs, il10_exit. unfold lk_intlog2_amd64 in NC.
      repeat first
      [ split | reflexivity | (exfalso; apply NC; reflexivity)
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    - intros [[a|i] st] t'; reflexivity.
    - intros [[a|i] st] t'; reflexivity.
    - intros a st t' X. unfold il2_exit in X. addr_cases X; discriminate.
    - split; reflexivity.
    - intros. split; reflexivity.
    - intros a' s' t2 ENTRY' UT PRE.
      unfold get_postcondition in PRE.
      destruct (il2_exit _) eqn:EX; [|destruct PRE].
      unfold il2_exit in EX. addr_cases EX.
      simpl in PRE. destruct PRE as [MEM' [RAX' RSP']].
      assert (RA: s3 V_MEM64 Ⓠ[s3 R_RSP] = 0xffffffff81627629)
        by (rewrite S3M, S3R, getmem_setmem by lia; reflexivity).
      x64_step. rewrite RA. repeat x64_step.
      assert (FR: il2_result (s3 V_MEM64) v = il2_result m v).
      { apply il2_result_frame. intros k K. rewrite S3M. apply getmem_noverlap.
        intros [i [j [I [J E]]]]. apply NOV. exists j, (2*k + i). split. lia. split. lia.
        rewrite <- E. f_equal. lia. }
      assert (LT: il2_result m v < 2^32) by (unfold il2_result; apply N.mod_lt; discriminate).
      rewrite FR, (N.mod_small (il2_result m v)) by exact LT.
      rewrite scast_32_64_small by reflexivity.
      split.
      + unfold il10_result. f_equal. apply N.mod_small. change (2^32) with 4294967296 in LT. change (2^64) with 18446744073709551616. lia.
      + rewrite S3R. clear - RB. mlia. }
Qed.

Theorem il10_correct:
  forall prog (SUB: il10_code ⊆2 prog)
         s t s' x' m v rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81627620,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (RDI: s R_RDI mod 2^32 = v) (RSP: s R_RSP = rsp)
         (NZ: v <> 0) (NOV: ~ overlap 64 (rsp ⊖ 8) 8 il2_T 512),
  satisfies_all prog (il10_invs m v rsp) il10_exit ((x',s')::t).
Proof. intros. lift_to_prog il10_code il10_invs il10_correct_lift. Qed.
