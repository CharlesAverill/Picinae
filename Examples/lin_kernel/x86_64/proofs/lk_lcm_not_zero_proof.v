(* lcm_not_zero -- lcm_not_zero(a, b): l = lcm(a, b) (inlined); returns l if nonzero, else b ? b : a
   (Linux 6.18.67, lib/math/lcm.c:19, x86_64)

   SEMANTICS
   ---------
   lcm_not_zero(a, b): l = lcm(a, b) (inlined); returns l if nonzero, else b ? b : a. The
   call to gcd is composed with gcd's own proof (lk_gcd_proof.v) through call_leaf_ni and
   satisfies_all_frame (lk_compose.v)

   SPECIFICATION (see ../POSTCONDITIONS.md, "lcm_not_zero")
   --------------------------------------------------
   Returns lnz_result a b in rax; rsp, rbx and r12 are restored. The contract is for
   lnz_code, the union of the lcm_not_zero and gcd lifts

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol lcm_not_zero at 0xffffffff81627580 (64 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_lcm_not_zero_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   rdi = a, rsi = b; result in rax. No precondition
   Proof:
     entry; at the CALL (a, b nonzero, r12 and rbx saved at rsp-8 and rsp-16); exits at both
     RETs
   lnz_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_lcm_not_zero_amd64 lk_gcd_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List FunctionalExtensionality.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_compose lk_gcd_proof.
Open Scope N.


(* lcm calls gcd: the contract is stated for the union of the two lifted programs. *)
Definition lnz_code := updateall2 lk_lcm_not_zero_amd64 lk_gcd_amd64.

Lemma lnz_disj: forall s a, lk_lcm_not_zero_amd64 s a <> None -> lk_gcd_amd64 s a = None.
Proof.
  intros s a H. destruct (lk_lcm_not_zero_amd64 s a) eqn:L; [|contradiction]. clear H. revert L.
  unfold lk_lcm_not_zero_amd64.
  repeat first [ discriminate | match goal with |- context [match ?n with _ => _ end] => destruct n end ];
  intros; reflexivity.
Qed.

Lemma lnz_callee_sub: prog_subset lk_gcd_amd64 lnz_code.
Proof. apply prog_subset_updateall2. Qed.

Theorem lnz_nwc: forall s2 s1, lnz_code s1 = lnz_code s2.
Proof. reflexivity. Qed.

Theorem lnz_welltyped: welltyped_prog x64typctx lnz_code.
Proof. apply cb_welltyped; [exact lk_lcm_not_zero_amd64.welltyped | exact gcd_welltyped]. Qed.

(* RBX and R12 are saved and restored; lnz_invs states that at the exits. *)
Theorem lnz_preserves_callee_saved:
  forall v, In v [R_RBP; R_R13; R_R14; R_R15] ->
  forall_endstates lnz_code (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* lcm(a, b) = a && b ? (a / gcd(a, b)) * b : 0, in unsigned long arithmetic *)
Definition lcm_result a b := if (a =? 0) || (b =? 0) then 0 else ((a / N.gcd a b) * b) mod 2^64.

(* lcm_not_zero(a, b): l = lcm(a, b); return l ? l : (b ? b : a) *)
Definition lnz_result a b := let l := lcm_result a b in if l =? 0 then (if b =? 0 then a else b) else l.

Definition lnz_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff816275b1 | 0xffffffff816275bf => true
  | _ => false
  end | _ => false end.

Definition lnz_invs (a b rsp rbx r12:N) (t:trace) :=
  match t with (Addr x,s)::_ => match x with
  | 0xffffffff81627580 => Some (s R_RDI = a /\ s R_RSI = b /\ s R_RSP = rsp /\ s R_RBX = rbx /\ s R_R12 = r12)
  | 0xffffffff81627593 => Some (s R_RDI = a /\ s R_RSI = b /\ a <> 0 /\ b <> 0 /\ rsp < 2^64 /\ s R_RSP = rsp ⊖ 16 /\
                                s R_RBX = b /\ s R_R12 = a /\
                                s V_MEM64 Ⓠ[rsp ⊖ 8] = r12 /\ s V_MEM64 Ⓠ[rsp ⊖ 16] = rbx)
  | 0xffffffff816275b1 | 0xffffffff816275bf =>
      Some (s R_RAX = lnz_result a b /\ s R_RSP = rsp /\ s R_RBX = rbx /\ s R_R12 = r12)
  | _ => None
  end | _ => None end.

Theorem lnz_correct_lift:
  forall s t s' x' a b rsp rbx r12
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81627580,s))
         (MDL: models x64typctx s)
         (RDI: s R_RDI = a) (RSI: s R_RSI = b) (RSP: s R_RSP = rsp) (RBX: s R_RBX = rbx) (R12: s R_R12 = r12),
  satisfies_all lnz_code (lnz_invs a b rsp rbx r12) lnz_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply lnz_welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  { destruct PRE as [RDI [RSI [RSP [RBX R12]]]].
    assert (RB: rsp < 2^64) by (rewrite <- RSP; apply (MDL1 R_RSP 64); reflexivity).
    repeat x64_step.
    all: try match goal with H: false = true |- _ => discriminate H end.
    all: try (unfold lnz_result, lcm_result;
              repeat match goal with BC: (?x =? 0) = _ |- context [?x =? 0] => rewrite BC end;
              repeat split; first [reflexivity | assumption]).
    repeat split; try reflexivity; try assumption; apply N.eqb_neq; assumption. }
  { destruct PRE as [RDI [RSI [AZ [BZ [RB [RSP [RBX [R12 [M8 M16]]]]]]]]].
    x64_step.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s3 := S) end.
    apply (models_after_steps _ _ _ _ _ s3 nil _ s1 _ MDL1 lnz_welltyped). intro MDL3.
    assert (S3M: s3 V_MEM64 = s1 V_MEM64 [Ⓠ rsp ⊖ 24 := 0xffffffff81627598]) by reflexivity.
    assert (S3R: s3 R_RSP = rsp ⊖ 24) by reflexivity.
    eapply (call_leaf_ni lnz_code lk_gcd_amd64 _ _
              (frame_invs [V_MEM64; R_RBX; R_R12] s3 (gcd_invs a b (s3 R_RSP))) gcd_exit).
    - exact lnz_callee_sub.
    - intros x st t' EXIT NOCODE. unfold frame_invs.
      assert (G: gcd_invs a b (s3 R_RSP) ((Addr x,st)::t') = None).
      { unfold gcd_invs. unfold lk_gcd_amd64 in NOCODE.
        repeat first
        [ reflexivity | discriminate EXIT | discriminate NOCODE
        | match goal with |- context [match ?n with _ => _ end] => destruct n end ]. }
      rewrite G. reflexivity.
    - apply satisfies_all_frame.
      + intros v IN. repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
      + intros t' [x'' s''] START. eapply gcd_correct_lift. exact START. exact MDL3.
        exact RDI. exact RSI. reflexivity.
    - intros x st t' NC. unfold lnz_invs, lnz_exit. unfold lk_gcd_amd64 in NC.
      repeat first
      [ split | reflexivity | (exfalso; apply NC; reflexivity)
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    - intros [[x|i] st] t'; reflexivity.
    - intros [[x|i] st] t'; reflexivity.
    - intros x st t' X. unfold gcd_exit in X. addr_cases X; discriminate.
    - split; reflexivity.
    - intros. split; reflexivity.
    - intros a' s' t2 ENTRY' UT PRE.
      unfold get_postcondition in PRE.
      destruct (gcd_exit _) eqn:EX; [|destruct PRE].
      unfold gcd_exit in EX. addr_cases EX.
      all: simpl in PRE; destruct PRE as [[RAX' RSP'] FR].
      all: pose proof (FR V_MEM64 (or_introl eq_refl)) as MEM'; pose proof (FR R_RBX (or_intror (or_introl eq_refl))) as RBX';
           pose proof (FR R_R12 (or_intror (or_intror (or_introl eq_refl)))) as R12'; clear FR.
      all: assert (RA: s3 V_MEM64 Ⓠ[s3 R_RSP] = 0xffffffff81627598)
             by (rewrite S3M, S3R, getmem_setmem by lia; reflexivity).
      all: x64_step; rewrite ?RA; repeat x64_step.
      all: assert (S3R12: s3 R_R12 = a) by (unfold s3; rewrite !update_frame by discriminate; exact R12).
      all: assert (S3RBX: s3 R_RBX = b) by (unfold s3; rewrite !update_frame by discriminate; exact RBX).
      all: rewrite ?S3R12, ?S3RBX, ?N.shiftl_0_l, ?N.mod_0_l, ?N.lor_0_l in * by discriminate.
      all: split; [unfold lnz_result, lcm_result; rewrite (proj2 (N.eqb_neq a 0) AZ), (proj2 (N.eqb_neq b 0) BZ); cbn [orb];
                   change ((a / N.gcd a b * b) mod 2 ^ 64) with (a / N.gcd a b ⊗ b);
                   repeat match goal with BC: (?x =? 0) = _ |- context [?x =? 0] => rewrite BC end;
                   rewrite ?(proj2 (N.eqb_neq b 0) BZ); reflexivity|].
      all: rewrite S3R; split; [clear - RB; mlia|].
      all: assert (A8: (8 + (rsp ⊖ 24)) mod 2^64 = rsp ⊖ 16) by (clear - RB; mlia).
      all: assert (A16: (16 + (rsp ⊖ 24)) mod 2^64 = rsp ⊖ 8) by (clear - RB; mlia).
      all: rewrite <- (getmem_mod_l _ _ _ _ (8 + _)), <- (getmem_mod_l _ _ _ _ (16 + _)), A8, A16, S3M.
      all: rewrite !getmem_noverlap by (intros [i [j [I [J E]]]]; clear - I J E RB; mlia).
      all: split; assumption. }
Qed.

Theorem lnz_correct:
  forall prog (SUB: lnz_code ⊆2 prog)
         s t s' x' a b rsp rbx r12
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81627580,s))
         (MDL: models x64typctx s)
         (RDI: s R_RDI = a) (RSI: s R_RSI = b) (RSP: s R_RSP = rsp) (RBX: s R_RBX = rbx) (R12: s R_R12 = r12),
  satisfies_all prog (lnz_invs a b rsp rbx r12) lnz_exit ((x',s')::t).
Proof. intros. lift_to_prog lnz_code lnz_invs lnz_correct_lift. Qed.
