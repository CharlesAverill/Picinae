(* find_next_clump8 -- Finds the next set bit r = find_next_bit(addr, size, offset)
   (Linux 6.18.67, lib/find_bit.c:247, x86_64)

   SEMANTICS
   ---------
   Finds the next set bit r = find_next_bit(addr, size, offset). If r = size, returns size.
   Otherwise stores the 8-bit clump (addr[r/64] >> (r & 56)) & 0xff, read with
   bitmap_get_value8 at round_down(r, 8), to *clump and returns round_down(r, 8).

   SPECIFICATION (see ../POSTCONDITIONS.md, "find_next_clump8")
   ------------------------------------------------------
   kernel-doc at include/linux/find.h:491: it returns the bit offset of the next set clump
   and copies the found clump to *clump; if no bits are set it returns size. Proved: exists
   r with fnb_post m addr size off r (the find_next_bit contract), and either r = size, RAX
   = size and only the return slot changes, or r < size, RAX = 8*(r/8) and *clump := fnc_val
   m addr r (8 bytes). Doc vs. code: the returned offset round_down(r, 8) can be below
   offset when offset is not a multiple of 8, and then the stored clump can include set bits
   below offset (source). Composed with the _find_next_bit proof through call_leaf_ni.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol find_next_clump8 at 0xffffffff81620c80 (63 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_find_next_clump8_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   RDI = clump, RSI = addr, RDX = size, RCX = offset; result in RAX; writes 8 bytes at
   clump. Pre: size + 64 <= 2^64, and the bitmap words below size do not overlap the return-
   address slot rsp-8.
   Proof:
     c80 entry; c8f the CALL to _find_next_bit (frame [V_MEM64; RDI; R9; R10] kept across
     the call by satisfies_all_frame); exits cba (found) and cbe (not found).
   fnc_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_find_next_clump8_amd64 lk__find_next_bit_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List FunctionalExtensionality.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_compose lk__find_next_bit_proof.
Open Scope N.


Definition fnc_code := updateall2 lk_find_next_clump8_amd64 lk__find_next_bit_amd64.

Lemma fnc_disj: forall s a, lk_find_next_clump8_amd64 s a <> None -> lk__find_next_bit_amd64 s a = None.
Proof.
  intros s a H. destruct (lk_find_next_clump8_amd64 s a) eqn:L; [|contradiction]. clear H. revert L.
  unfold lk_find_next_clump8_amd64.
  repeat first [ discriminate | match goal with |- context [match ?n with _ => _ end] => destruct n end ];
  intros; reflexivity.
Qed.

Lemma fnc_callee_sub: prog_subset lk__find_next_bit_amd64 fnc_code.
Proof. apply prog_subset_updateall2. Qed.

Theorem fnc_nwc: forall s2 s1, fnc_code s1 = fnc_code s2.
Proof. reflexivity. Qed.

Theorem fnc_welltyped: welltyped_prog x64typctx fnc_code.
Proof. apply cb_welltyped; [exact lk_find_next_clump8_amd64.welltyped | exact fnb_welltyped]. Qed.

Theorem fnc_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates fnc_code (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* r = find_next_bit(addr, size, offset); if r == size return size; otherwise
   *clump = bitmap_get_value8(addr, round_down(r, 8)) = (addr[r/64] >> (r & 56)) & 0xff
   and return round_down(r, 8). *)
Definition fnc_val (m:memory) addr r := (m Ⓠ[addr ⊕ 8*(r/64)] >> (r .& 56)) mod 2^8.

Lemma fnb_post_frame: forall (m m':memory) addr size start r,
  (forall i, i < size -> bit m' addr i = bit m addr i) ->
  fnb_post m' addr size start r -> fnb_post m addr size start r.
Proof.
  unfold fnb_post. intros m m' addr size start r H [P1 P2]. split. exact P1.
  intro SL. destruct (P2 SL) as [R [B C]]. split. exact R. split.
  - intro RL. rewrite <- H by exact RL. apply B, RL.
  - intros i I. rewrite <- H by lia. apply C, I.
Qed.

Lemma round8: forall r, r < 2^64 -> r .& 18446744073709551608 = 8 * (r / 8).
Proof.
  intros r R. apply N.bits_inj. intro i. rewrite N.land_spec.
  replace (8 * (r / 8)) with (N.shiftl (N.shiftr r 3) 3)
    by (rewrite N.shiftl_mul_pow2, N.shiftr_div_pow2; change (2^3) with 8; lia).
  change 18446744073709551608 with (N.shiftl (N.ones 61) 3).
  destruct (N.lt_ge_cases i 3).
  - rewrite !N.shiftl_spec_low by exact H. apply Bool.andb_false_r.
  - rewrite !N.shiftl_spec_high' by exact H. rewrite N.shiftr_spec'. replace (i - 3 + 3) with i by lia.
    destruct (N.lt_ge_cases (i - 3) 61).
    + rewrite N.ones_spec_low by exact H0. apply Bool.andb_true_r.
    + rewrite N.ones_spec_high by exact H0. rewrite Bool.andb_false_r.
      rewrite <- (N.mod_small r (2^64)) by exact R. rewrite N.mod_pow2_bits_high by lia. reflexivity.
Qed.

Definition fnc_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81620cba | 0xffffffff81620cbe => true
  | _ => false
  end | _ => false end.

Definition fnc_ret := 0xffffffff81620c94.

Definition fnc_invs (m clump addr size off rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81620c80 => Some (s V_MEM64 = m /\ s R_RDI = clump /\ s R_RSI = addr /\ s R_RDX = size /\
                            s R_RCX = off /\ s R_RSP = rsp)
  | 0xffffffff81620c8f => Some (s V_MEM64 = m /\ s R_RDI = addr /\ s R_RSI = size /\ s R_RDX = off /\
                            s R_R9 = size /\ s R_R10 = clump /\ s R_RSP = rsp)
  | 0xffffffff81620cba | 0xffffffff81620cbe =>
      Some (exists r, fnb_post m addr size off r /\ s R_RSP = rsp /\
            (r = size /\ s R_RAX = size /\ s V_MEM64 = m [Ⓠ rsp ⊖ 8 := fnc_ret] \/
             r <> size /\ s R_RAX = 8 * (r / 8) /\
             s V_MEM64 = m [Ⓠ rsp ⊖ 8 := fnc_ret] [Ⓠ clump := fnc_val m addr r]))
  | _ => None
  end | _ => None end.

Theorem fnc_correct_lift:
  forall s t s' x' m clump addr size off rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81620c80,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (RDI: s R_RDI = clump) (RSI: s R_RSI = addr) (RDX: s R_RDX = size)
         (RCX: s R_RCX = off) (RSP: s R_RSP = rsp)
         (SZ: size + 64 <= 2^64)
         (NOV: forall i, i < size -> ~ overlap 64 (addr ⊕ 8*(i/64)) 8 (rsp ⊖ 8) 8),
  satisfies_all fnc_code (fnc_invs m clump addr size off rsp) fnc_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply fnc_welltyped. intro MDL1.
  clear - PRE MDL1 SZ NOV. rename t1 into t.
  destruct_inv 64 PRE.
  { destruct PRE as [MEM [RDI [RSI [RDX [RCX RSP]]]]].
    repeat x64_step. repeat split; assumption. }
  { destruct PRE as [MEM [RDI [RSI [RDX [R9 [R10 RSP]]]]]].
    assert (RB: rsp < 2^64) by (rewrite <- RSP; apply (MDL1 R_RSP 64); reflexivity).
    x64_step.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s3 := S) end.
    apply (models_after_steps _ _ _ _ _ s3 nil _ s1 _ MDL1 fnc_welltyped). intro MDL3.
    assert (S3M: s3 V_MEM64 = m [Ⓠ rsp ⊖ 8 := 0xffffffff81620c94]) by reflexivity.
    assert (S3R: s3 R_RSP = rsp ⊖ 8) by reflexivity.
    eapply (call_leaf_ni fnc_code lk__find_next_bit_amd64 _ _
              (frame_invs [V_MEM64; R_RDI; R_R9; R_R10] s3 (fnb_invs (s3 V_MEM64) addr size off (s3 R_RSP))) fnb_exit).
    - exact fnc_callee_sub.
    - intros x st t' EXIT NOCODE. unfold frame_invs.
      assert (G: fnb_invs (s3 V_MEM64) addr size off (s3 R_RSP) ((Addr x,st)::t') = None).
      { unfold fnb_invs. unfold lk__find_next_bit_amd64 in NOCODE.
        repeat first
        [ reflexivity | discriminate EXIT | discriminate NOCODE
        | match goal with |- context [match ?n with _ => _ end] => destruct n end ]. }
      rewrite G. reflexivity.
    - apply satisfies_all_frame.
      + intros v IN. repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
      + intros t' [x'' s''] START. eapply fnb_correct_lift. exact START. exact MDL3.
        reflexivity. exact RDI. exact RSI. exact RDX. reflexivity. exact SZ.
    - intros x st t' NC. unfold fnc_invs, fnc_exit. unfold lk__find_next_bit_amd64 in NC.
      repeat first
      [ split | reflexivity | (exfalso; apply NC; reflexivity)
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    - intros [[x|i] st] t'; reflexivity.
    - intros [[x|i] st] t'; reflexivity.
    - intros x st t' X. unfold fnb_exit in X. addr_cases X; discriminate.
    - split; reflexivity.
    - intros. split; reflexivity.
    - intros a' s' t2 ENTRY' UT PRE.
      unfold get_postcondition in PRE.
      destruct (fnb_exit _) eqn:EX; [|destruct PRE].
      unfold fnb_exit in EX. addr_cases EX.
      all: simpl in PRE; destruct PRE as [[POST RSP'] FR].
      all: pose proof (FR V_MEM64 (or_introl eq_refl)) as MEM'; pose proof (FR R_RDI (or_intror (or_introl eq_refl))) as RDI';
           pose proof (FR R_R9 (or_intror (or_intror (or_introl eq_refl)))) as R9';
           pose proof (FR R_R10 (or_intror (or_intror (or_intror (or_introl eq_refl))))) as R10'; clear FR.
      all: assert (RA: s3 V_MEM64 Ⓠ[s3 R_RSP] = 0xffffffff81620c94)
             by (rewrite S3M, S3R, getmem_setmem by lia; reflexivity).
      all: assert (BOUND: s' R_RAX <= size) by (destruct POST as [P1 P2]; destruct (N.lt_ge_cases off size) as [L|L]; [destruct (P2 L) as [[_ X] _]; exact X | rewrite (P1 L); reflexivity]).
      all: rewrite S3M in *.
      all: x64_step; rewrite ?RA; repeat x64_step.
      all: assert (S3R9: s3 R_R9 = size) by exact R9.
      all: assert (S3RDI: s3 R_RDI = addr) by exact RDI.
      all: assert (S3R10: s3 R_R10 = clump) by exact R10.
      all: rewrite ?S3R9, ?S3RDI, ?S3R10 in *.
      all: rewrite N.mod_small in BC by lia.
      all: assert (FP: fnb_post m addr size off (s' R_RAX))
             by (eapply fnb_post_frame; [|exact POST]; intros i I; unfold bit;
                 rewrite getmem_noverlap by (apply NOV; exact I); reflexivity).
      all: exists (s' R_RAX); split; [exact FP|]; split; [rewrite S3R; clear - RB; mlia|].
      all: match goal with
           | BC: (_ =? _) = true |- _ => apply N.eqb_eq in BC; left; split; [symmetry; exact BC|split; reflexivity]
           | BC: (_ =? _) = false |- _ => apply N.eqb_neq in BC; right
           end.
      all: assert (RL: s' R_RAX < size) by lia.
      all: split; [lia|]; split; [apply round8; lia|].
      all: assert (RD: (m [Ⓠ rsp ⊖ 8 := 0xffffffff81620c94]) Ⓠ[addr + (s' R_RAX >> 6) * 8] = m Ⓠ[addr ⊕ 8*(s' R_RAX/64)])
             by (rewrite <- (getmem_mod_l _ _ _ _ (addr + _)), N.shiftr_div_pow2, (N.mul_comm _ 8);
                 change (2^6) with 64; apply getmem_noverlap, NOV, RL).
      all: rewrite RD; reflexivity. }
Qed.

Theorem fnc_correct:
  forall prog (SUB: fnc_code ⊆2 prog)
         s t s' x' m clump addr size off rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81620c80,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (RDI: s R_RDI = clump) (RSI: s R_RSI = addr) (RDX: s R_RDX = size)
         (RCX: s R_RCX = off) (RSP: s R_RSP = rsp)
         (SZ: size + 64 <= 2^64)
         (NOV: forall i, i < size -> ~ overlap 64 (addr ⊕ 8*(i/64)) 8 (rsp ⊖ 8) 8),
  satisfies_all prog (fnc_invs m clump addr size off rsp) fnc_exit ((x',s')::t).
Proof. intros. lift_to_prog fnc_code fnc_invs fnc_correct_lift. Qed.
