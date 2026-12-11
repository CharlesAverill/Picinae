(* __bitmap_weight -- __bitmap_weight(bitmap, bits) sums hweight64(bitmap[k]) over the bits/64 full words, plus hweight64 of the last word masked to its low bits%64 bits; returned as unsigned int
   (Linux 6.18.67, lib/bitmap.c, x86_64)

   SEMANTICS
   ---------
   __bitmap_weight(bitmap, bits) sums hweight64(bitmap[k]) over the bits/64 full words, plus
   hweight64 of the last word masked to its low bits%64 bits; returned as unsigned int. Both
   calls to __sw_hweight64 (in the loop and for the tail) use its own proof
   (lk___sw_hweight64_proof.v) through call_leaf_ni and satisfies_all_frame (lk_compose.v),
   which carry RCX, RSI, R8-R10 across each call

   SPECIFICATION (see ../POSTCONDITIONS.md, "__bitmap_weight")
   -----------------------------------------------------
   Returns bw_result m p bits in rax (u32 sum); rsp restored. The contract is for bw_code,
   the union of the __bitmap_weight and __sw_hweight64 lifts

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol __bitmap_weight at 0xffffffff81618b30 (84 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk___bitmap_weight_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   rdi = bitmap p, esi = bits; result in eax. Preconditions: p + 8*(bits/64 + 1) < 2^64, and
   the words read do not overlap the 24 bytes below rsp (return address and the callee's two
   saved registers)
   Proof:
     entry; loop head (k words summed, bitmap words unchanged); after the loop; the tail
     CALL; RET
   bw_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk___bitmap_weight_amd64 lk___sw_hweight64_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List FunctionalExtensionality.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_swar lk_stack lk_compose lk_bitmap lk___sw_hweight64_proof.
Open Scope N.


Definition bw_code := updateall2 lk___bitmap_weight_amd64 lk___sw_hweight64_amd64.

Lemma bw_disj: forall s a, lk___bitmap_weight_amd64 s a <> None -> lk___sw_hweight64_amd64 s a = None.
Proof.
  intros s a H. destruct (lk___bitmap_weight_amd64 s a) eqn:L; [|contradiction]. clear H. revert L.
  unfold lk___bitmap_weight_amd64.
  repeat first [ discriminate | match goal with |- context [match ?n with _ => _ end] => destruct n end ];
  intros; reflexivity.
Qed.

Lemma bw_callee_sub: prog_subset lk___sw_hweight64_amd64 bw_code.
Proof. apply prog_subset_updateall2. Qed.

Theorem bw_nwc: forall s2 s1, bw_code s1 = bw_code s2.
Proof. reflexivity. Qed.

Theorem bw_welltyped: welltyped_prog x64typctx bw_code.
Proof. apply cb_welltyped; [exact lk___bitmap_weight_amd64.welltyped | exact sw_hweight64_welltyped]. Qed.

Theorem bw_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates bw_code (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* w = sum of hweight64(bitmap[k]) for k < bits/64, plus hweight64 of the last word masked to
   its low bits % 64 bits when bits % 64 <> 0; returned as unsigned int. *)
Definition bw_lim bits := bits >> 6.
Definition bw_step (m:memory) (aq:N*N) := (fst aq + popcount (m Ⓠ[snd aq]), snd aq + 8).
Definition bw_full (m:memory) p k := fst (N.iter k (bw_step m) (0, p)).
Definition bw_tail (m:memory) p bits :=
  if bits mod 64 =? 0 then 0 else popcount (m Ⓠ[p + 8 * bw_lim bits] .& N.ones (bits mod 64)).
Definition bw_result (m:memory) p bits := (bw_full m p (bw_lim bits) + bw_tail m p bits) mod 2^32.

Lemma bw_snd: forall m p k, snd (N.iter k (bw_step m) (0, p)) = p + 8*k.
Proof.
  intros. induction k using N.peano_ind. rewrite N.mul_0_r, N.add_0_r. reflexivity.
  rewrite N.iter_succ. unfold bw_step at 1. cbn [snd]. rewrite IHk. lia.
Qed.

Lemma bw_succ: forall m p k, bw_full m p (N.succ k) = bw_full m p k + popcount (m Ⓠ[p + 8*k]).
Proof. intros. unfold bw_full. rewrite N.iter_succ. simpl. rewrite bw_snd. reflexivity. Qed.

(* the bitmap words the function reads still hold their values *)
Definition bw_mem (s:store) (m:memory) p lim := forall j, j <= lim -> s V_MEM64 Ⓠ[p + 8*j] = m Ⓠ[p + 8*j].

Lemma pushed2_frame: forall m r a b k, ~ overlap 64 k 8 (msub 64 r 16) 16 -> (pushed2 m r a b) Ⓠ[k] = m Ⓠ[k].
Proof.
  intros m r a b k NO. unfold pushed2. rewrite !getmem_noverlap. reflexivity.
  - intros [i [j [I [J E]]]]. apply NO. exists i, (j+8). split. lia. split. lia. rewrite E. apply sub8_16.
  - intros [i [j [I [J E]]]]. apply NO. exists i, j. split. lia. split. lia. exact E.
Qed.

Lemma nov_sub: forall a rsp, rsp < 2^64 -> ~ overlap 64 a 8 (rsp ⊖ 24) 24 ->
  ~ overlap 64 a 8 ((rsp ⊖ 8) ⊖ 16) 16 /\ ~ overlap 64 a 8 (rsp ⊖ 8) 8.
Proof.
  intros a rsp RB NO. split; intros [i [j [I [J E]]]]; apply NO.
  - exists i, j. split. lia. split. lia. rewrite E. clear - RB. mlia.
  - exists i, (j+16). split. lia. split. lia. rewrite E. clear - RB. mlia.
Qed.

Lemma bw_lim32: forall bits, bits < 2^32 -> bw_lim bits < 2^32.
Proof.
  intros. unfold bw_lim. rewrite N.shiftr_div_pow2. eapply N.le_lt_trans; [|eassumption].
  apply N.div_le_upper_bound. discriminate. change (2^6) with 64. lia.
Qed.

Ltac upd_mem := repeat first [rewrite update_updated | rewrite update_frame by discriminate].

Definition bw_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81618b7e => true
  | _ => false
  end | _ => false end.

Definition bw_invs (m p bits rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81618b30 => Some (s V_MEM64 = m /\ s R_RDI = p /\ s R_RSI mod 2^32 = bits /\ s R_RSP = rsp)
  | 0xffffffff81618b48 => Some (exists k, bits < 2^32 /\ k < bw_lim bits /\ s R_RDX = p + 8*k /\ s R_R9 = p + 8 * bw_lim bits /\
                            s R_R8 = bw_full m p k mod 2^32 /\ s R_RCX = bits /\ s R_RSI = bw_lim bits /\
                            s R_R10 = p /\ s R_RSP = rsp /\ bw_mem s m p (bw_lim bits))
  | 0xffffffff81618b5c => Some (bits < 2^32 /\ s R_R8 = bw_full m p (bw_lim bits) mod 2^32 /\ s R_RCX = bits /\ s R_RSI = bw_lim bits /\
                            s R_R10 = p /\ s R_RSP = rsp /\ bw_mem s m p (bw_lim bits))
  | 0xffffffff81618b73 => Some (bits mod 64 <> 0 /\ s R_RDI = m Ⓠ[p + 8 * bw_lim bits] .& N.ones (bits mod 64) /\
                            s R_R8 = bw_full m p (bw_lim bits) mod 2^32 /\ s R_RSP = rsp)
  | 0xffffffff81618b7e => Some (s R_RAX = bw_result m p bits /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem bw_correct_lift:
  forall s t s' x' m p bits rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81618b30,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (RDI: s R_RDI = p) (RSI: s R_RSI mod 2^32 = bits) (RSP: s R_RSP = rsp)
         (NOWRAP: p + 8 * (bw_lim bits + 1) < 2^64)
         (NOV: forall j, j <= bw_lim bits -> ~ overlap 64 (p + 8*j) 8 (rsp ⊖ 24) 24),
  satisfies_all bw_code (bw_invs m p bits rsp) bw_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply bw_welltyped. intro MDL1.
  clear - PRE MDL1 NOWRAP NOV. rename t1 into t.
  destruct_inv 64 PRE.
  { destruct PRE as [MEM [RDI [RSI RSP]]].
    assert (B32: bits < 2^32) by (rewrite <- RSI; apply N.mod_lt; discriminate).
    pose proof (bw_lim32 bits B32) as L32.
    repeat x64_step.
    - rewrite RSI in BC. destruct (bits >> 6 =? 0) eqn:LZ; cbn in BC; [discriminate BC|].
      apply N.eqb_neq in LZ. fold (bw_lim bits) in LZ.
      exists 0. split. exact B32. split. lia. split. lia. split.
        rewrite RSI. fold (bw_lim bits).
        replace (msub 32 (bw_lim bits) 1) with (bw_lim bits - 1)
          by (unfold msub; change (2^32) with 4294967296 in *; rewrite (N.mod_small 1) by lia;
              apply N.mod_unique with 1; lia).
        rewrite N.mod_small; lia.
      split. reflexivity. split. assumption. split. rewrite RSI. reflexivity. split. reflexivity. split. assumption.
      unfold bw_mem. intros j J. upd_mem. rewrite MEM. reflexivity.
    - rewrite RSI in BC. destruct (bits >> 6 =? 0) eqn:LZ; cbn in BC; [|discriminate BC].
      apply N.eqb_eq in LZ. fold (bw_lim bits) in LZ.
      split. exact B32. split. rewrite LZ. reflexivity. split. assumption. split. rewrite RSI. reflexivity.
      split. reflexivity. split. assumption.
      unfold bw_mem. intros j J. upd_mem. rewrite MEM. reflexivity. }
  { destruct PRE as [k [B32 [K [RDX [R9 [R8 [RCX [RSI [R10 [RSP BM]]]]]]]]]].
    assert (RB: rsp < 2^64) by (rewrite <- RSP; apply (MDL1 R_RSP 64); reflexivity).
    assert (BK: s1 V_MEM64 Ⓠ[p + 8*k] = m Ⓠ[p + 8*k]) by (apply BM; lia).
    do 3 x64_step. rewrite BK.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s3 := S) end.
    apply (models_after_steps _ _ _ _ _ s3 _ _ s1 _ MDL1 bw_welltyped). intro MDL3.
    assert (S3M: s3 V_MEM64 = s1 V_MEM64 [Ⓠ rsp ⊖ 8 := 0xffffffff81618b54]) by reflexivity.
    assert (S3R: s3 R_RSP = rsp ⊖ 8) by reflexivity.
    eapply (call_leaf_ni bw_code lk___sw_hweight64_amd64 _ _
              (frame_invs [R_RSI; R_RCX; R_R8; R_R9; R_R10] s3
                 (sw_hweight64_invs (s3 R_RDI) (s3 R_RSP) (s3 R_RDX) (s3 V_MEM64))) sw_hweight64_exit).
    - exact bw_callee_sub.
    - intros x st t' EXIT NOCODE. unfold frame_invs.
      assert (G: sw_hweight64_invs (s3 R_RDI) (s3 R_RSP) (s3 R_RDX) (s3 V_MEM64) ((Addr x,st)::t') = None).
      { unfold sw_hweight64_invs. unfold lk___sw_hweight64_amd64 in NOCODE.
        repeat first
        [ reflexivity | discriminate EXIT | discriminate NOCODE
        | match goal with |- context [match ?n with _ => _ end] => destruct n end ]. }
      rewrite G. reflexivity.
    - apply satisfies_all_frame.
      + intros v IN. repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
      + intros t' [x'' s''] START. eapply sw_hweight64_correct_lift. exact START. exact MDL3.
        all: reflexivity.
    - intros x st t' NC. unfold bw_invs, bw_exit. unfold lk___sw_hweight64_amd64 in NC.
      repeat first
      [ split | reflexivity | (exfalso; apply NC; reflexivity)
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    - intros [[x|i] st] t'; reflexivity.
    - intros [[x|i] st] t'; reflexivity.
    - intros x st t' X. unfold sw_hweight64_exit in X. addr_cases X; discriminate.
    - split; reflexivity.
    - intros. split; reflexivity.
    - intros a' s' t2 ENTRY' UT PRE.
      unfold get_postcondition in PRE.
      destruct (sw_hweight64_exit _) eqn:EX; [|destruct PRE].
      unfold sw_hweight64_exit in EX. addr_cases EX.
      simpl in PRE. destruct PRE as [[RAX' [RSP' [RDI' [RDX' MEM']]]] FR].
      pose proof (FR R_RSI ltac:(simpl; tauto)) as RSI'. pose proof (FR R_RCX ltac:(simpl; tauto)) as RCX'.
      pose proof (FR R_R8 ltac:(simpl; tauto)) as R8'. pose proof (FR R_R9 ltac:(simpl; tauto)) as R9'.
      pose proof (FR R_R10 ltac:(simpl; tauto)) as R10'. clear FR.
      assert (RA: pushed2 (s3 V_MEM64) (s3 R_RSP) (s3 R_RDI) (s3 R_RDX) Ⓠ[s3 R_RSP] = 0xffffffff81618b54).
      { rewrite pushed2_frame. rewrite S3M, S3R, getmem_setmem by lia. reflexivity.
        rewrite S3R. intros [i [j [I [J E]]]]. clear - I J E RB. mlia. }
      x64_step. rewrite ?RA. repeat x64_step.
      all: assert (S3R8: s3 R_R8 = s1 R_R8) by (unfold s3; upd_mem; reflexivity).
      all: assert (S3R9: s3 R_R9 = s1 R_R9) by (unfold s3; upd_mem; reflexivity).
      all: assert (S3RDX: s3 R_RDX = p + 8 * (k + 1)) by (unfold s3; upd_mem; rewrite N.mod_small; lia).
      all: assert (S3RDI: s3 R_RDI = m Ⓠ[p + 8*k]) by (unfold s3; upd_mem; reflexivity).
      all: assert (S3RCX: s3 R_RCX = s1 R_RCX) by (unfold s3; upd_mem; reflexivity).
      all: assert (S3RSI: s3 R_RSI = s1 R_RSI) by (unfold s3; upd_mem; reflexivity).
      all: assert (S3R10: s3 R_R10 = s1 R_R10) by (unfold s3; upd_mem; reflexivity).
      all: rewrite ?RCX', ?RSI', ?R10', ?R9' in *.
      all: rewrite ?S3R8, ?S3R9, ?S3RDX, ?S3RDI, ?S3RCX, ?S3RSI, ?S3R10, ?R8, ?R9 in *.
      all: assert (NEWR8: (bw_full m p k mod 2^32 + popcount (m Ⓠ[p + 8*k])) mod 2^32 = bw_full m p (k+1) mod 2^32)
             by (rewrite N.add_mod_idemp_l by discriminate; rewrite N.add_1_r, bw_succ; reflexivity).
      all: assert (BM': forall st:store, st V_MEM64 = pushed2 (s3 V_MEM64) (s3 R_RSP) (m Ⓠ[p + 8*k]) (p + 8 * (k + 1)) ->
                        bw_mem st m p (bw_lim bits)).
      all: try (intros st STM j J; rewrite STM, pushed2_frame, S3M, getmem_noverlap; [apply BM, J| |];
                destruct (nov_sub (p + 8*j) rsp RB (NOV j J)) as [N1 N2]; [exact N2 | rewrite S3R; exact N1]).
      all: try match goal with BC: (_ =? _) = true |- _ => apply N.eqb_eq in BC end.
      all: try match goal with BC: (_ =? _) = false |- _ => apply N.eqb_neq in BC end.
      + split. exact B32. split. rewrite NEWR8. replace (k+1) with (bw_lim bits) by lia. reflexivity.
        split. exact RCX. split. exact RSI. split. exact R10. split. rewrite S3R; clear - RB; mlia.
        apply BM'. upd_mem. reflexivity.
      + exists (k+1). split. exact B32. split. assert (k + 1 <> bw_lim bits) by (intro E; apply BC; rewrite E; reflexivity). lia.
        split. reflexivity. split. reflexivity. split. exact NEWR8.
        split. exact RCX. split. exact RSI. split. exact R10. split. rewrite S3R; clear - RB; mlia.
        apply BM'. upd_mem. reflexivity. }
  { destruct PRE as [B32 [R8 [RCX [RSI [R10 [RSP BM]]]]]].
    repeat x64_step.
    - unfold bw_result, bw_tail. rewrite BC, N.add_0_r. split; [reflexivity|assumption].
    - apply N.eqb_neq in BC. split. exact BC. split.
      + rewrite (tailmask bits bits) by (try apply N.mod_small; assumption).
        rewrite (N.mod_small (bw_lim bits)) by (apply bw_lim32; assumption).
        rewrite (N.mul_comm (bw_lim bits) 8), BM by lia. apply N.land_comm.
      + split; assumption. }
  { destruct PRE as [NZ [RDI [R8 RSP]]].
    assert (RB: rsp < 2^64) by (rewrite <- RSP; apply (MDL1 R_RSP 64); reflexivity).
    x64_step.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s3 := S) end.
    apply (models_after_steps _ _ _ _ _ s3 nil _ s1 _ MDL1 bw_welltyped). intro MDL3.
    assert (S3M: s3 V_MEM64 = s1 V_MEM64 [Ⓠ rsp ⊖ 8 := 0xffffffff81618b78]) by reflexivity.
    assert (S3R: s3 R_RSP = rsp ⊖ 8) by reflexivity.
    eapply (call_leaf_ni bw_code lk___sw_hweight64_amd64 _ _
              (frame_invs [R_R8] s3
                 (sw_hweight64_invs (s3 R_RDI) (s3 R_RSP) (s3 R_RDX) (s3 V_MEM64))) sw_hweight64_exit).
    - exact bw_callee_sub.
    - intros x st t' EXIT NOCODE. unfold frame_invs.
      assert (G: sw_hweight64_invs (s3 R_RDI) (s3 R_RSP) (s3 R_RDX) (s3 V_MEM64) ((Addr x,st)::t') = None).
      { unfold sw_hweight64_invs. unfold lk___sw_hweight64_amd64 in NOCODE.
        repeat first
        [ reflexivity | discriminate EXIT | discriminate NOCODE
        | match goal with |- context [match ?n with _ => _ end] => destruct n end ]. }
      rewrite G. reflexivity.
    - apply satisfies_all_frame.
      + intros v IN. repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
      + intros t' [x'' s''] START. eapply sw_hweight64_correct_lift. exact START. exact MDL3.
        all: reflexivity.
    - intros x st t' NC. unfold bw_invs, bw_exit. unfold lk___sw_hweight64_amd64 in NC.
      repeat first
      [ split | reflexivity | (exfalso; apply NC; reflexivity)
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    - intros [[x|i] st] t'; reflexivity.
    - intros [[x|i] st] t'; reflexivity.
    - intros x st t' X. unfold sw_hweight64_exit in X. addr_cases X; discriminate.
    - split; reflexivity.
    - intros. split; reflexivity.
    - intros a' s' t2 ENTRY' UT PRE.
      unfold get_postcondition in PRE.
      destruct (sw_hweight64_exit _) eqn:EX; [|destruct PRE].
      unfold sw_hweight64_exit in EX. addr_cases EX.
      simpl in PRE. destruct PRE as [[RAX' [RSP' [RDI' [RDX' MEM']]]] FR].
      pose proof (FR R_R8 ltac:(simpl; tauto)) as R8'. clear FR.
      assert (RA: pushed2 (s3 V_MEM64) (s3 R_RSP) (s3 R_RDI) (s3 R_RDX) Ⓠ[s3 R_RSP] = 0xffffffff81618b78).
      { rewrite pushed2_frame. rewrite S3M, S3R, getmem_setmem by lia. reflexivity.
        rewrite S3R. intros [i [j [I [J E]]]]. clear - I J E RB. mlia. }
      x64_step. rewrite ?RA. repeat x64_step.
      assert (S3R8: s3 R_R8 = s1 R_R8) by (unfold s3; upd_mem; reflexivity).
      assert (S3RDI: s3 R_RDI = s1 R_RDI) by (unfold s3; upd_mem; reflexivity).
      rewrite ?R8', ?S3R8, ?S3RDI, R8, RDI. split.
      + unfold bw_result, bw_tail. rewrite (proj2 (N.eqb_neq _ _) NZ).
        apply N.add_mod_idemp_l. discriminate.
      + rewrite S3R. clear - RB. mlia. }
Qed.

Theorem bw_correct:
  forall prog (SUB: bw_code ⊆2 prog)
         s t s' x' m p bits rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81618b30,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (RDI: s R_RDI = p) (RSI: s R_RSI mod 2^32 = bits) (RSP: s R_RSP = rsp)
         (NOWRAP: p + 8 * (bw_lim bits + 1) < 2^64)
         (NOV: forall j, j <= bw_lim bits -> ~ overlap 64 (p + 8*j) 8 (rsp ⊖ 24) 24),
  satisfies_all prog (bw_invs m p bits rsp) bw_exit ((x',s')::t).
Proof. intros. lift_to_prog bw_code bw_invs bw_correct_lift. Qed.
