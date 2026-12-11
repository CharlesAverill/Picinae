(* strnstr -- Finds the first occurrence of s2 in the first len bytes of s1
   (Linux 6.18.67, lib/string.c:777, x86_64)

   SEMANTICS
   ---------
   Finds the first occurrence of s2 in the first len bytes of s1. With l2 = strlen(s2): if
   l2 = 0, returns s1. Otherwise, while len >= l2 it decrements len, returns s1 if
   memcmp(s1, s2, l2) == 0, and advances s1. Returns NULL when the loop ends. s1 need not be
   NUL-terminated.

   SPECIFICATION (see ../POSTCONDITIONS.md, "strnstr")
   ---------------------------------------------
   kernel-doc at lib/string.c:772: find the first substring in a length-limited string.
   Proved (strnstr_post): either RAX = s1 ⊕ i for the least i with i + L2 <= len whose
   window s1[i, i+L2) equals s2[0, L2) (wm), or RAX = 0 and no such window exists. L2 = 0
   gives s1. Composed with the memcmp proof through call_leaf_ni, with frame [V_MEM64; RBX;
   R9; R10; R11].

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol strnstr at 0xffffffff81ec5830 (101 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_strnstr_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   RDI = s1, RSI = s2, RDX = len; result in RAX. Pre: slen m s2 L2, s1 + len < 2^64, s1[0,
   len] and s2[0, L2] disjoint from the 16 bytes below rsp.
   Proof:
     5830 entry; 583b strlen(s2) loop; 5873 the CALL to memcmp at window i (loop cutpoint);
     exits 5880, 5888, 588f (the RETs).
   snt_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_strnstr_amd64 lk_memcmp_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List FunctionalExtensionality.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common amd64_cstring.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_compose lk_memcmp_proof.
Open Scope N.


Definition snt_code := updateall2 lk_strnstr_amd64 lk_memcmp_amd64.

Lemma snt_disj: forall s a, lk_strnstr_amd64 s a <> None -> lk_memcmp_amd64 s a = None.
Proof.
  intros s a H. destruct (lk_strnstr_amd64 s a) eqn:L; [|contradiction]. clear H. revert L.
  unfold lk_strnstr_amd64.
  repeat first [ discriminate | match goal with |- context [match ?n with _ => _ end] => destruct n end ];
  intros; reflexivity.
Qed.

Lemma snt_callee_sub: prog_subset lk_memcmp_amd64 snt_code.
Proof. apply prog_subset_updateall2. Qed.

Theorem snt_nwc: forall s2 s1, snt_code s1 = snt_code s2.
Proof. reflexivity. Qed.

Theorem snt_welltyped: welltyped_prog x64typctx snt_code.
Proof. apply cb_welltyped; [exact lk_strnstr_amd64.welltyped | exact memcmp_welltyped]. Qed.

Theorem snt_preserves_callee_saved:
  forall v, In v [R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates snt_code (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* the window of s1 at offset i equals s2[0, n) *)
Definition wm (m:memory) s1 s2 n i := forall j, j < n -> m Ⓑ[s1 ⊕ (i + j)] = m Ⓑ[s2 ⊕ j].

(* strnstr(s1, s2, len): the first i with i + L2 <= len and s1[i, i+L2) = s2, or NULL; L2 = 0 gives s1 *)
Definition strnstr_post (m:memory) s1 s2 L1 L2 rax :=
  (exists i, i + L2 <= L1 /\ rax = s1 ⊕ i /\ wm m s1 s2 L2 i /\ forall j, j < i -> ~ wm m s1 s2 L2 j) \/
  (rax = 0 /\ forall j, j + L2 <= L1 -> ~ wm m s1 s2 L2 j).

(* the bytes of both strings read as in m *)
Definition SR (m M:memory) s1 s2 L1 L2 :=
  (forall j, j <= L1 -> M Ⓑ[s1 ⊕ j] = m Ⓑ[s1 ⊕ j]) /\ (forall j, j <= L2 -> M Ⓑ[s2 ⊕ j] = m Ⓑ[s2 ⊕ j]).

Lemma nov_byte: forall p L a n j, ~ overlap 64 p (L+1) a n -> j <= L -> ~ overlap 64 (p ⊕ j) 1 a n.
Proof.
  intros p L a n j NO J [i [k [I [K E]]]]. apply NO. exists (j+i), k. split. lia. split. exact K.
  rewrite <- E. rewrite N.add_mod_idemp_l by discriminate. f_equal. lia.
Qed.

Lemma nov_sub_r: forall a la b lb o n, ~ overlap 64 a la b lb -> o + n <= lb -> ~ overlap 64 a la (b ⊕ o) n.
Proof.
  intros a la b lb o n NO H [i [j [I [J E]]]]. apply NO. exists i, (o+j). split. exact I. split. lia.
  rewrite E. rewrite N.add_mod_idemp_l by discriminate. f_equal. lia.
Qed.

Lemma SR_set: forall m M s1 s2 L1 L2 a n v, SR m M s1 s2 L1 L2 ->
  ~ overlap 64 s1 (L1+1) a n -> ~ overlap 64 s2 (L2+1) a n ->
  SR m (setmem 64 LittleE n M a v) s1 s2 L1 L2.
Proof.
  intros m M s1 s2 L1 L2 a n v [A B] N1 N2. split.
  - intros j J. rewrite getmem_noverlap. apply A, J. eapply nov_byte; eassumption.
  - intros j J. rewrite getmem_noverlap. apply B, J. eapply nov_byte; eassumption.
Qed.

Lemma eq_upto_wm: forall m M s1 s2 L1 L2 i, SR m M s1 s2 L1 L2 -> i + L2 <= L1 ->
  eq_upto M (s1 ⊕ i) s2 L2 -> wm m s1 s2 L2 i.
Proof.
  intros m M s1 s2 L1 L2 i [A B] IL E j J. specialize (E j J).
  rewrite <- (getmem_mod_l _ _ _ _ (s1 ⊕ i + j)), N.add_mod_idemp_l, <- N.add_assoc in E by discriminate.
  rewrite <- (getmem_mod_l _ _ _ _ (s2 + j)) in E.
  rewrite <- A, <- B by lia. exact E.
Qed.

Lemma neq_wm: forall m M s1 s2 L1 L2 i k, SR m M s1 s2 L1 L2 -> i + L2 <= L1 -> k < L2 ->
  M Ⓑ[s1 ⊕ i + k] <> M Ⓑ[s2 + k] -> ~ wm m s1 s2 L2 i.
Proof.
  intros m M s1 s2 L1 L2 i k [A B] IL K NE W. apply NE.
  rewrite <- (getmem_mod_l _ _ _ _ (s1 ⊕ i + k)), N.add_mod_idemp_l, <- N.add_assoc by discriminate.
  rewrite <- (getmem_mod_l _ _ _ _ (s2 + k)).
  rewrite A, B by lia. apply W, K.
Qed.

Lemma byte0: forall (m:memory) p, m Ⓑ[p] = m Ⓑ[p ⊕ 0].
Proof. intros. rewrite N.add_0_r. symmetry. apply getmem_mod_l. Qed.

Lemma byte_succ: forall (m:memory) p k, m Ⓑ[1 + p + k] = m Ⓑ[p ⊕ (k+1)].
Proof. intros. rewrite <- (getmem_mod_l _ _ _ _ (1 + p + k)). f_equal. f_equal. lia. Qed.

Lemma snt_slen_lt: forall m p n, slen m p n -> n < 2^64.
Proof.
  intros m p n [NZ Z]. apply N.nle_gt. intro GE.
  apply (NZ (n - 2^64)). lia.
  rewrite <- Z. f_equal.
  replace (p + n) with (p + (n - 2^64) + 1 * 2^64) by lia.
  symmetry. apply N.Div0.mod_add.
Qed.

Lemma slen_pos: forall m p L, slen m p L -> m Ⓑ[p] <> 0 -> 0 < L.
Proof. intros m p L [NZ Z] H. destruct L as [|L]. rewrite <- byte0 in Z. contradiction. lia. Qed.

Lemma slen_zero: forall m p L, slen m p L -> m Ⓑ[p] = 0 -> L = 0.
Proof. intros m p L [NZ Z] H. destruct L as [|L]. reflexivity. exfalso. apply (NZ 0). lia. rewrite <- byte0. exact H. Qed.

Lemma slen_stop: forall m p L k, slen m p L -> k < L -> m Ⓑ[p ⊕ (k+1)] = 0 -> k + 1 = L.
Proof.
  intros m p L k [NZ Z] K H. destruct (N.lt_trichotomy (k+1) L) as [LT|[EQ|GT]]; [|exact EQ|lia].
  exfalso. exact (NZ _ LT H).
Qed.

Lemma slen_go: forall m p L k, slen m p L -> k < L -> m Ⓑ[p ⊕ (k+1)] <> 0 -> k + 1 < L.
Proof.
  intros m p L k [NZ Z] K H. destruct (N.lt_trichotomy (k+1) L) as [LT|[EQ|GT]]; [exact LT| |lia].
  subst L. contradiction.
Qed.

Ltac bools := repeat match goal with
  | H: (_ <? _) = true |- _ => apply N.ltb_lt in H | H: (_ <? _) = false |- _ => apply N.ltb_ge in H
  | H: (_ =? _) = true |- _ => apply N.eqb_eq in H | H: (_ =? _) = false |- _ => apply N.eqb_neq in H end.

Ltac modeq := rewrite ?N.add_mod_idemp_r, ?N.add_mod_idemp_l by discriminate; f_equal; lia.

Definition snt_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81ec5880 | 0xffffffff81ec5888 | 0xffffffff81ec588f => true
  | _ => false
  end | _ => false end.

Definition snt_invs (m s1 s2 len L2 rsp rbx:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81ec5830 => Some (s V_MEM64 = m /\ s R_RDI = s1 /\ s R_RSI = s2 /\ s R_RDX = len /\ s R_RSP = rsp /\ s R_RBX = rbx)
  | 0xffffffff81ec583b => Some (s V_MEM64 = m /\ s R_RDI = s1 /\ s R_RDX = len /\ s R_R11 = s2 /\ s R_RSP = rsp /\ s R_RBX = rbx /\
                            exists k, s R_RAX = s2 ⊕ k /\ k < L2)
  | 0xffffffff81ec5873 => Some (SR m (s V_MEM64) s1 s2 len L2 /\ s V_MEM64 Ⓠ[rsp ⊖ 8] = rbx /\
                            s R_RBX = s1 ⊕ len /\ s R_R11 = s2 /\ s R_RSI = s2 /\ s R_RSP = rsp ⊖ 8 /\ s R_R9 = L2 /\ s R_RDX = L2 /\
                            0 < L2 /\
                            exists i, s R_R10 = s1 ⊕ i /\ s R_RDI = s1 ⊕ i /\ i + L2 <= len /\
                                      forall j, j < i -> ~ wm m s1 s2 L2 j)
  | 0xffffffff81ec5880 | 0xffffffff81ec5888 | 0xffffffff81ec588f =>
      Some (strnstr_post m s1 s2 len L2 (s R_RAX) /\ s R_RSP = rsp /\ s R_RBX = rbx)
  | _ => None
  end | _ => None end.

Theorem snt_correct_lift:
  forall s t s' x' m s1 s2 len L2 rsp rbx
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81ec5830,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (RDI: s R_RDI = s1) (RSI: s R_RSI = s2) (RDX: s R_RDX = len)
         (RSP: s R_RSP = rsp) (RBX: s R_RBX = rbx)
         (SL2: slen m s2 L2) (NW: s1 + len < 2^64)
         (NO1: ~ overlap 64 s1 (len+1) (rsp ⊖ 16) 16) (NO2: ~ overlap 64 s2 (L2+1) (rsp ⊖ 16) 16),
  satisfies_all snt_code (snt_invs m s1 s2 len L2 rsp rbx) snt_exit ((x',s')::t).
Proof.
  intros.
  assert (RB: rsp < 2^64) by (rewrite <- RSP; apply (MDL R_RSP 64); reflexivity).
  assert (S1B: s1 < 2^64) by (rewrite <- RDI; apply (MDL R_RDI 64); reflexivity).
  assert (S2B: s2 < 2^64) by (rewrite <- RSI; apply (MDL R_RSI 64); reflexivity).
  apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply snt_welltyped. intro MDL1.
  clear - PRE MDL1 SL2 NW NO1 NO2 RB S1B S2B. rename t1 into t.
  assert (L1B: len < 2^64) by lia.
  assert (L2B: L2 < 2^64) by (eapply snt_slen_lt; exact SL2).
  assert (E8: (rsp ⊖ 16) ⊕ 8 = rsp ⊖ 8) by mlia.
  destruct_inv 64 PRE.
  { destruct PRE as [MEM [RDI [RSI [RDX [RSP RBX]]]]].
    repeat x64_step; bools.
    - pose proof (slen_zero _ _ _ SL2 BC) as Z. subst L2. split; [|split; assumption].
      left. exists 0. repeat split. lia. rewrite N.add_0_r, N.mod_small by exact S1B. reflexivity.
      intros j J. lia. intros j J. lia.
    - repeat split; try reflexivity; try assumption.
      exists 0. split. rewrite N.add_0_r, N.mod_small by exact S2B. reflexivity.
      eapply slen_pos; eassumption. }
  { destruct PRE as [MEM [RDI [RDX [R11 [RSP [RBX [k [RAX KL]]]]]]]].
    assert (B: m Ⓑ[1 + s2 + k] = m Ⓑ[s2 ⊕ (k+1)]) by apply byte_succ.
    repeat x64_step; rewrite ?B in BC; bools.
    all: try (pose proof (slen_stop _ _ _ _ SL2 KL BC) as K1).
    - exfalso. rewrite N.mod_small in BC0 by lia. lia.
    - split; [right; split; [reflexivity| intros j J W; rewrite N.mod_small in BC1 by lia; lia] | split; assumption].
    - split.
      { apply SR_set. split; reflexivity.
        rewrite <- E8. apply nov_sub_r with (lb:=16). exact NO1. lia.
        rewrite <- E8. apply nov_sub_r with (lb:=16). exact NO2. lia. }
      repeat split; try reflexivity; try (rewrite N.mod_small by lia; lia); try lia.
      exists 0. rewrite N.add_0_r, N.mod_small by exact S1B. repeat split.
      all: first [ intros j J; lia | (rewrite N.mod_small in BC1 by lia; lia) ].
    - repeat split; try reflexivity; try assumption. exists (k+1). split. modeq. eapply slen_go; eassumption. }
  { destruct PRE as [SR1 [SLOT [RBX [R11 [RSI [RSP [R9 [RDX [L2P [i [R10 [RDI [IL NWM]]]]]]]]]]]]].
    assert (A1: s1 ⊕ len = s1 + len) by (apply N.mod_small; exact NW).
    assert (A2: s1 ⊕ i = s1 + i) by (apply N.mod_small; lia).
    x64_step.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s3 := S) end.
    apply (models_after_steps _ _ _ _ _ s3 nil _ s0 _ MDL1 snt_welltyped). intro MDL3.
    assert (S3M: s3 V_MEM64 = s0 V_MEM64 [Ⓠ rsp ⊖ 16 := 0xffffffff81ec5878]).
    { unfold s3. repeat first [rewrite update_updated | rewrite update_frame by discriminate]. f_equal; try (rewrite ?RSP; mlia). }
    assert (S3R: s3 R_RSP = rsp ⊖ 16).
    { unfold s3. repeat first [rewrite update_updated | rewrite update_frame by discriminate]; try (rewrite ?RSP; mlia). }
    assert (S3RBX: s3 R_RBX = s1 ⊕ len) by (unfold s3; rewrite !update_frame by discriminate; exact RBX).
    assert (S3R9: s3 R_R9 = L2) by (unfold s3; rewrite !update_frame by discriminate; exact R9).
    assert (S3R10: s3 R_R10 = s1 ⊕ i) by (unfold s3; rewrite !update_frame by discriminate; exact R10).
    assert (S3R11: s3 R_R11 = s2) by (unfold s3; rewrite !update_frame by discriminate; exact R11).
    assert (E0: (rsp ⊖ 16) ⊕ 0 = rsp ⊖ 16) by mlia.
    assert (SR3: SR m (s3 V_MEM64) s1 s2 len L2).
    { rewrite S3M. apply SR_set. exact SR1.
      rewrite <- E0. apply nov_sub_r with (lb:=16). exact NO1. lia.
      rewrite <- E0. apply nov_sub_r with (lb:=16). exact NO2. lia. }
    assert (SLOT3: s3 V_MEM64 Ⓠ[rsp ⊖ 8] = rbx).
    { rewrite S3M, getmem_noverlap. exact SLOT. intros [a [b [A [B E]]]]. clear - A B E RB. mlia. }
    eapply (call_leaf_ni snt_code lk_memcmp_amd64 _ _
              (frame_invs [V_MEM64; R_RBX; R_R9; R_R10; R_R11] s3 (memcmp_invs (s3 V_MEM64) (s1 ⊕ i) s2 L2 (s3 R_RSP))) memcmp_exit).
    - exact snt_callee_sub.
    - intros x st t' EXIT NOCODE. unfold frame_invs.
      assert (G: memcmp_invs (s3 V_MEM64) (s1 ⊕ i) s2 L2 (s3 R_RSP) ((Addr x,st)::t') = None).
      { unfold memcmp_invs. unfold lk_memcmp_amd64 in NOCODE.
        repeat first
        [ reflexivity | discriminate EXIT | discriminate NOCODE
        | match goal with |- context [match ?n with _ => _ end] => destruct n end ]. }
      rewrite G. reflexivity.
    - apply satisfies_all_frame.
      + intros v IN. repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
      + intros t' [x'' s''] START. eapply memcmp_correct_lift. exact START. exact MDL3.
        reflexivity. exact RDI. exact RSI. exact RDX. reflexivity.
    - intros x st t' NC. unfold snt_invs, snt_exit. unfold lk_memcmp_amd64 in NC.
      repeat first
      [ split | reflexivity | (exfalso; apply NC; reflexivity)
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    - intros [[x|i'] st] t'; reflexivity.
    - intros [[x|i'] st] t'; reflexivity.
    - intros x st t' X. unfold memcmp_exit in X. addr_cases X; discriminate.
    - split; reflexivity.
    - intros. split; reflexivity.
    - intros a' s' t2 ENTRY' UT PRE.
      unfold get_postcondition in PRE.
      destruct (memcmp_exit _) eqn:EX; [|destruct PRE].
      unfold memcmp_exit in EX. addr_cases EX.
      all: simpl in PRE; destruct PRE as [[MP RSP'] FR].
      all: pose proof (FR V_MEM64 (or_introl eq_refl)) as MEM';
           pose proof (FR R_RBX (or_intror (or_introl eq_refl))) as RBX';
           pose proof (FR R_R9 (or_intror (or_intror (or_introl eq_refl)))) as R9';
           pose proof (FR R_R10 (or_intror (or_intror (or_intror (or_introl eq_refl))))) as R10';
           pose proof (FR R_R11 (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl)))))) as R11'; clear FR.
      all: assert (RA: s3 V_MEM64 Ⓠ[s3 R_RSP] = 0xffffffff81ec5878)
             by (rewrite S3M, S3R, getmem_setmem by lia; reflexivity).
      all: rewrite S3RBX, A1 in RBX'; rewrite S3R9 in R9'; rewrite S3R10, A2 in R10'; rewrite S3R11 in R11'.
      all: destruct MP as [i0 [EQ [[I0 R0] | [I0 [NE R0]]]]].
      all: try (assert (WI: wm m s1 s2 L2 i) by (eapply eq_upto_wm; [exact SR3 | exact IL | subst i0; exact EQ])).
      all: try (assert (NI: ~ wm m s1 s2 L2 i) by (eapply neq_wm; [exact SR3 | exact IL | exact I0 | exact NE])).
      all: assert (SL: s3 V_MEM64 Ⓠ[8 + s3 R_RSP] = rbx)
             by (rewrite S3R, <- getmem_mod_l; replace ((8 + (rsp ⊖ 16)) mod 2^64) with (rsp ⊖ 8) by (clear - RB; mlia); exact SLOT3).
      all: assert (RS: 16 ⊕ s3 R_RSP = rsp) by (rewrite S3R; clear - RB; mlia).
      all: assert (RS8: 8 ⊕ s3 R_RSP = rsp ⊖ 8) by (rewrite S3R; clear - RB; mlia).
      all: x64_step; rewrite ?RA; repeat x64_step.
      all: try (match goal with BC: (_ =? _) = true |- _ => apply N.eqb_eq in BC; exfalso; exact (NE BC) end).
      all: try (match goal with BC0: context [if ?c1 then _ else _] |- _ => destruct c1 eqn:C1 end;
                match goal with BC0: context [if ?c2 then _ else _] |- _ => destruct c2 eqn:C2 end;
                cbn in BC0; try discriminate; bools).
      all: match goal with
           | |- strnstr_post _ _ _ _ _ 0 /\ _ =>
               split; [right; split; [reflexivity|]; intros j J W;
                       destruct (N.lt_trichotomy j i) as [JL|[JE|JG]];
                       [exact (NWM j JL W) | subst j; exact (NI W) | clear - BC0 IL L2P L1B J JG; mlia]
                      | split; [exact RS | exact SL]]
           | |- strnstr_post _ _ _ _ _ _ /\ _ =>
               split; [left; exists i; split; [exact IL|]; split; [symmetry; exact A2|]; split; [exact WI | exact NWM]
                      | split; [exact RS | exact SL]]
           | |- SR _ _ _ _ _ _ /\ _ =>
               split; [exact SR3|]; split; [exact SLOT3|];
               repeat split; try reflexivity; try assumption; [symmetry; exact A1|];
               exists (i+1); split; [modeq|]; split; [modeq|]; split; [clear - BC0 IL L2P L1B; mlia|];
               intros j J; destruct (N.lt_ge_cases j i) as [JL|JL]; [apply NWM, JL | replace j with i by lia; exact NI]
           end.
  }
Qed.

Theorem snt_correct:
  forall prog (SUB: snt_code ⊆2 prog)
         s t s' x' m s1 s2 len L2 rsp rbx
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81ec5830,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (RDI: s R_RDI = s1) (RSI: s R_RSI = s2) (RDX: s R_RDX = len)
         (RSP: s R_RSP = rsp) (RBX: s R_RBX = rbx)
         (SL2: slen m s2 L2) (NW: s1 + len < 2^64)
         (NO1: ~ overlap 64 s1 (len+1) (rsp ⊖ 16) 16) (NO2: ~ overlap 64 s2 (L2+1) (rsp ⊖ 16) 16),
  satisfies_all prog (snt_invs m s1 s2 len L2 rsp rbx) snt_exit ((x',s')::t).
Proof. intros. lift_to_prog snt_code snt_invs snt_correct_lift. Qed.
