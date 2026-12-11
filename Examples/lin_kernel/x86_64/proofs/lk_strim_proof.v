(* strim -- Removes leading and trailing white space
   (Linux 6.18.67, lib/string_helpers.c:861, x86_64)

   SEMANTICS
   ---------
   Removes leading and trailing white space. strim(s) computes L = strlen(s); if L = 0 it
   returns s. Otherwise it walks back from s[L-1] over white-space bytes (isspace, the _S
   bit of _ctype) and writes a NUL just after the last non-space byte (at s[0] if all are
   spaces). It then returns s advanced past the leading white space of what remains. It
   calls strlen.

   SPECIFICATION (see ../POSTCONDITIONS.md, "strim")
   -------------------------------------------
   kernel-doc at lib/string_helpers.c:854: removes leading and trailing whitespace; the trailing
   part is cut by writing a NUL, and the result points into s. Proved (strim_post): L = 0
   gives RAX = s and only the stack slots change. Otherwise there is k <= L (trimmed: s[k,
   L) all white space and s[k-1] not) such that memory is M1 with byte s+k set to 0, and RAX
   = s ⊕ j where j <= k (lead: s[0, j) white space, and j = k or s[j] is not). Composed with
   the strlen proof through call_leaf_ni, with frame [V_MEM64; R12].

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol strim at 0xffffffff81626350 (91 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_strim_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   RDI = s; result in RAX. Pre: slen m s L, s + L < 2^64, 0 < s, ctype_s m (the _S bit of
   _ctype marks is_space); s[0, L] disjoint from the 16 bytes below rsp and from _ctype;
   _ctype disjoint from the stack slots. R12 is restored.
   Proof:
     6350 entry; 6355 the CALL to strlen; 6374 trailing-space loop (pointer at s+k); 6392
     leading-space loop (pointer at s+j); exit 63aa (the RET).
   stm_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_strim_amd64 lk_strlen_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List FunctionalExtensionality.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common amd64_cstring.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_compose lk_strlen_proof lk_skip_spaces_proof.
Open Scope N.


Definition stm_code := updateall2 lk_strim_amd64 lk_strlen_amd64.

Lemma stm_disj: forall s a, lk_strim_amd64 s a <> None -> lk_strlen_amd64 s a = None.
Proof.
  intros s a H. destruct (lk_strim_amd64 s a) eqn:L; [|contradiction]. clear H. revert L.
  unfold lk_strim_amd64.
  repeat first [ discriminate | match goal with |- context [match ?n with _ => _ end] => destruct n end ];
  intros; reflexivity.
Qed.

Lemma stm_callee_sub: prog_subset lk_strlen_amd64 stm_code.
Proof. apply prog_subset_updateall2. Qed.

Theorem stm_nwc: forall s2 s1, stm_code s1 = stm_code s2.
Proof. reflexivity. Qed.

Theorem stm_welltyped: welltyped_prog x64typctx stm_code.
Proof. apply cb_welltyped; [exact lk_strim_amd64.welltyped | exact strlen_welltyped]. Qed.

Theorem stm_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R13; R_R14; R_R15] ->
  forall_endstates stm_code (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* memory after the prologue: r12 pushed, then the return address of the strlen call *)
Definition M1 (m:memory) rsp r12 := m [Ⓠ rsp ⊖ 8 := r12] [Ⓠ rsp ⊖ 16 := 0xffffffff8162635a].

(* k bytes are kept: s[k, L) are all white space and s[k-1] (if any) is not *)
Definition trimmed (m:memory) s L k := k <= L /\ (forall j, k <= j -> j < L -> is_space (m Ⓑ[s + j]) = true) /\
  (k = 0 \/ is_space (m Ⓑ[s + (k-1)]) = false).

(* j leading white-space bytes of the kept part s[0, k) are skipped *)
Definition lead (m:memory) s k j := j <= k /\ (forall i, i < j -> is_space (m Ⓑ[s + i]) = true) /\
  (j = k \/ is_space (m Ⓑ[s + j]) = false).

(* strim(s): an empty s is returned unchanged; otherwise trailing white space is cut by writing a
   NUL at s[k], and s + j is returned, j the number of leading white-space bytes of s[0, k) *)
Definition strim_post (m:memory) s L rsp r12 (mem':memory) rax :=
  (L = 0 /\ mem' = M1 m rsp r12 /\ rax = s) \/
  (0 < L /\ exists k j, trimmed m s L k /\ mem' = (M1 m rsp r12) [Ⓑ s + k := 0] /\ lead m s k j /\ rax = s ⊕ j).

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

Lemma nov_ct: forall a n b, ~ overlap 64 ctype_tab 256 a n -> b < 256 -> ~ overlap 64 (ctype_tab + b) 1 a n.
Proof.
  intros a n b NO B [i [k [I [K E]]]]. apply NO. exists (b+i), k. split. lia. split. exact K.
  rewrite <- E. f_equal. lia.
Qed.

Lemma stk8: forall rsp, rsp < 2^64 -> rsp ⊖ 8 = (rsp ⊖ 16) ⊕ 8.
Proof. intros. mlia. Qed.

Lemma ct_set: forall M a len v, ctype_s M -> ~ overlap 64 ctype_tab 256 a len -> ctype_s (setmem 64 LittleE len M a v).
Proof.
  intros M a len v CT NO b B. rewrite getmem_noverlap. apply CT, B. apply nov_ct; assumption.
Qed.

Lemma M1_ct: forall m rsp r12, rsp < 2^64 -> ctype_s m -> ~ overlap 64 ctype_tab 256 (rsp ⊖ 16) 16 -> ctype_s (M1 m rsp r12).
Proof.
  intros m rsp r12 RB CT NO. unfold M1. apply ct_set. apply ct_set. exact CT.
  rewrite stk8 by exact RB. apply nov_sub_r with (lb:=16). exact NO. lia.
  replace (rsp ⊖ 16) with ((rsp ⊖ 16) ⊕ 0) by (clear - RB; mlia). apply nov_sub_r with (lb:=16). exact NO. lia.
Qed.

Lemma M1_byte: forall m rsp r12 s L j, rsp < 2^64 -> ~ overlap 64 s (L+1) (rsp ⊖ 16) 16 -> j <= L ->
  M1 m rsp r12 Ⓑ[s ⊕ j] = m Ⓑ[s ⊕ j].
Proof.
  intros m rsp r12 s L j RB NO J. unfold M1. rewrite !getmem_noverlap. reflexivity.
  rewrite stk8 by exact RB. apply nov_sub_r with (lb:=16). eapply nov_byte; eassumption. lia.
  replace (rsp ⊖ 16) with ((rsp ⊖ 16) ⊕ 0) by (clear - RB; mlia). apply nov_sub_r with (lb:=16). eapply nov_byte; eassumption. lia.
Qed.

Lemma M2_byte: forall m rsp r12 s L K i, rsp < 2^64 -> s + L < 2^64 -> ~ overlap 64 s (L+1) (rsp ⊖ 16) 16 ->
  K <= L -> i <= L -> ((M1 m rsp r12) [Ⓑ s ⊕ K := 0]) Ⓑ[s ⊕ i] = if i =? K then 0 else m Ⓑ[s ⊕ i].
Proof.
  intros m rsp r12 s L K i RB SB NO KL IL. destruct (N.eqb_spec i K) as [->|NE].
  rewrite getmem_setmem by lia. reflexivity.
  rewrite getmem_noverlap. eapply M1_byte; eassumption.
  intros [x [y [X [Y E]]]]. apply NE. assert (x = 0) by lia. assert (y = 0) by lia. subst x y.
  rewrite !N.add_0_r, !N.mod_mod in E by discriminate. rewrite !N.mod_small in E by lia. lia.
Qed.

Lemma M1_slot: forall m rsp r12, rsp < 2^64 -> M1 m rsp r12 Ⓠ[rsp ⊖ 8] = r12 mod 2^64.
Proof.
  intros m rsp r12 RB. unfold M1. rewrite getmem_noverlap. apply getmem_setmem. lia.
  intros [a [b [A [B E]]]]; clear - A B E RB; mlia.
Qed.

Lemma M2_slot: forall m rsp r12 s L K, rsp < 2^64 -> ~ overlap 64 s (L+1) (rsp ⊖ 16) 16 -> K <= L ->
  ((M1 m rsp r12) [Ⓑ s ⊕ K := 0]) Ⓠ[rsp ⊖ 8] = r12 mod 2^64.
Proof.
  intros m rsp r12 s L K RB NO KL. rewrite getmem_noverlap. apply M1_slot, RB.
  intro H. apply overlap_symmetry in H. revert H. rewrite stk8 by exact RB. apply nov_sub_r with (lb:=16). eapply nov_byte; eassumption. lia.
Qed.

Lemma slen_M1: forall m rsp r12 s L, rsp < 2^64 -> ~ overlap 64 s (L+1) (rsp ⊖ 16) 16 -> slen m s L -> slen (M1 m rsp r12) s L.
Proof.
  intros m rsp r12 s L RB NO [NZ Z]. split.
  intros k K. rewrite (M1_byte _ _ _ _ L) by (assumption || lia). apply NZ, K.
  rewrite (M1_byte _ _ _ _ L) by (assumption || lia). exact Z.
Qed.

Lemma space0: is_space 0 = false.
Proof. reflexivity. Qed.

Lemma sx: forall s L j, s + L < 2^64 -> j <= L -> s ⊕ j = s + j.
Proof. intros. apply N.mod_small. lia. Qed.

Lemma ctb: forall (M:memory) a, ctype_s M -> (N.land (M Ⓑ[msub 64 (M Ⓑ[a]) 2112322016]) 32 =? 0) = negb (is_space (M Ⓑ[a])).
Proof. intros M a CT. rewrite ct_addr. apply CT, (getmem_bound _ _ 1 _ _). Qed.

Ltac sp_simpl := repeat match goal with
  | H: negb _ = true |- _ => apply Bool.negb_true_iff in H
  | H: negb _ = false |- _ => apply Bool.negb_false_iff in H end.

Ltac flags H :=
  match type of H with context [if ?a <? ?b then _ else _] => let F := fresh "CF" in destruct (a <? b) eqn:F end;
  match type of H with context [if ?a =? ?b then _ else _] => let F := fresh "ZF" in destruct (a =? b) eqn:F end;
  cbv in H; try discriminate H.

Ltac bools := repeat match goal with
  | H: (_ <? _) = true |- _ => apply N.ltb_lt in H | H: (_ <? _) = false |- _ => apply N.ltb_ge in H
  | H: (_ <=? _) = true |- _ => apply N.leb_le in H | H: (_ <=? _) = false |- _ => apply N.leb_gt in H
  | H: (_ =? _) = true |- _ => apply N.eqb_eq in H | H: (_ =? _) = false |- _ => apply N.eqb_neq in H end.

Definition stm_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff816263aa => true
  | _ => false
  end | _ => false end.

Definition stm_invs (m s L rsp r12:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0xffffffff81626350 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSP = rsp /\ st R_R12 = r12)
  | 0xffffffff81626355 => Some (st V_MEM64 = m [Ⓠ rsp ⊖ 8 := r12] /\ st R_RDI = s /\ st R_R12 = s /\ st R_RSP = rsp ⊖ 8)
  | 0xffffffff81626374 => Some (st V_MEM64 = M1 m rsp r12 /\ st R_R12 = s /\ st R_RSP = rsp ⊖ 8 /\
        exists k, k < L /\ st R_RAX = s ⊕ k /\ forall j, k < j -> j < L -> is_space (m Ⓑ[s + j]) = true)
  | 0xffffffff81626392 => Some (st R_RSP = rsp ⊖ 8 /\ 0 < L /\ exists K, trimmed m s L K /\
        st V_MEM64 = (M1 m rsp r12) [Ⓑ s + K := 0] /\
        exists j, j < K /\ st R_R12 = s ⊕ j /\ forall i, i <= j -> is_space (m Ⓑ[s + i]) = true)
  | 0xffffffff816263aa => Some (strim_post m s L rsp r12 (st V_MEM64) (st R_RAX) /\ st R_RSP = rsp /\ st R_R12 = r12)
  | _ => None
  end | _ => None end.

Theorem stm_correct_lift:
  forall st t st' x' m s L rsp r12
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81626350,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (RDI: st R_RDI = s) (RSP: st R_RSP = rsp) (R12: st R_R12 = r12)
         (SL: slen m s L) (SB: s + L < 2^64) (SP0: 0 < s) (CT: ctype_s m)
         (NO: ~ overlap 64 s (L+1) (rsp ⊖ 16) 16)
         (NCS: ~ overlap 64 ctype_tab 256 s (L+1))
         (NCK: ~ overlap 64 ctype_tab 256 (rsp ⊖ 16) 16),
  satisfies_all stm_code (stm_invs m s L rsp r12) stm_exit ((x',st')::t).
Proof.
  intros.
  assert (RB: rsp < 2^64) by (rewrite <- RSP; apply (MDL R_RSP 64); reflexivity).
  assert (R12B: r12 < 2^64) by (rewrite <- R12; apply (MDL R_R12 64); reflexivity).
  assert (CT1: ctype_s (M1 m rsp r12)) by (apply M1_ct; assumption).
  assert (CT2: forall K, K <= L -> ctype_s ((M1 m rsp r12) [Ⓑ s + K := 0])).
  { intros K KL. apply ct_set. exact CT1. intro H. apply NCS.
    destruct H as [i [k [I [Kk E]]]]. exists i, (K+k). split. exact I. split. lia.
    rewrite E. f_equal. lia. }
  assert (B1: forall j, j <= L -> M1 m rsp r12 Ⓑ[s + j] = m Ⓑ[s + j]).
  { intros j J. pose proof (M1_byte m rsp r12 s L j RB NO J) as H. rewrite (sx s L j SB J) in H. exact H. }
  assert (B2: forall K i, K <= L -> i <= L -> ((M1 m rsp r12) [Ⓑ s + K := 0]) Ⓑ[s + i] = if i =? K then 0 else m Ⓑ[s + i]).
  { intros K i KL IL. pose proof (M2_byte m rsp r12 s L K i RB SB NO KL IL) as H.
    rewrite (sx s L K SB KL), (sx s L i SB IL) in H. exact H. }
  assert (B2ne: forall K i, K <= L -> i <= L -> i <> K -> ((M1 m rsp r12) [Ⓑ s + K := 0]) Ⓑ[s + i] = m Ⓑ[s + i]).
  { intros K i KL IL NE. rewrite B2 by assumption. apply N.eqb_neq in NE. rewrite NE. reflexivity. }
  assert (B2eq: forall K, K <= L -> ((M1 m rsp r12) [Ⓑ s + K := 0]) Ⓑ[s + K] = 0).
  { intros K KL. rewrite B2 by assumption. rewrite N.eqb_refl. reflexivity. }
  assert (B20ne: forall K, K <= L -> K <> 0 -> ((M1 m rsp r12) [Ⓑ s + K := 0]) Ⓑ[s] = m Ⓑ[s]).
  { intros K KL NE. pose proof (B2ne K 0 KL ltac:(lia) ltac:(lia)) as H. rewrite N.add_0_r in H. exact H. }
  assert (B20eq: ((M1 m rsp r12) [Ⓑ s + 0 := 0]) Ⓑ[s] = 0).
  { pose proof (B2eq 0 ltac:(lia)) as H. rewrite N.add_0_r in H at 2. exact H. }
  assert (SLB: forall K, K <= L -> ((M1 m rsp r12) [Ⓑ s + K := 0]) Ⓠ[rsp ⊖ 8] = r12).
  { intros K KL. pose proof (M2_slot m rsp r12 s L K RB NO KL) as H. rewrite (sx s L K SB KL) in H.
    rewrite H. apply N.mod_small, R12B. }
  assert (SLA: M1 m rsp r12 Ⓠ[8 + (rsp ⊖ 16)] = r12).
  { rewrite <- (getmem_mod_l _ _ _ _ (8 + (rsp ⊖ 16))). replace ((8 + (rsp ⊖ 16)) mod 2^64) with (rsp ⊖ 8) by (clear - RB; mlia).
    rewrite M1_slot by exact RB. apply N.mod_small, R12B. }
  apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply stm_welltyped. intro MDL1.
  clear - PRE MDL1 SL SB SP0 CT NO NCS NCK RB R12B CT1 CT2 B1 B2ne B2eq B20ne B20eq SLB SLA. rename t1 into t.
  destruct_inv 64 PRE.
  { destruct PRE as [MEM [RDI [RSP R12]]].
    repeat x64_step. repeat split; try assumption. all: try (f_equal; rewrite ?RSP; mlia). }
  { destruct PRE as [MEM [RDI [R12 RSP]]].
    x64_step.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s3 := S) end.
    apply (models_after_steps _ _ _ _ _ s3 nil _ s1 _ MDL1 stm_welltyped). intro MDL3.
    assert (S3M: s3 V_MEM64 = M1 m rsp r12).
    { unfold s3. repeat first [rewrite update_updated | rewrite update_frame by discriminate]. try rewrite MEM. unfold M1.
      f_equal; try (rewrite ?RSP; mlia). }
    assert (S3R: s3 R_RSP = rsp ⊖ 16).
    { unfold s3. repeat first [rewrite update_updated | rewrite update_frame by discriminate]; try (rewrite ?RSP; mlia). }
    assert (S3R12: s3 R_R12 = s) by (unfold s3; rewrite !update_frame by discriminate; exact R12).
    eapply (call_leaf_ni stm_code lk_strlen_amd64 _ _
              (frame_invs [V_MEM64; R_R12] s3 (strlen_invs (s3 V_MEM64) s L (s3 R_RSP))) strlen_exit).
    - exact stm_callee_sub.
    - intros x st t' EXIT NOCODE. unfold frame_invs.
      assert (G: strlen_invs (s3 V_MEM64) s L (s3 R_RSP) ((Addr x,st)::t') = None).
      { unfold strlen_invs. unfold lk_strlen_amd64 in NOCODE.
        repeat first
        [ reflexivity | discriminate EXIT | discriminate NOCODE
        | match goal with |- context [match ?n with _ => _ end] => destruct n end ]. }
      rewrite G. reflexivity.
    - apply satisfies_all_frame.
      + intros v IN'. repeat destruct IN' as [<-|IN']; [prove_noassign..|destruct IN'].
      + intros t' [x'' s''] START. eapply strlen_correct_lift. exact START. exact MDL3.
        reflexivity. exact RDI. rewrite S3M. apply slen_M1; assumption. reflexivity.
    - intros x st t' NC. unfold stm_invs, stm_exit. unfold lk_strlen_amd64 in NC.
      repeat first
      [ split | reflexivity | (exfalso; apply NC; reflexivity)
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    - intros [[x|i'] st] t'; reflexivity.
    - intros [[x|i'] st] t'; reflexivity.
    - intros x st t' X. unfold strlen_exit in X. addr_cases X; discriminate.
    - split; reflexivity.
    - intros. split; reflexivity.
    - intros a' s' t2 ENTRY' UT PRE.
      unfold get_postcondition in PRE.
      destruct (strlen_exit _) eqn:EX; [|destruct PRE].
      unfold strlen_exit in EX. addr_cases EX.
      all: simpl in PRE; destruct PRE as [[RAX' RSP'] FR].
      all: pose proof (FR V_MEM64 (or_introl eq_refl)) as MEM';
           pose proof (FR R_R12 (or_intror (or_introl eq_refl))) as R12'; clear FR.
      all: assert (RA: s3 V_MEM64 Ⓠ[s3 R_RSP] = 0xffffffff8162635a)
             by (rewrite S3M, S3R; unfold M1; rewrite getmem_setmem by lia; reflexivity).
      all: rewrite S3R12 in R12'.
      all: x64_step; rewrite ?RA; repeat x64_step.
      all: rewrite ?S3M, ?S3R in *.
      all: first
      [ solve [ bools; split; [left; split; [assumption|split; reflexivity] | split; [clear - RB; mlia | exact SLA]] ]
      | solve [ flags BC0; bools; exfalso; clear - CF ZF BC SB SP0; mlia ]
      | solve [ bools; split; [reflexivity|]; split; [reflexivity|]; split; [clear - RB; mlia|];
                exists (L-1); split; [lia|]; split; [clear - SB SP0 BC; mlia | intros j J1 J2; lia] ] ]. }
  { destruct PRE as [MEM [R12 [RSP [k [KL [RAX TS]]]]]].
    repeat x64_step.
    all: try replace (1 + s + k) with (s + (k+1)) in * by lia.
    all: rewrite ?ctb in * by (exact CT1 || (apply CT2; lia)).
    all: sp_simpl.
    all: rewrite ?B1 in * by lia.
    all: rewrite ?B20ne in * by lia.
    all: try first
    [ solve [ split; [right; split; [lia|]; exists (k+1), 0;
                split; [split; [lia|split; [intros j J1 J2; apply TS; lia | right; replace (k+1-1) with k by lia; exact BC]]|];
                split; [reflexivity|];
                split; [split; [lia|split; [intros i I; lia| right; rewrite N.add_0_r; exact BC0]]|];
                rewrite N.add_0_r, N.mod_small by lia; reflexivity
              | split; [reflexivity| apply SLB; lia]] ]
    | solve [ split; [assumption|]; split; [lia|]; exists (k+1);
              split; [split; [lia|split; [intros j J1 J2; apply TS; lia | right; replace (k+1-1) with k by lia; exact BC]]|];
              split; [reflexivity|]; exists 0; split; [lia|]; split; [rewrite N.add_0_r, N.mod_small by lia; reflexivity|];
              intros i I; replace i with 0 by lia; rewrite N.add_0_r; exact BC0 ]
    | solve [ flags BC0; bools; assert (K1: 1 <= k) by (clear - CF ZF SB SP0 KL; mlia);
              split; [reflexivity|]; split; [reflexivity|]; split; [assumption|]; exists (k-1); split; [lia|];
              split; [clear - SB KL K1; mlia|];
              intros j J1 J2; destruct (N.eq_dec j k) as [->|NE]; [exact BC | apply TS; lia] ]
    | solve [ flags BC0; bools; assert (k = 0) by (clear - CF ZF SB SP0 KL; mlia); subst k;
              split; [right; split; [lia|]; exists 0, 0;
                split; [split; [lia|split; [intros j J1 J2; destruct (N.eq_dec j 0) as [->|NE]; [exact BC|apply TS; lia] | left; reflexivity]]|];
                split; [reflexivity|]; split; [split; [lia|split; [intros i I; lia|left; reflexivity]]|];
                rewrite N.add_0_r, N.mod_small by lia; reflexivity
              | split; [reflexivity|apply SLB; lia]] ]
    | solve [ flags BC0; bools; assert (k = 0) by (clear - CF ZF SB SP0 KL; mlia); subst k;
              rewrite B20eq in BC1; cbv in BC1; discriminate BC1 ] ].
    all: flags BC0. all: bools.
    all: assert (K1: 1 <= k) by (clear - CF ZF SB SP0 KL; mlia).
    all: split; [reflexivity|]. all: split; [reflexivity|]. all: split; [assumption|]. all: exists (k-1). all: split; [lia|].
    all: split; [clear - SB KL K1; mlia|].
    all: intros j J1 J2; destruct (N.eq_dec j k) as [->|NE]; [exact BC | apply TS; lia]. }
  { destruct PRE as [RSP [LP [K [TR [MEM [j [JK [R12 LS]]]]]]]].
    assert (KL: K <= L) by apply TR.
    repeat x64_step.
    all: try replace (1 + s + j) with (s + (j+1)) in * by lia.
    all: rewrite ctb in BC by (apply CT2; exact KL).
    all: sp_simpl.
    all: destruct (N.eq_dec (j+1) K) as [EK|NEK];
         [rewrite <- EK in BC; rewrite B2eq in BC by lia | rewrite B2ne in BC by lia].
    all: try first
    [ solve [ cbv in BC; discriminate BC ]
    | solve [ split; [right; split; [exact LP|]; exists K, (j+1); split; [exact TR|]; split; [reflexivity|];
                split; [split; [lia|split; [intros i I; apply LS; lia | first [left; lia | right; exact BC]]]|];
                first [reflexivity | clear - SB KL JK; rewrite (N.mod_small (s+j)) by lia; rewrite N.mod_small by lia; lia]
              | split; [reflexivity|apply SLB; lia]] ]
    | solve [ split; [assumption|]; split; [exact LP|]; exists K; split; [exact TR|]; split; [reflexivity|];
              exists (j+1); split; [lia|];
              split; [first [reflexivity | clear - SB KL JK; rewrite (N.mod_small (s+j)) by lia; rewrite N.mod_small by lia; lia]|];
              intros i I; destruct (N.eq_dec i (j+1)) as [->|NE]; [exact BC|apply LS; lia] ] ]. }
Qed.

Theorem stm_correct:
  forall prog (SUB: stm_code ⊆2 prog)
         st t st' x' m s L rsp r12
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81626350,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (RDI: st R_RDI = s) (RSP: st R_RSP = rsp) (R12: st R_R12 = r12)
         (SL: slen m s L) (SB: s + L < 2^64) (SP0: 0 < s) (CT: ctype_s m)
         (NO: ~ overlap 64 s (L+1) (rsp ⊖ 16) 16)
         (NCS: ~ overlap 64 ctype_tab 256 s (L+1))
         (NCK: ~ overlap 64 ctype_tab 256 (rsp ⊖ 16) 16),
  satisfies_all prog (stm_invs m s L rsp r12) stm_exit ((x',st')::t).
Proof. intros. lift_to_prog stm_code stm_invs stm_correct_lift. Qed.
