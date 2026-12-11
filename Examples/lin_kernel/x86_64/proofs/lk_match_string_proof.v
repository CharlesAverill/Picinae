(* match_string -- Searches a string array for a matching string
   (Linux 6.18.67, lib/string_helpers.c:923, x86_64)

   SEMANTICS
   ---------
   Searches a string array for a matching string. match_string(array, n, string) scans
   array[0..n) and stops early at the first NULL entry (n = -1 covers NULL-terminated
   arrays). It returns the index of the first element that strcmp reports equal to string,
   or -EINVAL (0xffffffea in EAX) if there is none. It calls strcmp once per element.

   SPECIFICATION (see ../POSTCONDITIONS.md, "match_string")
   --------------------------------------------------
   kernel-doc at lib/string_helpers.c:907: index of a matching string in the array, or
   -EINVAL. Proved (ms_post): either RAX = i, the least i < n with elements 0..i non-NULL
   and elt i equal to s as C strings (streq), or RAX = 0xffffffea and no non-NULL-prefix
   element below n equals s. Composed with the strcmp proof through call_leaf_ni, with frame
   [V_MEM64; RBX; RBP; R12; R13].

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol match_string at 0xffffffff816261b0 (77 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_match_string_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   RDI = array, RSI = n, RDX = string; result in RAX. Pre: slen m s Ls; every scanned
   element i (array words below n with a non-NULL prefix) has slen (lens i) and index + 1 <
   2^31 (the loop counter is 32-bit); the array words, elements and s are disjoint from the
   40 bytes below rsp. Callee-saved RBX, RBP, R12, R13 are restored.
   Proof:
     61b0 entry; 61ce the CALL to strcmp for element i (loop cutpoint); exit 61fc (the RET).
   mst_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_match_string_amd64 lk_strcmp_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List FunctionalExtensionality.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common amd64_cstring.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_compose lk_strcmp_proof.
Open Scope N.


Definition mst_code := updateall2 lk_match_string_amd64 lk_strcmp_amd64.

Lemma mst_disj: forall s a, lk_match_string_amd64 s a <> None -> lk_strcmp_amd64 s a = None.
Proof.
  intros s a H. destruct (lk_match_string_amd64 s a) eqn:L; [|contradiction]. clear H. revert L.
  unfold lk_match_string_amd64.
  repeat first [ discriminate | match goal with |- context [match ?n with _ => _ end] => destruct n end ];
  intros; reflexivity.
Qed.

Lemma mst_callee_sub: prog_subset lk_strcmp_amd64 mst_code.
Proof. apply prog_subset_updateall2. Qed.

Theorem mst_nwc: forall s2 s1, mst_code s1 = mst_code s2.
Proof. reflexivity. Qed.

Theorem mst_welltyped: welltyped_prog x64typctx mst_code.
Proof. apply cb_welltyped; [exact lk_match_string_amd64.welltyped | exact strcmp_welltyped]. Qed.

Theorem mst_preserves_callee_saved:
  forall v, In v [R_R14; R_R15] ->
  forall_endstates mst_code (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* the strings at a and b are equal *)
Definition streq (m:memory) a b := exists K, same m a b K /\ m Ⓑ[a ⊕ K] = 0 /\ m Ⓑ[b ⊕ K] = 0.

(* element i of the array *)
Definition elt (m:memory) arr i := m Ⓠ[arr ⊕ 8*i].

(* elements 0..i are all non-NULL *)
Definition nonnull (m:memory) arr i := forall j, j <= i -> elt m arr j <> 0.

(* match_string(array, n, string): the index of the first element equal to string, scanning
   while the elements are non-NULL and below n; otherwise -EINVAL *)
Definition ms_post (m:memory) arr n s rax :=
  (exists i, i < n /\ rax = i /\ nonnull m arr i /\ streq m (elt m arr i) s /\
             forall j, j < i -> ~ streq m (elt m arr j) s) \/
  (rax = 0xffffffea /\ forall i, i < n -> nonnull m arr i -> ~ streq m (elt m arr i) s).

(* strcmp's result, read in a memory M that agrees with m on both strings, is 0 iff they are equal in m *)
Lemma strcmp_streq: forall (m M:memory) a b La Lb v, slen m a La -> slen m b Lb ->
  (forall j, j <= La -> M Ⓑ[a ⊕ j] = m Ⓑ[a ⊕ j]) -> (forall j, j <= Lb -> M Ⓑ[b ⊕ j] = m Ⓑ[b ⊕ j]) ->
  strcmp_post M a b v -> (v = 0 <-> streq m a b).
Proof.
  intros m M a b La Lb v [NZA ZA] [NZB ZB] HA HB [K [SM C]].
  assert (KA: K <= La).
  { apply N.nlt_ge. intro LT. destruct (SM La LT) as [_ X]. apply X. rewrite HA by lia. exact ZA. }
  assert (KB: K <= Lb).
  { apply N.nlt_ge. intro LT. destruct (SM Lb LT) as [E X]. apply X. rewrite E, HB by lia. exact ZB. }
  assert (SMm: same m a b K).
  { intros j J. rewrite <- HA, <- HB by lia. apply SM, J. }
  destruct C as [[E [Z V]] | [NE V]].
  - split; intro H; [|exact V].
    exists K. split. exact SMm. rewrite <- HA, <- HB by lia. split. exact Z. rewrite <- E. exact Z.
  - split; intro H.
    + exfalso. rewrite H in V. destruct (_ <? _); discriminate.
    + exfalso. destruct H as [K' [S' [Z1 Z2]]].
      destruct (N.lt_trichotomy K' K) as [LT|[EQ|GT]].
      * destruct (SMm K' LT) as [_ X]. contradiction.
      * subst K'. apply NE. rewrite HA, HB by lia. congruence.
      * destruct (S' K GT) as [E _]. apply NE. rewrite HA, HB by lia. exact E.
Qed.

Section Spec.
Variables (m:memory) (arr n s Ls rsp:N) (lens: N -> N).

(* what match_string and strcmp read: the array words, the non-NULL elements up to their NUL, and s *)
Definition AR (M:memory) :=
  (forall i, i < n -> (forall j, j < i -> elt m arr j <> 0) -> M Ⓠ[arr ⊕ 8*i] = m Ⓠ[arr ⊕ 8*i]) /\
  (forall i j, i < n -> nonnull m arr i -> j <= lens i -> M Ⓑ[elt m arr i ⊕ j] = m Ⓑ[elt m arr i ⊕ j]) /\
  (forall j, j <= Ls -> M Ⓑ[s ⊕ j] = m Ⓑ[s ⊕ j]).
End Spec.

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

Lemma AR_set: forall m arr n s Ls lens M a len v, AR m arr n s Ls lens M ->
  (forall i, i < n -> (forall j, j < i -> elt m arr j <> 0) -> ~ overlap 64 (arr ⊕ 8*i) 8 a len) ->
  (forall i, i < n -> nonnull m arr i -> ~ overlap 64 (elt m arr i) (lens i + 1) a len) ->
  ~ overlap 64 s (Ls+1) a len ->
  AR m arr n s Ls lens (setmem 64 LittleE len M a v).
Proof.
  intros m arr n s Ls lens M a len v [A [B C]] NA NE NS. split; [|split].
  - intros i I P. rewrite getmem_noverlap. apply A; assumption. apply NA; assumption.
  - intros i j I Z J. rewrite getmem_noverlap. apply B; assumption. eapply nov_byte. apply NE; assumption. exact J.
  - intros j J. rewrite getmem_noverlap. apply C, J. eapply nov_byte; eassumption.
Qed.

Lemma AR_refl: forall m arr n s Ls lens, AR m arr n s Ls lens m.
Proof. intros. split; [|split]; intros; reflexivity. Qed.

Lemma AR_stk: forall m arr n s Ls lens rsp M a v o,
  (forall i, i < n -> (forall j, j < i -> elt m arr j <> 0) -> ~ overlap 64 (arr ⊕ 8*i) 8 (rsp ⊖ 40) 40) ->
  (forall i, i < n -> nonnull m arr i -> ~ overlap 64 (elt m arr i) (lens i + 1) (rsp ⊖ 40) 40) ->
  ~ overlap 64 s (Ls+1) (rsp ⊖ 40) 40 ->
  AR m arr n s Ls lens M -> a = (rsp ⊖ 40) ⊕ o -> o + 8 <= 40 ->
  AR m arr n s Ls lens (setmem 64 LittleE 8 M a v).
Proof.
  intros m arr n s Ls lens rsp M a v o NA NE NS H A O. subst a. apply AR_set. exact H.
  intros i I P. apply nov_sub_r with (lb:=40). apply NA; assumption. exact O.
  intros i I Z. apply nov_sub_r with (lb:=40). apply NE; assumption. exact O.
  apply nov_sub_r with (lb:=40). exact NS. exact O.
Qed.

Lemma AR_elt: forall m arr n s Ls lens M i, AR m arr n s Ls lens M -> i < n -> (forall j, j < i -> elt m arr j <> 0) ->
  M Ⓠ[arr + i*8] = elt m arr i.
Proof.
  intros m arr n s Ls lens M i [A _] I P. unfold elt. rewrite <- A by assumption.
  rewrite <- (getmem_mod_l _ _ _ _ (arr + i*8)). f_equal. f_equal. lia.
Qed.

Lemma AR_slen: forall m arr n s Ls lens M i, AR m arr n s Ls lens M -> i < n -> nonnull m arr i ->
  slen m (elt m arr i) (lens i) -> slen M (elt m arr i) (lens i).
Proof.
  intros m arr n s Ls lens M i [_ [B _]] I Z [NZ ZZ]. split.
  intros k K. rewrite B by (assumption || lia). apply NZ, K.
  rewrite B by (assumption || lia). exact ZZ.
Qed.

Ltac arstk r h off := apply AR_stk with (rsp:=r) (o:=off); [assumption|assumption|assumption| |clear - h; mlia|lia].

Ltac bools := repeat match goal with
  | H: (_ <? _) = true |- _ => apply N.ltb_lt in H | H: (_ <? _) = false |- _ => apply N.ltb_ge in H
  | H: (_ =? _) = true |- _ => apply N.eqb_eq in H | H: (_ =? _) = false |- _ => apply N.eqb_neq in H end.

Definition mst_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff816261fc => true
  | _ => false
  end | _ => false end.

Definition mst_invs (m arr n s Ls rsp rbx rbp r12 r13:N) (lens: N -> N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0xffffffff816261b0 => Some (st V_MEM64 = m /\ st R_RDI = arr /\ st R_RSI = n /\ st R_RDX = s /\ st R_RSP = rsp /\
                            st R_RBX = rbx /\ st R_RBP = rbp /\ st R_R12 = r12 /\ st R_R13 = r13)
  | 0xffffffff816261ce => Some (AR m arr n s Ls lens (st V_MEM64) /\
                            st V_MEM64 Ⓠ[rsp ⊖ 8] = r13 /\ st V_MEM64 Ⓠ[rsp ⊖ 16] = r12 /\
                            st V_MEM64 Ⓠ[rsp ⊖ 24] = rbp /\ st V_MEM64 Ⓠ[rsp ⊖ 32] = rbx /\
                            st R_RSP = rsp ⊖ 32 /\ st R_RBP = arr /\ st R_RBX = n /\ st R_R13 = s /\ st R_RSI = s /\
                            exists i, i < n /\ st R_R12 = i /\ st R_RDI = elt m arr i /\ nonnull m arr i /\
                                      forall j, j < i -> ~ streq m (elt m arr j) s)
  | 0xffffffff816261fc => Some (ms_post m arr n s (st R_RAX) /\ st R_RSP = rsp /\
                            st R_RBX = rbx /\ st R_RBP = rbp /\ st R_R12 = r12 /\ st R_R13 = r13)
  | _ => None
  end | _ => None end.

Theorem mst_correct_lift:
  forall st t st' x' m arr n s Ls rsp rbx rbp r12 r13 lens
         (ENTRY: startof t (x',st') = (Addr 0xffffffff816261b0,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (RDI: st R_RDI = arr) (RSI: st R_RSI = n) (RDX: st R_RDX = s) (RSP: st R_RSP = rsp)
         (RBX: st R_RBX = rbx) (RBP: st R_RBP = rbp) (R12: st R_R12 = r12) (R13: st R_R13 = r13)
         (NB: forall i, i < n -> nonnull m arr i -> i + 1 < 2^31) (SLS: slen m s Ls)
         (ES: forall i, i < n -> nonnull m arr i -> slen m (elt m arr i) (lens i))
         (NA: forall i, i < n -> (forall j, j < i -> elt m arr j <> 0) -> ~ overlap 64 (arr ⊕ 8*i) 8 (rsp ⊖ 40) 40)
         (NE: forall i, i < n -> nonnull m arr i -> ~ overlap 64 (elt m arr i) (lens i + 1) (rsp ⊖ 40) 40)
         (NS: ~ overlap 64 s (Ls+1) (rsp ⊖ 40) 40),
  satisfies_all mst_code (mst_invs m arr n s Ls rsp rbx rbp r12 r13 lens) mst_exit ((x',st')::t).
Proof.
  intros.
  assert (RB: rsp < 2^64) by (rewrite <- RSP; apply (MDL R_RSP 64); reflexivity).
  apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply mst_welltyped. intro MDL1.
  clear - PRE MDL1 NB SLS ES NA NE NS RB. rename t1 into t.
  destruct_inv 64 PRE.
  { destruct PRE as [MEM [RDI [RSI [RDX [RSP [RBX [RBP [R12 R13]]]]]]]].
    assert (AR4: AR m arr n s Ls lens (m [Ⓠ rsp ⊖ 8 := r13] [Ⓠ rsp ⊖ 16 := r12] [Ⓠ rsp ⊖ 24 := rbp] [Ⓠ rsp ⊖ 32 := rbx])).
    { arstk rsp RB 8. arstk rsp RB 16. arstk rsp RB 24. arstk rsp RB 32. apply AR_refl. }
    repeat x64_step.
    all: bools.
    - split; [|repeat split]. right. split. reflexivity. intros i I. lia.
    - assert (E0: elt m arr 0 = 0).
      { rewrite <- (AR_elt _ _ _ _ _ _ _ 0 AR4) by (lia || (intros j J; lia)). rewrite N.mul_0_l, N.add_0_r. exact BC0. }
      split; [|repeat split]. right. split. reflexivity. intros i I NN. exfalso. apply (NN 0). lia. exact E0.
    - assert (E0: (m [Ⓠ rsp ⊖ 8 := r13] [Ⓠ rsp ⊖ 16 := r12] [Ⓠ rsp ⊖ 24 := rbp] [Ⓠ rsp ⊖ 32 := rbx]) Ⓠ[arr] = elt m arr 0).
      { rewrite <- (AR_elt _ _ _ _ _ _ _ 0 AR4) by (lia || (intros j J; lia)). rewrite N.mul_0_l, N.add_0_r. reflexivity. }
      rewrite E0 in *. split; [exact AR4|]. repeat split.
      exists 0. split; [lia|]. split; [reflexivity|]. split; [reflexivity|].
      split; [intros j J; replace j with 0 by lia; exact BC0 | intros j J; lia]. }
  { destruct PRE as [AR1 [SL8 [SL16 [SL24 [SL32 [RSP [RBP [RBX [R13 [RSI [i [IN [R12 [RDI [NN NWM]]]]]]]]]]]]]]].
    pose proof (ES i IN NN) as SLi.
    pose proof (NB i IN NN) as IB.
    x64_step.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s3 := S) end.
    apply (models_after_steps _ _ _ _ _ s3 nil _ s1 _ MDL1 mst_welltyped). intro MDL3.
    assert (S3M: s3 V_MEM64 = s1 V_MEM64 [Ⓠ rsp ⊖ 40 := 0xffffffff816261d3]).
    { unfold s3. repeat first [rewrite update_updated | rewrite update_frame by discriminate]. f_equal; try (rewrite ?RSP; mlia). }
    assert (S3R: s3 R_RSP = rsp ⊖ 40).
    { unfold s3. repeat first [rewrite update_updated | rewrite update_frame by discriminate]; try (rewrite ?RSP; mlia). }
    assert (S3RBX: s3 R_RBX = n) by (unfold s3; rewrite !update_frame by discriminate; exact RBX).
    assert (S3RBP: s3 R_RBP = arr) by (unfold s3; rewrite !update_frame by discriminate; exact RBP).
    assert (S3R12: s3 R_R12 = i) by (unfold s3; rewrite !update_frame by discriminate; exact R12).
    assert (S3R13: s3 R_R13 = s) by (unfold s3; rewrite !update_frame by discriminate; exact R13).
    assert (AR3: AR m arr n s Ls lens (s3 V_MEM64)).
    { rewrite S3M. arstk rsp RB 0. exact AR1. }
    assert (SLOTS: s3 V_MEM64 Ⓠ[rsp ⊖ 8] = r13 /\ s3 V_MEM64 Ⓠ[rsp ⊖ 16] = r12 /\
                   s3 V_MEM64 Ⓠ[rsp ⊖ 24] = rbp /\ s3 V_MEM64 Ⓠ[rsp ⊖ 32] = rbx).
    { rewrite S3M. repeat split; rewrite getmem_noverlap; try assumption;
      intros [a [b [A [B E]]]]; clear - A B E RB; mlia. }
    destruct SLOTS as [T8 [T16 [T24 T32]]].
    eapply (call_leaf_ni mst_code lk_strcmp_amd64 _ _
              (frame_invs [V_MEM64; R_RBX; R_RBP; R_R12; R_R13] s3
                 (strcmp_invs (s3 V_MEM64) (elt m arr i) s (lens i) (s3 R_RSP))) strcmp_exit).
    - exact mst_callee_sub.
    - intros x st t' EXIT NOCODE. unfold frame_invs.
      assert (G: strcmp_invs (s3 V_MEM64) (elt m arr i) s (lens i) (s3 R_RSP) ((Addr x,st)::t') = None).
      { unfold strcmp_invs. unfold lk_strcmp_amd64 in NOCODE.
        repeat first
        [ reflexivity | discriminate EXIT | discriminate NOCODE
        | match goal with |- context [match ?n with _ => _ end] => destruct n end ]. }
      rewrite G. reflexivity.
    - apply satisfies_all_frame.
      + intros v IN'. repeat destruct IN' as [<-|IN']; [prove_noassign..|destruct IN'].
      + intros t' [x'' s''] START. eapply strcmp_correct_lift. exact START. exact MDL3.
        reflexivity. exact RDI. exact RSI. reflexivity.
        eapply AR_slen; [exact AR3 | exact IN | exact NN | exact SLi].
    - intros x st t' NC. unfold mst_invs, mst_exit. unfold lk_strcmp_amd64 in NC.
      repeat first
      [ split | reflexivity | (exfalso; apply NC; reflexivity)
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    - intros [[x|i'] st] t'; reflexivity.
    - intros [[x|i'] st] t'; reflexivity.
    - intros x st t' X. unfold strcmp_exit in X. addr_cases X; discriminate.
    - split; reflexivity.
    - intros. split; reflexivity.
    - intros a' s' t2 ENTRY' UT PRE.
      unfold get_postcondition in PRE.
      destruct (strcmp_exit _) eqn:EX; [|destruct PRE].
      unfold strcmp_exit in EX. addr_cases EX.
      all: simpl in PRE; destruct PRE as [[SP RSP'] FR].
      all: pose proof (FR V_MEM64 (or_introl eq_refl)) as MEM';
           pose proof (FR R_RBX (or_intror (or_introl eq_refl))) as RBX';
           pose proof (FR R_RBP (or_intror (or_intror (or_introl eq_refl)))) as RBP';
           pose proof (FR R_R12 (or_intror (or_intror (or_intror (or_introl eq_refl))))) as R12';
           pose proof (FR R_R13 (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl)))))) as R13'; clear FR.
      all: assert (RA: s3 V_MEM64 Ⓠ[s3 R_RSP] = 0xffffffff816261d3)
             by (rewrite S3M, S3R, getmem_setmem by lia; reflexivity).
      all: rewrite S3RBX in RBX'; rewrite S3RBP in RBP'; rewrite S3R12 in R12'; rewrite S3R13 in R13'.
      all: pose proof (strcmp_streq m (s3 V_MEM64) _ _ _ _ _ SLi SLS
                         (fun j J => proj1 (proj2 AR3) i j IN NN J) (proj2 (proj2 AR3)) SP) as EQV.
      all: x64_step; rewrite ?RA; repeat x64_step.
      all: assert (V32: s' R_RAX < 2^32)
             by (clear - SP; destruct SP as [K [_ [[_ [_ V]]|[_ V]]]]; rewrite V; try reflexivity; destruct (_ <? _); reflexivity).
      all: assert (I32: i < 2^32) by (apply N.lt_trans with (2^31); [clear - IB; lia|reflexivity]).
      all: assert (M1: (1 + i) mod 2^32 = i + 1)
             by (rewrite N.add_comm; apply N.mod_small; apply N.lt_trans with (2^31); [exact IB|reflexivity]).
      all: assert (SC: scast 32 64 (((1 + i) mod 2^32 >> 0) mod 2^32) = i + 1)
             by (rewrite M1, N.shiftr_0_r, (N.mod_small (i+1)) by (apply N.lt_trans with (2^31); [exact IB|reflexivity]);
                 apply scast_32_64_small; exact IB).
      all: rewrite ?SC in *; rewrite ?M1; rewrite ?(N.mod_small i) by exact I32; rewrite ?S3R.
      all: bools.
      all: try rewrite N.mod_small in BC by exact V32.
      all: assert (U: s3 V_MEM64 Ⓠ[8 + (rsp ⊖ 40)] = rbx /\ s3 V_MEM64 Ⓠ[16 + (rsp ⊖ 40)] = rbp /\
                      s3 V_MEM64 Ⓠ[24 + (rsp ⊖ 40)] = r12 /\ s3 V_MEM64 Ⓠ[32 + (rsp ⊖ 40)] = r13)
             by (split; [|split; [|split]];
                 [ rewrite <- (getmem_mod_l _ _ _ _ (8 + (rsp ⊖ 40)));
                   replace ((8 + (rsp ⊖ 40)) mod 2^64) with (rsp ⊖ 32) by (clear - RB; mlia); exact T32
                 | rewrite <- (getmem_mod_l _ _ _ _ (16 + (rsp ⊖ 40)));
                   replace ((16 + (rsp ⊖ 40)) mod 2^64) with (rsp ⊖ 24) by (clear - RB; mlia); exact T24
                 | rewrite <- (getmem_mod_l _ _ _ _ (24 + (rsp ⊖ 40)));
                   replace ((24 + (rsp ⊖ 40)) mod 2^64) with (rsp ⊖ 16) by (clear - RB; mlia); exact T16
                 | rewrite <- (getmem_mod_l _ _ _ _ (32 + (rsp ⊖ 40)));
                   replace ((32 + (rsp ⊖ 40)) mod 2^64) with (rsp ⊖ 8) by (clear - RB; mlia); exact T8 ]).
      all: try first
      [ solve [ split; [ left; exists i; split; [exact IN|split; [reflexivity|split; [exact NN|split; [apply EQV; exact BC|exact NWM]]]]
                       | split; [clear - RB; mlia|exact U] ] ]
      | solve [ split; [ right; split; [reflexivity|]; intros i' I' NN';
                         destruct (N.lt_trichotomy i' i) as [LT|[EQ|GT]];
                         [ exact (NWM i' LT)
                         | subst i'; intro H; apply BC; apply EQV; exact H
                         | first [ exfalso; clear - BC0 I' GT; lia
                                 | exfalso; apply (NN' (i+1)); [clear - GT; lia|];
                                   rewrite <- (AR_elt _ _ _ _ _ _ _ (i+1) AR3 BC0) by (intros j J; apply (NN j); clear - J; lia);
                                   exact BC1 ] ]
                       | split; [clear - RB; mlia|exact U] ] ]
      | solve [ split; [exact AR3|]; split; [exact T8|]; split; [exact T16|]; split; [exact T24|]; split; [exact T32|];
                split; [clear - RB; mlia|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|];
                exists (i+1); split; [exact BC0|]; split; [reflexivity|];
                split; [ apply (AR_elt _ _ _ _ _ _ _ (i+1) AR3 BC0); intros j J; apply (NN j); clear - J; lia |];
                split;
                [ intros j J; destruct (N.eq_dec j (i+1)) as [->|NE'];
                  [ rewrite <- (AR_elt _ _ _ _ _ _ _ (i+1) AR3 BC0) by (intros j J; apply (NN j); clear - J; lia); exact BC1
                  | apply (NN j); clear - J NE'; lia ]
                | intros j J; destruct (N.eq_dec j i) as [->|NE'];
                  [ intro H; apply BC; apply EQV; exact H
                  | apply NWM; clear - J NE'; lia ] ] ] ].
      all: split; [exact AR3|]. all: split; [exact T8|]. all: split; [exact T16|].
      all: split; [exact T24|]. all: split; [exact T32|].
      all: split; [clear - RB; mlia|].
      all: split; [reflexivity|]. all: split; [reflexivity|]. all: split; [reflexivity|]. all: split; [reflexivity|].
      all: exists (i+1). all: split; [exact BC0|]. all: split; [reflexivity|].
      all: split; [ apply (AR_elt _ _ _ _ _ _ _ (i+1) AR3 BC0); intros j J; apply (NN j); clear - J; lia |].
      all: split.
      all: intros j J.
      all: try (destruct (N.eq_dec j (i+1)) as [->|NE'];
                [ rewrite <- (AR_elt _ _ _ _ _ _ _ (i+1) AR3 BC0) by (intros j2 J2; apply (NN j2); clear - J2; lia); exact BC1
                | apply (NN j); clear - J NE'; lia ]).
      all: destruct (N.eq_dec j i) as [->|NE'].
      all: try (intro H; apply BC; apply EQV; exact H).
      all: apply NWM; clear - J NE'; lia. }
Qed.

Theorem mst_correct:
  forall prog (SUB: mst_code ⊆2 prog)
         st t st' x' m arr n s Ls rsp rbx rbp r12 r13 lens
         (ENTRY: startof t (x',st') = (Addr 0xffffffff816261b0,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (RDI: st R_RDI = arr) (RSI: st R_RSI = n) (RDX: st R_RDX = s) (RSP: st R_RSP = rsp)
         (RBX: st R_RBX = rbx) (RBP: st R_RBP = rbp) (R12: st R_R12 = r12) (R13: st R_R13 = r13)
         (NB: forall i, i < n -> nonnull m arr i -> i + 1 < 2^31) (SLS: slen m s Ls)
         (ES: forall i, i < n -> nonnull m arr i -> slen m (elt m arr i) (lens i))
         (NA: forall i, i < n -> (forall j, j < i -> elt m arr j <> 0) -> ~ overlap 64 (arr ⊕ 8*i) 8 (rsp ⊖ 40) 40)
         (NE: forall i, i < n -> nonnull m arr i -> ~ overlap 64 (elt m arr i) (lens i + 1) (rsp ⊖ 40) 40)
         (NS: ~ overlap 64 s (Ls+1) (rsp ⊖ 40) 40),
  satisfies_all prog (mst_invs m arr n s Ls rsp rbx rbp r12 r13 lens) mst_exit ((x',st')::t).
Proof. intros. lift_to_prog mst_code mst_invs mst_correct_lift. Qed.
