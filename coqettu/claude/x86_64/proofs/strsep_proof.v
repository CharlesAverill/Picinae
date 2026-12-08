(* strsep -- extract a token from a string (musl x86_64, C), composed with
   strcspn (and through it strchrnul, strlen, memset)

   SEMANTICS
   ---------
   musl src/string/strsep.c:

       char *strsep(char **str, const char *sep)
       {
           char *s = *str, *end;
           if (!s) return NULL;
           end = s + strcspn(s, sep);
           if ( *end) *end++ = 0;
           else end = 0;
           *str = end;
           return s;
       }

   compiled to PUSH RBP; PUSH RBX; SUB RSP,8; RBX = [RDI]; if RBX = 0 return;
   CALL strcspn; RAX += RBX; RDX = 0; if [RAX] <> 0 then ([RAX] = 0;
   RDX = RAX + 1); [RBP] = RDX; return RBX.  strcspn's contract
   (strcspn_proof.v) is used through call_leaf_ni and is not re-verified.

   SPECIFICATION (man 3 strsep, Linux man-pages 6.9.1)
   --------------------------------------------------
     If *stringp is NULL, the strsep() function returns NULL and does
     nothing else.  Otherwise, this function finds the first token in the
     string *stringp, that is delimited by one of the bytes in the string
     delim.  This token is terminated by overwriting the delimiter with a
     null byte ('\0'), and *stringp is updated to point past the token.  In
     case no delimiter was found, the token is taken to be the entire string
     *stringp, and *stringp is made NULL.
     RETURN VALUE: a pointer to the token, that is, the original value of
     *stringp.

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            strsep at 0x65be8, strcspn at 0x24240 (Ghidra image base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq (tools/ghidra-lifter) with
            --globalAddressing; see programs/strsep_amd64.v etc.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = p (= stringp), RSI = c (= delim); RSP = rsp; DF = 0;
            m = memory; s = m[p] (8 bytes).
            Precondition (strsep_ok): the 8 bytes at p lie outside the 128
            bytes below rsp, and if s <> 0 then s and c are strings lying,
            through their terminators, outside the 128 bytes below rsp
            (str2_ok 128, strpbrk_proof.v).  p may overlap the string s.
   Output:  At the RET (0x165c1f): RAX = s; RSP = rsp; RBX, RBP, R12-R15 are
            unchanged.  If s = 0, nothing outside the 128 bytes below rsp
            changes.  If s <> 0, there is k with s[0..k-1] nonzero and not in
            c (seg, strcspn_proof.v), and either
              s[k] = 0 and memory is m with [p] := 0, or
              s[k] is in c and memory is m with s[k] := 0, then
              [p] := s + k + 1,
            in both cases outside the 128 bytes below rsp.
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.strsep_amd64 CoqEtTu.programs.strcspn_amd64 CoqEtTu.programs.strchrnul_amd64
               CoqEtTu.programs.strlen_amd64 CoqEtTu.programs.memset_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_compose.
Require Import CoqEtTu.proofs.strlen_proof CoqEtTu.proofs.strchrnul_proof CoqEtTu.proofs.memset_proof
               CoqEtTu.proofs.strcspn_proof CoqEtTu.proofs.strpbrk_proof.
Open Scope N.

Definition strsep_program : program := updateall2 strsep_amd64 strcspn_program.

Lemma strsep_program_welltyped: welltyped_prog x64typctx strsep_program.
Proof.
  intros s a. unfold strsep_program, updateall2, updateall.
  destruct (strcspn_program s a) as [[sz q]|] eqn:SC.
    pose proof (strcspn_program_welltyped s a) as WT. rewrite SC in WT. exact WT.
    apply strsep_amd64.welltyped.
Qed.

Definition strsep_ok (m p s c rsp:N) :=
  ~ overlap 64 p 8 (rsp ⊖ 128) 128 /\ (s <> 0 -> str2_ok 128 m s c rsp).

Definition strsep_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x165c1f => true
  | _ => false end | _ => false end.

Definition strsep_post (s0:store) (m p s c:N) (st:store) :=
  st R_RAX = s /\
  (s = 0 -> stack_frame m (st V_MEM64) (s0 R_RSP) 128) /\
  (s <> 0 -> exists k, seg m s c k /\
     ((m Ⓑ[s ⊕ k] = 0 /\ stack_frame (m [Ⓠp := 0]) (st V_MEM64) (s0 R_RSP) 128) \/
      (inset m c (m Ⓑ[s ⊕ k]) /\
       stack_frame (m [Ⓑs ⊕ k := 0] [Ⓠp := s ⊕ k ⊕ 1]) (st V_MEM64) (s0 R_RSP) 128))) /\
  st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st.

Definition strsep_invs (s0:store) (m p s c:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0x165be8 => Some (st V_MEM64 = m /\ st R_RDI = p /\ st R_RSI = c /\ st R_RSP = s0 R_RSP /\
                      st R_DF = 0 /\ callee_saved_eq s0 st)
  | 0x165bfc => Some (st V_MEM64 = m [Ⓠs0 R_RSP ⊖ 8 := s0 R_RBP] [Ⓠs0 R_RSP ⊖ 16 := s0 R_RBX] /\
                      st R_RDI = s /\ st R_RSI = c /\ s <> 0 /\
                      st R_RBX = s /\ st R_RBP = p /\ st R_RSP = s0 R_RSP ⊖ 24 /\ st R_DF = 0 /\
                      st R_R12 = s0 R_R12 /\ st R_R13 = s0 R_R13 /\
                      st R_R14 = s0 R_R14 /\ st R_R15 = s0 R_R15)
  | 0x165c1f => Some (strsep_post s0 m p s c st)
  | _ => None
  end | _ => None end.

(* ---- facts ---- *)

(* identical stores preserve "agrees outside the frame" *)
Lemma stack_frame_same_store: forall m M rsp F len a v, stack_frame m M rsp F ->
  stack_frame (setmem 64 LittleE len m a v) (setmem 64 LittleE len M a v) rsp F.
Proof.
  intros m M rsp F len a v SF b B. rewrite !getmem_1.
  destruct (N.lt_ge_cases (msub 64 b a) len) as [H|H].
  - apply overlap_getbyte_updated. exists 0, (msub 64 b a). split. lia. split. exact H.
    mlia.
  - rewrite !setmem_frame by exact H. rewrite <- !getmem_1 with (e:=LittleE). apply SF, B.
Qed.

Lemma push3_byte: forall (m:memory) a L rsp v1 v2 v3 i,
  ~ overlap 64 a (L + 1) (rsp ⊖ 128) 128 -> i <= L ->
  (m [Ⓠrsp ⊖ 8 := v1] [Ⓠrsp ⊖ 16 := v2] [Ⓠrsp ⊖ 32 := v3]) Ⓑ[a ⊕ i] = m Ⓑ[a ⊕ i].
Proof.
  intros m a L rsp v1 v2 v3 i NOV I. rewrite !getmem_noverlap. reflexivity.
  - intros [p [q [P [Q E]]]]. apply NOV. exists i, (120 + q). split. lia. split. lia. mlia.
  - intros [p [q [P [Q E]]]]. apply NOV. exists i, (112 + q). split. lia. split. lia. mlia.
  - intros [p [q [P [Q E]]]]. apply NOV. exists i, (96 + q). split. lia. split. lia. mlia.
Qed.

Lemma push2_q: forall (m:memory) p rsp v1 v2,
  ~ overlap 64 p 8 (rsp ⊖ 128) 128 ->
  (m [Ⓠrsp ⊖ 8 := v1] [Ⓠrsp ⊖ 16 := v2]) Ⓠ[p] = m Ⓠ[p].
Proof.
  intros m p rsp v1 v2 NOV. rewrite !getmem_noverlap. reflexivity.
  - intros [i [q [P [Q E]]]]. apply NOV. exists i, (120 + q). split. lia. split. lia. mlia.
  - intros [i [q [P [Q E]]]]. apply NOV. exists i, (112 + q). split. lia. split. lia. mlia.
Qed.

Lemma nov128_96: forall a n rsp, ~ overlap 64 a n (rsp ⊖ 128) 128 -> ~ overlap 64 a n (rsp ⊖ 32 ⊖ 96) 96.
Proof.
  intros a n rsp NOV [i [j [I [J E]]]]. apply NOV. exists i, j. split. exact I. split. lia.
  rewrite E. f_equal. f_equal. mlia.
Qed.

Lemma frame128: forall (m M M':memory) rsp, rsp < 2^64 -> stack_frame m M rsp 128 ->
  stack_frame M M' (rsp ⊖ 32) 96 -> stack_frame m M' rsp 128.
Proof. intros m M M' rsp RB F1 F2 b B. rewrite F2 by mlia. apply F1, B. Qed.

Lemma frame128_3: forall (m:memory) rsp v1 v2 v3, rsp < 2^64 ->
  stack_frame m (m [Ⓠrsp ⊖ 8 := v1] [Ⓠrsp ⊖ 16 := v2] [Ⓠrsp ⊖ 32 := v3]) rsp 128.
Proof.
  intros m rsp v1 v2 v3 RB. apply stack_frame_store. lia. reflexivity.
  apply stack_frame_store. lia. reflexivity.
  apply stack_frame_store. lia. reflexivity. apply stack_frame_refl.
Qed.

Lemma frame_q': forall (M M':memory) r a, stack_frame M M' r 96 ->
  (forall a', msub 64 a' a < 8 -> 96 <= msub 64 a' (r ⊖ 96)) -> M' Ⓠ[a] = M Ⓠ[a].
Proof.
  intros M M' r a SF H. apply getmem_frame_mem. intros a' A.
  rewrite <- !getmem_1 with (e:=LittleE). apply SF, H, A.
Qed.

Lemma frame_byte128: forall s0 (M M':memory) x n i, s0 < 2^64 -> stack_frame M M' (s0 ⊖ 32) 96 ->
  ~ overlap 64 x n (s0 ⊖ 128) 128 -> i < n -> M' Ⓑ[x ⊕ i] = M Ⓑ[x ⊕ i].
Proof.
  intros s0 M M' x n i RB SF NOV I. apply SF.
  destruct (N.le_gt_cases 96 (msub 64 (x ⊕ i) (s0 ⊖ 32 ⊖ 96))) as [H|H]. exact H. exfalso.
  apply NOV. exists i, (msub 64 (x ⊕ i) (s0 ⊖ 32 ⊖ 96)). split. exact I. split. lia. mlia.
Qed.

(* a byte (or qword) outside the 128-byte frame does not overlap a slot in it *)
Lemma nov_slot_b: forall a L rsp k i, ~ overlap 64 a (L + 1) (rsp ⊖ 128) 128 -> i <= L ->
  8 <= k <= 128 -> ~ overlap 64 (rsp ⊖ k) 8 (a ⊕ i) 1.
Proof.
  intros a L rsp k i NOV I K [x [y [X [Y E]]]]. apply NOV. exists i, (128 - k + x).
  split. lia. split. lia. mlia.
Qed.

Lemma nov_slot_q: forall p rsp k, ~ overlap 64 p 8 (rsp ⊖ 128) 128 ->
  8 <= k <= 128 -> ~ overlap 64 (rsp ⊖ k) 8 p 8.
Proof.
  intros p rsp k NOV K [x [y [X [Y E]]]]. apply NOV. exists y, (128 - k + x).
  split. lia. split. lia. mlia.
Qed.

Theorem strsep_correct:
  forall prog st t st' x' m p s c
         (STRSEP: prog_subset strsep_amd64 prog) (STRCSPN: prog_subset strcspn_amd64 prog)
         (STRCHRNUL: prog_subset strchrnul_amd64 prog) (STRLEN: prog_subset strlen_amd64 prog)
         (MEMSET: prog_subset memset_amd64 prog)
         (ENTRY: startof t (x',st') = (Addr 0x165be8, st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (P: st R_RDI = p) (C: st R_RSI = c) (DF: st R_DF = 0)
         (SP: m Ⓠ[p] = s) (OK: strsep_ok m p s c (st R_RSP)),
  satisfies_all prog (strsep_invs st m p s c) strsep_exit ((x',st')::t).
Proof.
  intros prog s0 t st' x' m p s c STRSEP STRCSPN STRCHRNUL STRLEN MEMSET ENTRY MDL MEM P C DF SP OK.
  assert (RB: s0 R_RSP < 2^64) by (apply (MDL R_RSP 64); reflexivity).
  assert (RBXB: s0 R_RBX < 2^64) by (apply (MDL R_RBX 64); reflexivity).
  assert (RBPB: s0 R_RBP < 2^64) by (apply (MDL R_RBP 64); reflexivity).
  eapply satisfies_all_pmono with (p1:=strsep_program).
    unfold strsep_program, strcspn_program, strchrnul_program. repeat apply updateall2_lub; assumption.
    intros a s1 t1 EXIT NOCODE. unfold strsep_invs.
    unfold strsep_program, strcspn_program, strchrnul_program, updateall2, updateall in NOCODE.
    repeat first
    [ reflexivity | discriminate EXIT | discriminate NOCODE
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  intros [x1 s1] t1 START. rewrite ENTRY in START.
  clear - s0 m p s c MDL MEM P C DF SP OK RB RBXB RBPB START.
  rename t1 into t. rename s1 into st'. rename x1 into x'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. x64_step. conj_tac. apply callee_saved_eq_refl.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply strsep_program_welltyped. intro MDL1.
  clear - PRE MDL1 OK SP RB RBXB RBPB. rename t1 into t.
  destruct OK as [OVp OKs].
  destruct_inv 64 PRE.
  - destruct PRE as [MEM [Pd [Cd [RSP [DF CS]]]]].
    pose proof CS as (B0 & B1 & B2 & B3 & B4 & B5).
    assert (PQ: (m [Ⓠs0 R_RSP ⊖ 8 := s0 R_RBP] [Ⓠs0 R_RSP ⊖ 16 := s0 R_RBX]) Ⓠ[p] = s)
      by (rewrite push2_q by exact OVp; exact SP).
    repeat x64_step.
    all: rewrite PQ in *.
    + apply N.eqb_eq in BC.
      split. reflexivity. split. intros _. change (2^7) with 128.
      apply stack_frame_store. lia. reflexivity. apply stack_frame_store. lia. reflexivity.
      apply stack_frame_refl.
      split. intro H. contradiction.
      split. apply N.mod_small, RB.
      unfold callee_saved_eq. reg. repeat split; first [apply N.mod_small; sexact | sexact].
    + apply N.eqb_neq in BC. repeat split; first [reflexivity | sexact].
  - (* call strcspn(s, c) *)
    destruct PRE as [MEM [RDI [RSI [SNZ [RBX [RBP [RSP [DF [B2 [B3 [B4 B5]]]]]]]]]]].
    destruct (OKs SNZ) as (Ls & Lc & NS & ZS & NC & ZC & OVs & OVc).
    assert (LsB: Ls < 2^64) by exact (nilfree_bound m s Ls NS ZS).
    x64_step.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s2 := S) end.
    apply (models_after_steps strsep_program _ _ _ _ s2 nil _ s1 t MDL1 strsep_program_welltyped).
    intro MDL2.
    assert (S2M: s2 V_MEM64 = m [Ⓠs0 R_RSP ⊖ 8 := s0 R_RBP] [Ⓠs0 R_RSP ⊖ 16 := s0 R_RBX]
                                [Ⓠs0 R_RSP ⊖ 32 := 0x165c01]) by (unfold s2; reg; sreflexivity).
    assert (S2R: s2 R_RSP = s0 R_RSP ⊖ 32) by (unfold s2; reg; reflexivity).
    assert (AS: forall i, i <= Ls -> s2 V_MEM64 Ⓑ[s ⊕ i] = m Ⓑ[s ⊕ i])
      by (intros i I; rewrite S2M; exact (push3_byte _ _ _ _ _ _ _ _ OVs I)).
    assert (AC: forall i, i <= Lc -> s2 V_MEM64 Ⓑ[c ⊕ i] = m Ⓑ[c ⊕ i])
      by (intros i I; rewrite S2M; exact (push3_byte _ _ _ _ _ _ _ _ OVc I)).
    eapply (call_leaf_ni strsep_program strcspn_program _ _
              (strcspn_invs s2 (s2 V_MEM64) s c) strcspn_exit).
    + apply prog_subset_updateall2.
    + intros a st t' EXIT NOCODE. unfold strcspn_invs.
      unfold strcspn_program, strchrnul_program, updateall2, updateall in NOCODE.
      repeat first
      [ reflexivity | discriminate EXIT | discriminate NOCODE
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    + intros t' [x' s''] START.
      apply strcspn_correct_self; [exact START | exact MDL2 | reflexivity
                                  | unfold s2; reg; exact RDI | unfold s2; reg; exact RSI
                                  | unfold s2; reg; exact DF |].
      exists Ls, Lc. split. intros i I. rewrite AS by lia. apply NS, I.
      split. rewrite AS by lia. exact ZS.
      split. intros i I. rewrite AC by lia. apply NC, I.
      split. rewrite AC by lia. exact ZC.
      rewrite S2R. split; apply nov128_96; assumption.
    + intros a st t' NCD. unfold strsep_invs, strsep_exit.
      unfold strcspn_program, strchrnul_program, updateall2, updateall in NCD.
      repeat first
      [ split | reflexivity | (exfalso; apply NCD; reflexivity)
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    + intros [[a|i] st] t'; reflexivity.
    + intros [[a|i] st] t'; reflexivity.
    + intros a st t' X. unfold strcspn_exit in X. addr_cases X; discriminate.
    + split; reflexivity.
    + intros. split; reflexivity.
    + intros a' s' t2 ENTRY' UT PRE.
      unfold get_postcondition in PRE.
      destruct (strcspn_exit _) eqn:EX; [|destruct PRE].
      unfold strcspn_exit in EX. addr_cases EX.
      simpl in PRE.
      apply (models_after_steps _ _ _ _ _ s' t2 _ s1 t MDL1 strsep_program_welltyped).
      intro MDL3.
      destruct PRE as [[k [RAX [SG END]]] [SF [RSP' CS']]].
      rewrite S2R in SF, RSP'.
      assert (KL: k <= Ls) by exact (seg_len _ m s c k Ls AS ZS SG).
      assert (SGm: seg m s c k) by (apply (seg_agree (s2 V_MEM64) m s c k Lc); [intros i I; apply AS; lia | exact AC | exact ZC | exact SG]).
      rewrite (AS k KL), (inset_agree _ m c Lc _ AC ZC) in END.
      assert (BK: s' V_MEM64 Ⓑ[s ⊕ k] = m Ⓑ[s ⊕ k])
        by (rewrite (frame_byte128 _ _ _ s (Ls + 1) k RB SF OVs) by lia; apply AS, KL).
      assert (RA: s' V_MEM64 Ⓠ[s0 R_RSP ⊖ 32] = 0x165c01)
        by (rewrite (frame_q' _ _ _ _ SF) by (intros a A; mlia); rewrite S2M, getmem_setmem by discriminate; reflexivity).
      assert (F2: stack_frame m (s2 V_MEM64) (s0 R_RSP) 128) by (rewrite S2M; apply frame128_3, RB).
      assert (F3: stack_frame m (s' V_MEM64) (s0 R_RSP) 128) by exact (frame128 _ _ _ _ RB F2 SF).
      destruct CS' as (D0 & D1 & D2 & D3 & D4 & D5).
      unfold s2 in D0, D1, D2, D3, D4, D5.
      rewrite !update_frame in D0, D1, D2, D3, D4, D5 by discriminate.
      assert (Q16: s' V_MEM64 Ⓠ[s0 R_RSP ⊖ 16] = s0 R_RBX)
        by (rewrite (frame_q' _ _ _ _ SF) by (intros a A; mlia); rewrite S2M, getmem_noverlap, getmem_setmem by
              (discriminate || (intros [i [j [I [J E]]]]; mlia)); apply N.mod_small, RBXB).
      assert (Q8: s' V_MEM64 Ⓠ[s0 R_RSP ⊖ 8] = s0 R_RBP)
        by (rewrite (frame_q' _ _ _ _ SF) by (intros a A; mlia); rewrite S2M, getmem_noverlap, getmem_noverlap, getmem_setmem by
              (discriminate || (intros [i [j [I [J E]]]]; mlia)); apply N.mod_small, RBPB).
      assert (NB: forall j, 8 <= j <= 128 -> ~ overlap 64 (s0 R_RSP ⊖ j) 8 (s ⊕ k) 1)
        by (intros j J; exact (nov_slot_b s Ls _ j k OVs KL J)).
      assert (NP: forall j, 8 <= j <= 128 -> ~ overlap 64 (s0 R_RSP ⊖ j) 8 p 8)
        by (intros j J; exact (nov_slot_q p _ j OVp J)).
      assert (BK': s' V_MEM64 Ⓑ[k + s] = m Ⓑ[s ⊕ k])
        by (rewrite <- BK, (N.add_comm k s); symmetry; apply getmem_mod_l).
      x64_step; try rewrite RA; repeat x64_step.
      all: rewrite RBX in *; rewrite RBP in *; rewrite BK' in BC.
      * apply N.eqb_eq in BC.
        split. reflexivity. split. intro H. contradiction.
        split. intros _. exists k. split. exact SGm. left. split. exact BC.
        change (2^7) with 128. apply stack_frame_same_store, F3.
        split. apply N.mod_small, RB.
        unfold callee_saved_eq. reg. rewrite !getmem_noverlap by (apply NP; lia).
        rewrite Q16, Q8, D2, D3, D4, D5. repeat split; sexact.
      * apply N.eqb_neq in BC. destruct END as [Z|IN]. contradiction.
        assert (EQM: forall M:memory, M [Ⓑk + s := 0] [Ⓠp := 1 + k + s] = M [Ⓑs ⊕ k := 0] [Ⓠp := s ⊕ k ⊕ 1]).
        { intro M. rewrite <- (setmem_mod_l _ _ 1 M (k + s)), (N.add_comm k s).
          rewrite <- (setmem_mod_r _ _ 8 _ _ (1 + k + s)), <- (setmem_mod_r _ _ 8 _ _ (s ⊕ k ⊕ 1)).
          f_equal. change (8*8) with 64. mlia. }
        rewrite EQM.
        split. reflexivity. split. intro H. contradiction.
        split. intros _. exists k. split. exact SGm. right. split. exact IN.
        change (2^7) with 128. apply stack_frame_same_store, stack_frame_same_store, F3.
        split. apply N.mod_small, RB.
        unfold callee_saved_eq. reg.
        rewrite !getmem_noverlap by first [apply NP; lia | apply NB; lia].
        rewrite Q16, Q8, D2, D3, D4, D5. repeat split; sexact.
Qed.
