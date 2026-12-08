(* strpbrk -- locate the first byte of a set (musl x86_64, C), composed with
   strcspn (and through it strchrnul, strlen, memset)

   SEMANTICS
   ---------
   musl src/string/strpbrk.c:

       char *strpbrk(const char *s, const char *b)
       {
           s += strcspn(s, b);
           return *s ? (char * )s : 0;
       }

   compiled to PUSH RBX; CALL strcspn; RAX += s; POP RBX; CMP [RAX],0;
   CMOVZ RAX,0.  strcspn's contract (strcspn_proof.v) is used through
   call_leaf_ni and is not re-verified here.

   SPECIFICATION (man 3 strpbrk, Linux man-pages 6.9.1)
   ---------------------------------------------------
     The strpbrk() function locates the first occurrence in the string s of
     any of the bytes in the string accept.
     RETURN VALUE: a pointer to the byte in s that matches one of the bytes
     in accept, or NULL if no such byte is found.

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            strpbrk at 0x65bab, strcspn at 0x24240 (Ghidra image base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq (tools/ghidra-lifter) with
            --globalAddressing; see programs/strpbrk_amd64.v etc.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = s, RSI = c (accept); RSP = rsp; DF = 0; m = memory.
            Precondition (str2_ok 112): s and c are strings lying, through
            their terminators, outside the 112 bytes below rsp.
   Output:  At the RET (0x165bc1): there is k with s[0..k-1] nonzero and not
            in c (seg, strcspn_proof.v), and either s[k] = 0 and RAX = 0, or
            s[k] is in c and RAX = s + k.  Nothing outside the 112 bytes below
            rsp changes; RSP = rsp; RBX, RBP, R12-R15 are unchanged.
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.strpbrk_amd64 CoqEtTu.programs.strcspn_amd64 CoqEtTu.programs.strchrnul_amd64
               CoqEtTu.programs.strlen_amd64 CoqEtTu.programs.memset_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_compose.
Require Import CoqEtTu.proofs.strlen_proof CoqEtTu.proofs.strchrnul_proof CoqEtTu.proofs.memset_proof
               CoqEtTu.proofs.strcspn_proof.
Open Scope N.

Definition strpbrk_program : program := updateall2 strpbrk_amd64 strcspn_program.

Lemma strpbrk_program_welltyped: welltyped_prog x64typctx strpbrk_program.
Proof.
  intros s a. unfold strpbrk_program, updateall2, updateall.
  destruct (strcspn_program s a) as [[sz q]|] eqn:SC.
    pose proof (strcspn_program_welltyped s a) as WT. rewrite SC in WT. exact WT.
    apply strpbrk_amd64.welltyped.
Qed.

(* s and c are strings outside the F bytes below rsp *)
Definition str2_ok (F m s c rsp:N) :=
  exists Ls Lc, nilfree m s Ls /\ m Ⓑ[s ⊕ Ls] = 0 /\ nilfree m c Lc /\ m Ⓑ[c ⊕ Lc] = 0 /\
    ~ overlap 64 s (Ls + 1) (rsp ⊖ F) F /\ ~ overlap 64 c (Lc + 1) (rsp ⊖ F) F.

Definition strpbrk_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x165bc1 => true
  | _ => false end | _ => false end.

Definition strpbrk_post (s0:store) (m s c:N) (st:store) :=
  (exists k, seg m s c k /\
     ((m Ⓑ[s ⊕ k] = 0 /\ st R_RAX = 0) \/ (inset m c (m Ⓑ[s ⊕ k]) /\ st R_RAX = s ⊕ k))) /\
  stack_frame m (st V_MEM64) (s0 R_RSP) 112 /\ st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st.

Definition strpbrk_invs (s0:store) (m s c:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0x165bab => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSI = c /\ st R_RSP = s0 R_RSP /\
                      st R_DF = 0 /\ callee_saved_eq s0 st)
  | 0x165baf => Some (st V_MEM64 = m [Ⓠs0 R_RSP ⊖ 8 := s0 R_RBX] /\ st R_RDI = s /\ st R_RSI = c /\
                      st R_RBX = s /\ st R_RSP = s0 R_RSP ⊖ 8 /\ st R_DF = 0 /\
                      st R_RBP = s0 R_RBP /\ st R_R12 = s0 R_R12 /\ st R_R13 = s0 R_R13 /\
                      st R_R14 = s0 R_R14 /\ st R_R15 = s0 R_R15)
  | 0x165bc1 => Some (strpbrk_post s0 m s c st)
  | _ => None
  end | _ => None end.

Ltac reg := repeat first [rewrite update_updated | rewrite update_frame by discriminate].

(* ---- facts ---- *)

Lemma push2_byte: forall (m:memory) a L rsp v1 v2 i,
  ~ overlap 64 a (L + 1) (rsp ⊖ 112) 112 -> i <= L ->
  (m [Ⓠrsp ⊖ 8 := v1] [Ⓠrsp ⊖ 16 := v2]) Ⓑ[a ⊕ i] = m Ⓑ[a ⊕ i].
Proof.
  intros m a L rsp v1 v2 i NOV I. rewrite !getmem_noverlap. reflexivity.
  - intros [p [q [P [Q E]]]]. apply NOV. exists i, (104 + q). split. lia. split. lia. mlia.
  - intros [p [q [P [Q E]]]]. apply NOV. exists i, (96 + q). split. lia. split. lia. mlia.
Qed.

Lemma nov112_96: forall a n rsp, ~ overlap 64 a n (rsp ⊖ 112) 112 -> ~ overlap 64 a n (rsp ⊖ 16 ⊖ 96) 96.
Proof.
  intros a n rsp NOV [i [j [I [J E]]]]. apply NOV. exists i, j. split. exact I. split. lia.
  rewrite E. f_equal. f_equal. mlia.
Qed.

Lemma frame112: forall (m M M':memory) rsp, rsp < 2^64 -> stack_frame m M rsp 112 ->
  stack_frame M M' (rsp ⊖ 16) 96 -> stack_frame m M' rsp 112.
Proof. intros m M M' rsp RB F1 F2 b B. rewrite F2 by mlia. apply F1, B. Qed.

Lemma frame112_2: forall (m:memory) rsp v1 v2, rsp < 2^64 ->
  stack_frame m (m [Ⓠrsp ⊖ 8 := v1] [Ⓠrsp ⊖ 16 := v2]) rsp 112.
Proof.
  intros m rsp v1 v2 RB. apply stack_frame_store. lia. reflexivity.
  apply stack_frame_store. lia. reflexivity. apply stack_frame_refl.
Qed.

Lemma frame_q: forall (M M':memory) rsp a, stack_frame M M' (rsp ⊖ 16) 96 ->
  (forall a', msub 64 a' a < 8 -> 96 <= msub 64 a' (rsp ⊖ 16 ⊖ 96)) -> M' Ⓠ[a] = M Ⓠ[a].
Proof.
  intros M M' rsp a SF H. apply getmem_frame_mem. intros a' A.
  rewrite <- !getmem_1 with (e:=LittleE). apply SF, H, A.
Qed.

Lemma frame_byte: forall s0 (M M':memory) x n i, s0 < 2^64 -> stack_frame M M' (s0 ⊖ 16) 96 ->
  ~ overlap 64 x n (s0 ⊖ 112) 112 -> i < n -> M' Ⓑ[x ⊕ i] = M Ⓑ[x ⊕ i].
Proof.
  intros s0 M M' x n i RB SF NOV I. apply SF.
  destruct (N.le_gt_cases 96 (msub 64 (x ⊕ i) (s0 ⊖ 16 ⊖ 96))) as [H|H]. exact H. exfalso.
  apply NOV. exists i, (msub 64 (x ⊕ i) (s0 ⊖ 16 ⊖ 96)). split. exact I. split. lia. mlia.
Qed.

(* membership in c only reads c up to its terminator *)
Lemma inset_agree: forall (M m:memory) c Lc b,
  (forall i, i <= Lc -> M Ⓑ[c ⊕ i] = m Ⓑ[c ⊕ i]) -> m Ⓑ[c ⊕ Lc] = 0 -> (inset M c b <-> inset m c b).
Proof.
  intros M m c Lc b AG Z. split.
  - intros [j [NZ E]]. assert (JL: j <= Lc).
    { destruct (N.le_gt_cases j Lc) as [H|H]. exact H. exfalso. apply (NZ Lc ltac:(lia)). rewrite AG by lia. exact Z. }
    exists j. split. intros i I. rewrite <- AG by lia. apply NZ, I. rewrite <- AG by exact JL. exact E.
  - intros [j [NZ E]]. assert (JL: j <= Lc).
    { destruct (N.le_gt_cases j Lc) as [H|H]. exact H. exfalso. exact (NZ Lc ltac:(lia) Z). }
    exists j. split. intros i I. rewrite AG by lia. apply NZ, I. rewrite AG by exact JL. exact E.
Qed.

Lemma seg_agree: forall (M m:memory) s c k Lc,
  (forall i, i < k -> M Ⓑ[s ⊕ i] = m Ⓑ[s ⊕ i]) ->
  (forall i, i <= Lc -> M Ⓑ[c ⊕ i] = m Ⓑ[c ⊕ i]) -> m Ⓑ[c ⊕ Lc] = 0 ->
  seg M s c k -> seg m s c k.
Proof.
  intros M m s c k Lc AS AC Z SG i I. destruct (SG i I) as [NZ NI].
  rewrite <- (AS i I). split. exact NZ. rewrite <- (inset_agree M m c Lc _ AC Z). exact NI.
Qed.

Lemma seg_len: forall (M m:memory) s c k Ls, (forall i, i <= Ls -> M Ⓑ[s ⊕ i] = m Ⓑ[s ⊕ i]) ->
  m Ⓑ[s ⊕ Ls] = 0 -> seg M s c k -> k <= Ls.
Proof.
  intros M m s c k Ls AS Z SG. destruct (N.le_gt_cases k Ls) as [H|H]. exact H. exfalso.
  apply (proj1 (SG Ls H)). rewrite AS by lia. exact Z.
Qed.

Ltac sexact := match goal with H: ?T |- ?G => constr_eq T G; exact H end.

Theorem strpbrk_correct:
  forall prog st t st' x' m s c
         (STRPBRK: prog_subset strpbrk_amd64 prog) (STRCSPN: prog_subset strcspn_amd64 prog)
         (STRCHRNUL: prog_subset strchrnul_amd64 prog) (STRLEN: prog_subset strlen_amd64 prog)
         (MEMSET: prog_subset memset_amd64 prog)
         (ENTRY: startof t (x',st') = (Addr 0x165bab, st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (C: st R_RSI = c) (DF: st R_DF = 0)
         (OK: str2_ok 112 m s c (st R_RSP)),
  satisfies_all prog (strpbrk_invs st m s c) strpbrk_exit ((x',st')::t).
Proof.
  intros prog s0 t st' x' m s c STRPBRK STRCSPN STRCHRNUL STRLEN MEMSET ENTRY MDL MEM S C DF OK.
  assert (RB: s0 R_RSP < 2^64) by (apply (MDL R_RSP 64); reflexivity).
  assert (RBXB: s0 R_RBX < 2^64) by (apply (MDL R_RBX 64); reflexivity).
  assert (SB: s < 2^64) by (rewrite <- S; apply (MDL R_RDI 64); reflexivity).
  eapply satisfies_all_pmono with (p1:=strpbrk_program).
    unfold strpbrk_program, strcspn_program, strchrnul_program. repeat apply updateall2_lub; assumption.
    intros a s1 t1 EXIT NOCODE. unfold strpbrk_invs.
    unfold strpbrk_program, strcspn_program, strchrnul_program, updateall2, updateall in NOCODE.
    repeat first
    [ reflexivity | discriminate EXIT | discriminate NOCODE
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  intros [x1 s1] t1 START. rewrite ENTRY in START.
  clear - s0 m s c MDL MEM S C DF OK RB RBXB SB START.
  rename t1 into t. rename s1 into st'. rename x1 into x'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. x64_step. conj_tac. apply callee_saved_eq_refl.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply strpbrk_program_welltyped. intro MDL1.
  clear - PRE MDL1 OK RB RBXB SB. rename t1 into t.
  destruct OK as (Ls & Lc & NS & ZS & NC & ZC & OVs & OVc).
  assert (LsB: Ls < 2^64) by exact (nilfree_bound m s Ls NS ZS).
  destruct_inv 64 PRE.
  - destruct PRE as [MEM [Sd [Cd [RSP [DF CS]]]]].
    pose proof CS as (B0 & B1 & B2 & B3 & B4 & B5).
    repeat x64_step.
    conj_tac.
  - (* call strcspn(s, c) *)
    destruct PRE as [MEM [RDI [RSI [RBX [RSP [DF [B1 [B2 [B3 [B4 B5]]]]]]]]]].
    x64_step.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s2 := S) end.
    apply (models_after_steps strpbrk_program _ _ _ _ s2 nil _ s1 t MDL1 strpbrk_program_welltyped).
    intro MDL2.
    assert (S2M: s2 V_MEM64 = m [Ⓠs0 R_RSP ⊖ 8 := s0 R_RBX] [Ⓠs0 R_RSP ⊖ 16 := 0x165bb4]) by (unfold s2; reg; sreflexivity).
    assert (S2R: s2 R_RSP = s0 R_RSP ⊖ 16) by (unfold s2; reg; reflexivity).
    assert (AS: forall i, i <= Ls -> s2 V_MEM64 Ⓑ[s ⊕ i] = m Ⓑ[s ⊕ i])
      by (intros i I; rewrite S2M; exact (push2_byte _ _ _ _ _ _ _ OVs I)).
    assert (AC: forall i, i <= Lc -> s2 V_MEM64 Ⓑ[c ⊕ i] = m Ⓑ[c ⊕ i])
      by (intros i I; rewrite S2M; exact (push2_byte _ _ _ _ _ _ _ OVc I)).
    eapply (call_leaf_ni strpbrk_program strcspn_program _ _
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
      rewrite S2R. split; apply nov112_96; assumption.
    + intros a st t' NCD. unfold strpbrk_invs, strpbrk_exit.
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
      apply (models_after_steps _ _ _ _ _ s' t2 _ s1 t MDL1 strpbrk_program_welltyped).
      intro MDL3.
      destruct PRE as [[k [RAX [SG END]]] [SF [RSP' CS']]].
      rewrite S2R in SF, RSP'.
      assert (KL: k <= Ls) by exact (seg_len _ m s c k Ls AS ZS SG).
      assert (SGm: seg m s c k) by (apply (seg_agree (s2 V_MEM64) m s c k Lc); [intros i I; apply AS; lia | exact AC | exact ZC | exact SG]).
      rewrite (AS k KL), (inset_agree _ m c Lc _ AC ZC) in END.
      assert (BK: s' V_MEM64 Ⓑ[s ⊕ k] = m Ⓑ[s ⊕ k])
        by (rewrite (frame_byte _ _ _ s (Ls + 1) k RB SF OVs) by lia; apply AS, KL).
      assert (RA: s' V_MEM64 Ⓠ[s0 R_RSP ⊖ 16] = 0x165bb4)
        by (rewrite (frame_q _ _ _ _ SF) by (intros a A; mlia); rewrite S2M, getmem_setmem by discriminate; reflexivity).
      assert (RX: s' V_MEM64 Ⓠ[s0 R_RSP ⊖ 8] = s0 R_RBX)
        by (rewrite (frame_q _ _ _ _ SF) by (intros a A; mlia); rewrite S2M, getmem_noverlap, getmem_setmem by
              (discriminate || (intros [i [j [I [J E]]]]; mlia)); apply N.mod_small, RBXB).
      assert (F2: stack_frame m (s2 V_MEM64) (s0 R_RSP) 112) by (rewrite S2M; apply frame112_2, RB).
      destruct CS' as (D0 & D1 & D2 & D3 & D4 & D5).
      unfold s2 in D0, D1, D2, D3, D4, D5.
      rewrite !update_frame in D0, D1, D2, D3, D4, D5 by discriminate.
      x64_step; try rewrite RA; repeat x64_step.
      all: assert (BK': s' V_MEM64 Ⓑ[k + s1 R_RBX] = m Ⓑ[s ⊕ k])
             by (rewrite <- BK, RBX, (N.add_comm k s); symmetry; apply getmem_mod_l).
      all: rewrite BK' in BC.
      all: split; [| split; [exact (frame112 _ _ _ _ RB F2 SF) | split; [apply N.mod_small, RB |]]].
      all: try (unfold callee_saved_eq; reg; rewrite RX;
                rewrite D1, D2, D3, D4, D5, B1, B2, B3, B4, B5; repeat split; fail).
      * apply N.eqb_eq in BC. exists k. split. exact SGm. left. split. exact BC. reflexivity.
      * apply N.eqb_neq in BC. exists k. split. exact SGm. right.
        destruct END as [Z|IN]. contradiction. split. exact IN.
        rewrite RBX, N.add_comm. reflexivity.
Qed.
