(* strdup -- duplicate a string (musl x86_64, C), calling strlen and malloc
   and tail-calling memcpy

   SEMANTICS
   ---------
   musl src/string/strdup.c:

       char *strdup(const char *s)
       {
           size_t l = strlen(s);
           char *d = malloc(l+1);
           if (!d) return NULL;
           return memcpy(d, s, l+1);
       }

   strlen and memcpy are this binary's own code, composed with their proofs
   (strlen_correct by call_leaf_ni, memcpy_correct by tail_leaf_ni).  malloc
   is called through the PLT (0x114010), so its code is whatever the dynamic
   linker binds: its behaviour is the hypothesis MALLOC, the contract
   malloc_contract of lib/x64_malloc.v, composed by call_ret.

   SPECIFICATION (man 3 strdup, Linux man-pages 6.9.1)
   --------------------------------------------------
     The strdup() function returns a pointer to a new string which is a
     duplicate of the string s.  Memory for the new string is obtained with
     malloc(3), and can be freed with free(3).
     RETURN VALUE: On success, the strdup() function returns a pointer to the
     duplicated string.  It returns NULL if insufficient memory was available.

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            strdup at 0x659d5, strlen at 0x348c0, memcpy at 0x23a40, malloc's
            PLT entry at 0x14010 (Ghidra image base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq with Claude's private overlay
            tools/lifter/pcode2coq_private.py; see programs/strdup_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = s; RSP = rsp; DF = 0; m = memory; s is a string of length l
            (bytes s[0..l) nonzero, s[l] = 0), l + 1 < 2^63, and its l + 1 bytes
            lie outside the 32 bytes below rsp.  malloc's PLT entry starts a
            program pc disjoint from strdup's, strlen's and memcpy's code that
            satisfies malloc_contract for the kept set "s's l + 1 bytes and the
            32 bytes below rsp" whenever it is called with RSP = rsp - 32 and
            DF = 0 (hypothesis MALLOC).
   Output:  At the RET (0x165a10, or memcpy's RETs 0x123baa/0x123c6e after the
            tail call): RSP = rsp; RBX, RBP, R12-R15 unchanged; s's l + 1 bytes
            unchanged; and either RAX = 0 (malloc failed) or RAX <> 0 and the
            l + 1 bytes at RAX are a copy of s's (including the NUL).
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.strdup_amd64 CoqEtTu.programs.strlen_amd64 CoqEtTu.programs.memcpy_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_compose CoqEtTu.lib.x64_tail
               CoqEtTu.lib.x64_callback CoqEtTu.lib.x64_malloc CoqEtTu.lib.x64_memcpy_sets CoqEtTu.lib.x64_leafx.
Require Import CoqEtTu.proofs.strlen_proof CoqEtTu.proofs.memcpy_inv CoqEtTu.proofs.memcpy_proof.
Open Scope N.

(* the bytes strdup needs malloc to leave alone: the source and its own frame *)
Definition strdup_keep (s rsp n a:N) := msub 64 a s < n \/ msub 64 a (rsp ⊖ 32) < 32.

Definition strdup_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x165a10 | 0x123baa | 0x123c6e => true
  | _ => false end | _ => false end.

Definition strdup_post (s0:store) (m s l:N) (st:store) :=
  st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st /\
  (forall i, i <= l -> st V_MEM64 Ⓑ[s ⊕ i] = m Ⓑ[s ⊕ i]) /\
  (st R_RAX = 0 \/ (st R_RAX <> 0 /\ forall i, i <= l -> st V_MEM64 Ⓑ[st R_RAX ⊕ i] = m Ⓑ[s ⊕ i])).

Definition strdup_invs (s0:store) (m s l:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0x1659d5 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSP = s0 R_RSP /\ st R_DF = 0 /\ callee_saved_eq s0 st)
  | 0x165a10 | 0x123baa | 0x123c6e => Some (strdup_post s0 m s l st)
  | _ => None
  end | _ => None end.

Definition strdup_code : program := updateall2 (updateall2 strlen_amd64 strdup_amd64) memcpy_amd64.

Ltac enum_disj P :=
  let st := fresh "st" in let a := fresh "a" in let H := fresh "H" in let L := fresh "L" in
  intros st a H; destruct (P st a) eqn:L; [|contradiction]; clear H; revert L; unfold P;
  repeat first [ discriminate | match goal with |- context [match ?n with _ => _ end] => destruct n end ];
  intros; vm_compute; reflexivity.

Lemma strlen_strdup_disj: forall s a, strlen_amd64 s a <> None -> strdup_amd64 s a = None.
Proof. enum_disj strlen_amd64. Qed.
Lemma strlen_memcpy_disj: forall s a, strlen_amd64 s a <> None -> memcpy_amd64 s a = None.
Proof. enum_disj strlen_amd64. Qed.
Lemma strdup_memcpy_disj: forall s a, strdup_amd64 s a <> None -> memcpy_amd64 s a = None.
Proof. enum_disj strdup_amd64. Qed.

Lemma strdup_code_welltyped: welltyped_prog x64typctx strdup_code.
Proof.
  apply cb_welltyped; [apply cb_welltyped|]. exact strlen_amd64.welltyped. exact strdup_amd64.welltyped.
  exact memcpy_amd64.welltyped.
Qed.

Lemma strlen_in_code: prog_subset strlen_amd64 strdup_code.
Proof.
  eapply prog_subset_trans. apply cb_subset, strlen_strdup_disj.
  apply cb_subset. intros s a H. unfold updateall2, updateall in H.
  destruct (strdup_amd64 s a) eqn:D. apply strdup_memcpy_disj. rewrite D. discriminate.
  apply strlen_memcpy_disj, H.
Qed.

Lemma strdup_invs_code: forall s0 m s l a st t, strdup_code st a = None ->
  strdup_invs s0 m s l ((Addr a,st)::t) = None.
Proof.
  intros s0 m s l a st t Q. unfold strdup_code, updateall2, updateall in Q.
  destruct (memcpy_amd64 st a) eqn:M; [discriminate Q|]. destruct (strdup_amd64 st a) eqn:D; [discriminate Q|].
  unfold strdup_invs.
  repeat first [ reflexivity | match goal with |- context [match ?n with _ => _ end] => destruct n end ];
  first [ (vm_compute in M; discriminate M) | (vm_compute in D; discriminate D) ].
Qed.

Lemma strdup_exit_code: forall a st t, strdup_code st a = None -> strdup_exit ((Addr a,st)::t) = false.
Proof.
  intros a st t Q. unfold strdup_code, updateall2, updateall in Q.
  destruct (memcpy_amd64 st a) eqn:M; [discriminate Q|]. destruct (strdup_amd64 st a) eqn:D; [discriminate Q|].
  unfold strdup_exit.
  repeat first [ reflexivity | match goal with |- context [match ?n with _ => _ end] => destruct n end ];
  first [ (vm_compute in M; discriminate M) | (vm_compute in D; discriminate D) ].
Qed.

Lemma strlen_noassign_df: prog_noassign R_DF strlen_amd64.
Proof.
  intros st a. destruct (strlen_amd64 st a) as [[sz q]|] eqn:L; [|exact I]. revert L. unfold strlen_amd64.
  repeat first [ discriminate | match goal with |- context [match ?n with _ => _ end] => destruct n end ];
  intro L; injection L as <- <-; repeat first [ discriminate | constructor ].
Qed.

Lemma nul_unique: forall m p k l, nilfree m p k -> m Ⓑ[p ⊕ k] = 0 -> nilfree m p l -> m Ⓑ[p ⊕ l] = 0 -> k = l.
Proof.
  intros m p k l NK ZK NL ZL. destruct (N.lt_trichotomy k l) as [H|[H|H]].
  exfalso. exact (NL k H ZK). exact H. exfalso. exact (NK l H ZL).
Qed.

Lemma keep_slot: forall (M M':memory) rsp j,
  (forall a, msub 64 a (rsp ⊖ 32) < 32 -> M' Ⓑ[a] = M Ⓑ[a]) -> 8 <= j <= 32 ->
  M' Ⓠ[rsp ⊖ j] = M Ⓠ[rsp ⊖ j].
Proof.
  intros M M' rsp j K J. apply getmem_frame_mem. intros a' A'.
  rewrite <- !getmem_1 with (e:=LittleE). apply K.
  unfold msub in *. change (2^64) with 18446744073709551616 in *. lia.
Qed.

Lemma str_outside: forall a n rsp F j, ~ overlap 64 a n (rsp ⊖ F) F -> j < n -> F < 2^62 ->
  F <= msub 64 (a ⊕ j) (msub 64 rsp F).
Proof.
  intros a n rsp F j NO J B. destruct (N.le_gt_cases F (msub 64 (a ⊕ j) (msub 64 rsp F))) as [H|H]. exact H.
  exfalso. apply NO. exists j, (msub 64 (a ⊕ j) (msub 64 rsp F)). split. exact J. split. exact H.
  unfold msub in *. change (2^64) with 18446744073709551616 in *. lia.
Qed.

Lemma msub_add_self: forall s i, s < 2^64 -> i < 2^64 -> msub 64 (s ⊕ i) s = i.
Proof. intros s i S I. apply msub_add_l. exact I. rewrite N.mod_mod by discriminate. reflexivity. Qed.

Lemma fresh_nov: forall d s n rsp, d < 2^64 -> s < 2^64 -> n < 2^63 ->
  (forall a, strdup_keep s rsp n a -> ~ msub 64 a d < n) -> nov d s n.
Proof.
  intros d s n rsp DB SB NB FR i j I J E. apply (FR (s ⊕ j)).
  left. rewrite msub_add_self by (assumption || cb_blia). exact J.
  rewrite <- E, msub_add_self by (assumption || cb_blia). exact I.
Qed.

Lemma fresh_stack: forall d s n rsp, d < 2^64 -> n < 2^63 ->
  (forall a, strdup_keep s rsp n a -> ~ msub 64 a d < n) -> ~ overlap 64 d n (rsp ⊖ 16) 16.
Proof.
  intros d s n rsp DB NB FR [x [y [X [Y E]]]]. apply (FR ((rsp ⊖ 16) ⊕ y)).
  right. unfold msub. change (2^64) with 18446744073709551616 in *. clear - Y. lia.
  rewrite <- E, msub_add_self by (assumption || cb_blia). exact X.
Qed.

Lemma s_stack: forall s n rsp, ~ overlap 64 s n (rsp ⊖ 32) 32 -> ~ overlap 64 s n (rsp ⊖ 16) 16.
Proof.
  intros s n rsp NO [x [y [X [Y E]]]]. apply NO. exists x, (16 + y). split. exact X. split. lia.
  rewrite E. unfold msub. change (2^64) with 18446744073709551616 in *. clear - Y. lia.
Qed.

Theorem strdup_correct:
  forall prog pc s0 t s' x' m s l
         (STRDUP: prog_subset strdup_amd64 prog) (STRLEN: prog_subset strlen_amd64 prog)
         (MEMCPY: prog_subset memcpy_amd64 prog) (PC: prog_subset pc prog) (WTC: welltyped_prog x64typctx pc)
         (DISJ: forall st a, pc st a <> None -> strdup_code st a = None)
         (MALLOC: forall s1, models x64typctx s1 -> s1 R_RSP = s0 R_RSP ⊖ 32 -> s1 R_DF = 0 ->
                  malloc_contract pc 0x114010 (strdup_keep s (s0 R_RSP) (s1 R_RDI)) s1)
         (ENTRY: startof t (x',s') = (Addr 0x1659d5, s0))
         (MDL: models x64typctx s0)
         (MEM: s0 V_MEM64 = m) (S: s0 R_RDI = s) (DF: s0 R_DF = 0)
         (NF: nilfree m s l) (NUL: m Ⓑ[s ⊕ l] = 0) (LB: l + 1 < 2^63)
         (NOV: ~ overlap 64 s (l + 1) (s0 R_RSP ⊖ 32) 32),
  satisfies_all prog (strdup_invs s0 m s l) strdup_exit ((x',s')::t).
Proof.
  intros prog pc s0 t s' x' m s l STRDUP STRLEN MEMCPY PC WTC DISJ MALLOC ENTRY MDL MEM S DF NF NUL LB NOV.
  assert (RB: s0 R_RSP < 2^64) by (apply (MDL R_RSP 64); reflexivity).
  set (p := updateall2 pc strdup_code).
  assert (WTP: welltyped_prog x64typctx p) by (apply cb_welltyped; [exact WTC | exact strdup_code_welltyped]).
  eapply satisfies_all_pmono with (p1:=p).
  { apply updateall2_lub. exact PC. repeat apply updateall2_lub; assumption. }
  { intros a s1 t1 EXIT NOCODE. apply strdup_invs_code.
    unfold p, updateall2 at 1, updateall in NOCODE. destruct (strdup_code s1 a) eqn:LA; [discriminate NOCODE|reflexivity]. }
  intros [x1 s1] t1 START.
  assert (START2: startof t1 (x1,s1) = (Addr 0x1659d5, s0)) by (etransitivity; [exact START | exact ENTRY]).
  clear START. rename START2 into START.
  apply prove_invs.
  simpl. rewrite START. x64_step. repeat split; try reflexivity; assumption || apply callee_saved_eq_refl.
  intros.
  erewrite startof_prefix in START; try eassumption.
  eapply models_at_invariant; try eassumption. intro MDL1.
  clear - PRE MDL MDL1 WTP DISJ MALLOC NF NUL LB NOV RB WTC START.
  unfold p in PRE. rewrite precond_restrict in PRE by first [exact DISJ | apply strdup_invs_code].
  destruct_inv 64 PRE.
  destruct PRE as (MEM & RDI & RSP & DF & CS).
  pose proof CS as (C1 & C2 & C3 & C4 & C5 & C6).
  do 5 x64_step.
  match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s3 := S) end.
  apply (models_after_steps p _ _ _ _ s3 t _ s2 t0 MDL1 WTP). intro MDL3.
  set (M2 := m [Ⓠs0 R_RSP ⊖ 8 := s0 R_RBP] [Ⓠs0 R_RSP ⊖ 16 := s0 R_RBX] [Ⓠs0 R_RSP ⊖ 32 := 0x1659e3]).
  assert (S3M: s3 V_MEM64 = M2) by reflexivity.
  assert (F2: stack_frame m M2 (s0 R_RSP) 32) by (unfold M2; cb_fr).
  assert (AS: forall i, i <= l -> M2 Ⓑ[s ⊕ i] = m Ⓑ[s ⊕ i])
    by (intros i I; apply F2, (str_outside s (l + 1)); [exact NOV | lia | cb_blia]).
  assert (NF2: nilfree M2 s l) by (intros i I; rewrite AS by lia; apply NF, I).
  assert (NUL2: M2 Ⓑ[s ⊕ l] = 0) by (rewrite AS by lia; exact NUL).
  eapply (call_leaf_ni_x p strlen_amd64 _ _ (strlen_invs s3 (s3 V_MEM64) s) strlen_exit).
  + eapply prog_subset_trans. apply strlen_in_code. apply prog_subset_updateall2.
  + intros a st t' EXIT NOCODE. unfold strlen_invs.
    repeat first
    [ reflexivity | discriminate EXIT | discriminate NOCODE
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  + intros t' [x' s''] START'.
    apply strlen_correct; [apply prog_subset_refl | exact START' | exact MDL3 | reflexivity | reflexivity].
  + intros a st t' NCD. unfold strdup_invs, strdup_exit.
    repeat first
    [ split | reflexivity | (exfalso; apply NCD; reflexivity)
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  + intros [[a|i] st] t'; reflexivity.
  + intros [[a|i] st] t'; reflexivity.
  + intros a st t' X. unfold strlen_exit in X. addr_cases X; discriminate.
  + split; reflexivity.
  + intros. split; reflexivity.
  + intros a' s' t2 ENTRY' UT XP1 PRE.
    unfold get_postcondition in PRE.
    destruct (strlen_exit _) eqn:EX; [|destruct PRE].
    unfold strlen_exit in EX. addr_cases EX.
    simpl in PRE.
    rewrite app_assoc. apply (models_after_steps p _ _ _ _ s' (t2 ++ t) _ s2 t0 MDL1 WTP). intro MDL4.
    assert (DF3: s3 R_DF = s' R_DF) by exact (noassign_prog_same R_DF strlen_amd64 strlen_noassign_df t2 _ s3 _ s' XP1 ENTRY').
    destruct PRE as ((k & RAX & NFk & Zk) & MEM' & RSP' & CS').
    rewrite S3M in NFk, Zk, MEM'. assert (KL: k = l) by exact (nul_unique _ _ _ _ NFk Zk NF2 NUL2). subst k.
    destruct CS' as (E1 & E2 & E3 & E4 & E5 & E6). unfold s3 in E1, E2, E3, E4, E5, E6, RSP'.
    cb_regin E1; cb_regin E2; cb_regin E3; cb_regin E4; cb_regin E5; cb_regin E6; cb_regin RSP'.
    assert (RA: M2 Ⓠ[s0 R_RSP ⊖ 32] = 0x1659e3) by (unfold M2; rewrite slot_same; reflexivity).
    assert (DF4: s' R_DF = 0) by (rewrite <- DF3; unfold s3; cb_reg; exact DF).
    x64_step. rewrite RA. do 3 x64_step.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s4 := S) end.
    match goal with |- nextinv _ _ _ _ ((Addr _, _)::?T1 ++ _) => rename T1 into t3 end.
    apply (models_after_steps p _ _ _ _ s4 t3 _ s' _ MDL4 WTP). intro MDL5.
    set (M4 := M2 [Ⓠs0 R_RSP ⊖ 32 := 0x1659ef]).
    assert (S4M: s4 V_MEM64 = M4) by reflexivity.
    assert (RET: cb_ret s4 = 0x1659ef) by (unfold cb_ret; rewrite S4M; unfold M4; rewrite slot_same; reflexivity).
    assert (L1: 1 ⊕ l = l + 1) by (rewrite N.add_comm; apply N.mod_small; cb_blia).
    set (K := strdup_keep s (s0 R_RSP) (s4 R_RDI)).
    eapply (call_ret p pc _ _ 0x114010 0x1659ef (malloc_post K s4)).
    * apply cb_subset, DISJ.
    * intro st. unfold p, strdup_code, updateall2, updateall.
      destruct (memcpy_amd64 st 0x1659ef) eqn:M; [discriminate|].
      destruct (strdup_amd64 st 0x1659ef) eqn:D; [discriminate|]. vm_compute in D. discriminate D.
    * intros a st t' PCA. split. apply strdup_invs_code, DISJ, PCA. apply strdup_exit_code, DISJ, PCA.
    * intros. split; reflexivity.
    * intros t' xs' S'.
      assert (DFs4: s4 R_DF = 0) by (unfold s4; cb_reg; exact DF4).
      pose proof (MALLOC s4 MDL5 eq_refl DFs4 t' xs' S') as C. rewrite RET in C. exact C.
    * intros s5 t4 ENTRY5 PST.
      rewrite app_assoc. apply (models_after_steps p _ _ _ _ s5 (t4 ++ t3) _ s' _ MDL4 WTP). intro MDL6.
      destruct PST as (RSP5 & CS5 & DF5 & KEEP & RES).
      assert (S4D: s4 R_RDI = l + 1) by (unfold s4; cb_reg; exact L1).
      rewrite S4D in RES. unfold K in KEEP. rewrite S4D in KEEP.
      assert (KF: forall a, msub 64 a (s0 R_RSP ⊖ 32) < 32 -> s5 V_MEM64 Ⓑ[a] = M4 Ⓑ[a])
        by (intros a A; rewrite KEEP by (right; exact A); reflexivity).
      assert (Q8: s5 V_MEM64 Ⓠ[s0 R_RSP ⊖ 8] = s0 R_RBP).
      { rewrite (keep_slot M4) by first [exact KF | lia]. unfold M4, M2.
        cb_slot. apply (MDL R_RBP 64). reflexivity. }
      assert (Q16: s5 V_MEM64 Ⓠ[s0 R_RSP ⊖ 16] = s0 R_RBX).
      { rewrite (keep_slot M4) by first [exact KF | lia]. unfold M4, M2.
        cb_slot. apply (MDL R_RBX 64). reflexivity. }
      assert (SB: s < 2^64) by (rewrite <- RDI; apply (MDL1 R_RDI 64); reflexivity).
      assert (SK: forall i, i <= l -> s5 V_MEM64 Ⓑ[s ⊕ i] = m Ⓑ[s ⊕ i]).
      { intros i I. rewrite KEEP. unfold M4. rewrite <- AS by exact I.
        apply getmem_noverlap. intros [x [y [X [Y E]]]].
        pose proof (str_outside s (l + 1) (s0 R_RSP) 32 i NOV ltac:(lia) ltac:(cb_blia)) as O.
        clear - X Y E O RB. unfold msub in *. change (2^64) with 18446744073709551616 in *. lia.
        left. rewrite msub_add_self by (assumption || cb_blia). lia. }
      destruct CS5 as (G1 & G2 & G3 & G4 & G5 & G6). unfold s4 in G1, G2, G3, G4, G5, G6, DF5, RSP5.
      cb_regin G1; cb_regin G2; cb_regin G3; cb_regin G4; cb_regin G5; cb_regin G6; cb_regin DF5; cb_regin RSP5.
      x64_step. x64_step.
      -- (* malloc returned NULL *)
        apply N.eqb_eq in BC. repeat x64_step.
        split. reflexivity. split. unfold callee_saved_eq. cb_reg.
        rewrite Q8, Q16, ?G3, ?G4, ?G5, ?G6, ?E3, ?E4, ?E5, ?E6, ?C3, ?C4, ?C5, ?C6. repeat split.
        split. exact SK. left. reflexivity.
      -- (* tail call memcpy(d, s, l+1) *)
        apply N.eqb_neq in BC. destruct RES as [Z|FR]. contradiction.
        assert (DB: s5 R_RAX < 2^64) by (apply (MDL6 R_RAX 64); reflexivity).
        set (d := s5 R_RAX) in *.
        do 7 x64_step.
        match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s6 := S) end.
        match goal with |- nextinv _ _ _ _ ((Addr _, _)::?T1 ++ _) => rename T1 into t5 end.
        apply (models_after_steps p _ _ _ _ s6 t5 _ s5 _ MDL6 WTP). intro MDL7.
        assert (FRS: forall a, strdup_keep s (s0 R_RSP) (l + 1) a -> ~ msub 64 a d < l + 1)
          by (intros a A; apply FR; unfold K; rewrite S4D; exact A).
        assert (MOK: memcpy_ok d s (l + 1) (s0 R_RSP)).
        { split. apply (fresh_nov d s (l + 1) (s0 R_RSP)); assumption.
          split. apply (fresh_stack d s (l + 1) (s0 R_RSP)); assumption.
          split. apply s_stack, NOV. exact LB. }
        eapply (tail_leaf_ni p memcpy_amd64 _ _ (memcpy_invs s6 (s6 V_MEM64) d s (l + 1)) memcpy_exit).
        ++ eapply prog_subset_trans; apply prog_subset_updateall2.
        ++ intros a st t' EXIT NOCODE. unfold memcpy_invs.
           repeat first
           [ reflexivity | discriminate EXIT | discriminate NOCODE
           | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
        ++ intros t' [x' s''] START'.
           apply memcpy_correct; first
           [ apply prog_subset_refl | exact START' | exact MDL7 | reflexivity | exact MOK
           | (unfold s6; cb_reg; rewrite ?E2, ?L1, ?DF5, ?DF4; reflexivity) ].
        ++ intros a st t' NC X2. unfold strdup_invs, strdup_exit. unfold memcpy_exit in X2.
           repeat first
           [ split | reflexivity | (exfalso; apply NC; reflexivity) | discriminate X2
           | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
        ++ intros a st t' X2. unfold strdup_exit, strdup_invs, memcpy_invs. unfold memcpy_exit in X2.
           repeat first
           [ discriminate X2
           | (split; [reflexivity|]; unfold post_or_true, true_inv; intro POST)
           | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
           all: destruct POST as (PA & PB & PC' & PR & PCS).
           all: assert (S6M: s6 V_MEM64 = s5 V_MEM64) by reflexivity.
           all: assert (S6R: s6 R_RSP = s0 R_RSP) by reflexivity.
           all: rewrite S6M in PB, PC'; rewrite S6R in PR, PC'.
           all: unfold strdup_post.
           all: split; [exact PR|].
           all: split; [destruct PCS as (H1 & H2 & H3 & H4 & H5 & H6); unfold callee_saved_eq;
                        rewrite H1, H2, H3, H4, H5, H6; unfold s6; cb_reg;
                        rewrite Q8, Q16, ?G3, ?G4, ?G5, ?G6, ?E3, ?E4, ?E5, ?E6, ?C3, ?C4, ?C5, ?C6; repeat split|].
           all: split; [intros i I; rewrite PC'; [exact (SK i I) | |];
                        [ apply FRS; left; rewrite msub_add_self by (assumption || cb_blia); lia
                        | apply (str_outside s (l + 1) (s0 R_RSP) 16 i); [apply s_stack, NOV | lia | cb_blia]]|].
           all: right; split; [rewrite PA; exact BC|].
           all: intros i I; rewrite PA, PB by lia; exact (SK i I).
        ++ intros [[a|i] st] t'; reflexivity.
        ++ intros [[a|i] st] t'; reflexivity.
        ++ intros a st t' X. unfold memcpy_exit in X. addr_cases X; discriminate.
        ++ split; reflexivity.
        ++ intros. split; reflexivity.
Qed.
