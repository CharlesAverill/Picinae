(* lsearch -- linear search of an array, appending the key when absent
   (musl x86_64, C), calling a comparison function through a pointer and
   tail-calling memcpy

   SEMANTICS
   ---------
   musl src/search/lsearch.c:

       void *lsearch(const void *key, void *base, size_t *nelp, size_t width,
           int (*compar)(const void *, const void *))
       {
           char ( *p)[width] = base;
           size_t n = *nelp;
           size_t i;
           for (i = 0; i < n; i++)
               if (compar(key, p[i]) == 0)
                   return p[i];
           *nelp = n+1;
           return memcpy(p[n], key, width);
       }

   The comparison function is unknown code: its behaviour is the hypothesis
   CMP, the callback contract cb_contract of lib/x64_callback.v, composed with
   lsearch's code by call_ret.  The final memcpy is a tail jump, composed
   with memcpy_correct (proofs/memcpy_proof.v) by tail_leaf_ni.

   SPECIFICATION (man 3 lsearch, Linux man-pages 6.9.1)
   ---------------------------------------------------
     lfind() and lsearch() perform a linear search for key in the array
     base which has *nmemb elements of size bytes each.  The comparison
     function referenced by compar is expected to have two arguments which
     point to the key object and to an array member, in that order, and
     which returns zero if the key object matches the array member, and
     nonzero otherwise.
     RETURN VALUE: lsearch() returns a pointer to a matching member of the
     array, or to the newly added member if no match is found.
     If the key is not found, lsearch() appends it to the array and
     increments *nmemb.

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            lsearch at 0x5e999, memcpy at 0x23a40 (Ghidra image base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq with Claude's private overlay
            tools/lifter/pcode2coq_private.py; see programs/lsearch_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = k (key), RSI = b (base), RDX = np (nelp), RCX = w (width),
            R8 = f (compar); RSP = rsp; DF = 0; m = memory; n = m[np] (8 bytes).
            The comparison function is a program pc (disjoint from lsearch's
            and memcpy's code, entry f) satisfying cb_contract with result
            function cf and frame Fc whenever it is called with DF = 0,
            RSP = rsp - 80 and a memory that agrees with m outside the 80 + Fc
            bytes below rsp (hypothesis CMP).  Preconditions: np's 8 bytes lie
            outside the 80 bytes below rsp; the key's w bytes lie outside the
            80 + Fc bytes below rsp and outside np's 8 bytes; memcpy's
            precondition memcpy_ok holds for copying the key to elt n; Fc < 2^61.
   Output:  At the RET (0x15e9ee, or memcpy's RETs 0x123baa/0x123c6e after the
            tail call), with elt i = b + i*w (mod 2^64): RSP = rsp; RBX, RBP,
            R12-R15 unchanged; and either
            - RAX = elt i for the first i < n with cf k (elt i) = 0, and memory
              is unchanged outside the 80 + Fc bytes below rsp; or
            - cf k (elt i) <> 0 for every i < n, RAX = elt n, the w bytes at
              elt n are the key's bytes, and every other byte outside the
              80 + Fc bytes below rsp is that of m with *np := n + 1.
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.lsearch_amd64 CoqEtTu.programs.memcpy_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_compose CoqEtTu.lib.x64_tail
               CoqEtTu.lib.x64_callback CoqEtTu.lib.x64_memcpy_sets.
Require Import CoqEtTu.proofs.memcpy_inv CoqEtTu.proofs.memcpy_proof.
Require Import CoqEtTu.proofs.lfind_proof.
Open Scope N.

Definition lsearch_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x15e9ee | 0x123baa | 0x123c6e => true
  | _ => false end | _ => false end.

Definition lsearch_post (s0:store) (cf:N -> N -> N) (m k b np w Fc:N) (st:store) :=
  st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st /\
  ((exists i, i < m Ⓠ[np] /\ (forall j, j < i -> cf k (elt b w j) <> 0) /\ cf k (elt b w i) = 0 /\
              st R_RAX = elt b w i /\ stack_frame m (st V_MEM64) (s0 R_RSP) (80 + Fc)) \/
   ((forall j, j < m Ⓠ[np] -> cf k (elt b w j) <> 0) /\ st R_RAX = elt b w (m Ⓠ[np]) /\
    (forall j, j < w -> st V_MEM64 Ⓑ[elt b w (m Ⓠ[np]) ⊕ j] = m Ⓑ[k ⊕ j]) /\
    (forall a, ~ msub 64 a (elt b w (m Ⓠ[np])) < w -> 80 + Fc <= msub 64 a (msub 64 (s0 R_RSP) (80 + Fc)) ->
       st V_MEM64 Ⓑ[a] = (m [Ⓠnp := m Ⓠ[np] ⊕ 1]) Ⓑ[a]))).

(* the loop state *)
Definition sst (s0:store) (cf:N -> N -> N) (m k b np w f Fc i:N) (st:store) :=
  stack_frame m (st V_MEM64) (s0 R_RSP) (80 + Fc) /\
  st V_MEM64 Ⓠ[s0 R_RSP ⊖ 8] = s0 R_R15 /\ st V_MEM64 Ⓠ[s0 R_RSP ⊖ 16] = s0 R_R14 /\
  st V_MEM64 Ⓠ[s0 R_RSP ⊖ 24] = s0 R_R13 /\ st V_MEM64 Ⓠ[s0 R_RSP ⊖ 32] = s0 R_R12 /\
  st V_MEM64 Ⓠ[s0 R_RSP ⊖ 40] = s0 R_RBP /\ st V_MEM64 Ⓠ[s0 R_RSP ⊖ 48] = s0 R_RBX /\
  st V_MEM64 Ⓠ[s0 R_RSP ⊖ 64] = np /\ st V_MEM64 Ⓠ[s0 R_RSP ⊖ 72] = b /\
  st R_R14 = elt b w i /\ st R_R15 = i /\ st R_R12 = m Ⓠ[np] /\ st R_RBX = w /\ st R_RBP = k /\ st R_R13 = f /\
  st R_RSP = s0 R_RSP ⊖ 72 /\ st R_DF = 0 /\
  (forall j, j < i -> cf k (elt b w j) <> 0).

Definition lsearch_invs (s0:store) (m k b np w f:N) (cf:N -> N -> N) (Fc:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0x15e999 => Some (st V_MEM64 = m /\ st R_RDI = k /\ st R_RSI = b /\ st R_RDX = np /\ st R_RCX = w /\
                      st R_R8 = f /\ st R_RSP = s0 R_RSP /\ st R_DF = 0 /\ callee_saved_eq s0 st)
  | 0x15e9cb => Some (exists i, i <= m Ⓠ[np] /\ sst s0 cf m k b np w f Fc i st)
  | 0x15e9d6 => Some (exists i, i < m Ⓠ[np] /\ sst s0 cf m k b np w f Fc i st /\ st R_RDI = k /\ st R_RSI = elt b w i)
  | 0x15e9ee | 0x123baa | 0x123c6e => Some (lsearch_post s0 cf m k b np w Fc st)
  | _ => None
  end | _ => None end.

Definition lsearch_code : program := updateall2 lsearch_amd64 memcpy_amd64.

Lemma lsearch_invs_code: forall s0 m k b np w f cf Fc a s t, lsearch_code s a = None ->
  lsearch_invs s0 m k b np w f cf Fc ((Addr a,s)::t) = None.
Proof.
  intros s0 m k b np w f cf Fc a s t Q. unfold lsearch_code, updateall2, updateall in Q.
  destruct (memcpy_amd64 s a) eqn:M; [discriminate Q|]. unfold lsearch_invs.
  repeat first [ reflexivity | (vm_compute in Q; discriminate Q) | (vm_compute in M; discriminate M)
               | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
Qed.

Lemma lsearch_exit_code: forall a s t, lsearch_code s a = None -> lsearch_exit ((Addr a,s)::t) = false.
Proof.
  intros a s t Q. unfold lsearch_code, updateall2, updateall in Q.
  destruct (memcpy_amd64 s a) eqn:M; [discriminate Q|]. unfold lsearch_exit.
  repeat first [ reflexivity | (vm_compute in Q; discriminate Q) | (vm_compute in M; discriminate M)
               | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
Qed.

Lemma np_slot: forall (M:memory) np rsp j v, ~ overlap 64 np 8 (rsp ⊖ 80) 80 -> 8 <= j <= 72 ->
  (M [Ⓠ np := v]) Ⓠ[rsp ⊖ j] = M Ⓠ[rsp ⊖ j].
Proof.
  intros M np rsp j v NO J. apply getmem_noverlap. intros [x [y [X [Y E]]]]. apply NO.
  exists y, (80 - j + x). split. exact Y. split. lia.
  unfold msub in *. change (2^64) with 18446744073709551616 in *. lia.
Qed.

Lemma byte_outside: forall a n rsp F j, ~ overlap 64 a n (rsp ⊖ F) F -> j < n -> F < 2^62 ->
  F <= msub 64 (a ⊕ j) (msub 64 rsp F).
Proof.
  intros a n rsp F j NO J B. destruct (N.le_gt_cases F (msub 64 (a ⊕ j) (msub 64 rsp F))) as [H|H]. exact H.
  exfalso. apply NO. exists j, (msub 64 (a ⊕ j) (msub 64 rsp F)). split. exact J. split. exact H.
  unfold msub in *. change (2^64) with 18446744073709551616 in *. lia.
Qed.

Lemma byte_noverlap: forall (M:memory) a n np j v, ~ overlap 64 a n np 8 -> j < n ->
  (M [Ⓠ np := v]) Ⓑ[a ⊕ j] = M Ⓑ[a ⊕ j].
Proof.
  intros M a n np j v NO J. apply getmem_noverlap. intros [x [y [X [Y E]]]]. apply NO.
  exists j, y. split. exact J. split. exact Y. assert (x = 0) by lia. subst x.
  rewrite N.add_0_r, N.mod_mod in E by discriminate. exact E.
Qed.

Theorem lsearch_correct:
  forall prog pc s0 t s' x' m k b np w f cf Fc
         (LSEARCH: prog_subset lsearch_amd64 prog) (MEMCPY: prog_subset memcpy_amd64 prog)
         (PC: prog_subset pc prog) (WTC: welltyped_prog x64typctx pc)
         (DISJ: forall s a, pc s a <> None -> lsearch_code s a = None)
         (CMP: forall s1, models x64typctx s1 -> stack_frame m (s1 V_MEM64) (s0 R_RSP) (80 + Fc) ->
               s1 R_RSP = s0 R_RSP ⊖ 80 -> s1 R_DF = 0 -> cb_contract pc f cf Fc s1)
         (ENTRY: startof t (x',s') = (Addr 0x15e999, s0))
         (MDL: models x64typctx s0)
         (MEM: s0 V_MEM64 = m) (K: s0 R_RDI = k) (B: s0 R_RSI = b) (NP: s0 R_RDX = np) (W: s0 R_RCX = w)
         (F: s0 R_R8 = f) (DF: s0 R_DF = 0)
         (NOV: ~ overlap 64 np 8 (s0 R_RSP ⊖ 80) 80)
         (KNOV: ~ overlap 64 k w (s0 R_RSP ⊖ (80 + Fc)) (80 + Fc)) (KNP: ~ overlap 64 k w np 8)
         (MOK: memcpy_ok (elt b w (m Ⓠ[np])) k w (s0 R_RSP)) (FCB: Fc < 2^61),
  satisfies_all prog (lsearch_invs s0 m k b np w f cf Fc) lsearch_exit ((x',s')::t).
Proof.
  intros prog pc s0 t s' x' m k b np w f cf Fc LSEARCH MEMCPY PC WTC DISJ CMP ENTRY MDL MEM K B NP W F DF
         NOV KNOV KNP MOK FCB.
  assert (RB: s0 R_RSP < 2^64) by (apply (MDL R_RSP 64); reflexivity).
  change (2^61) with 2305843009213693952 in FCB.
  set (p := updateall2 pc lsearch_code).
  assert (WTQ: welltyped_prog x64typctx lsearch_code)
    by (apply cb_welltyped; [exact lsearch_amd64.welltyped | exact memcpy_amd64.welltyped]).
  assert (WTP: welltyped_prog x64typctx p) by (apply cb_welltyped; [exact WTC | exact WTQ]).
  eapply satisfies_all_pmono with (p1:=p).
  { apply updateall2_lub. exact PC. apply updateall2_lub; assumption. }
  { intros a s1 t1 EXIT NOCODE. apply lsearch_invs_code.
    unfold p, updateall2, updateall in NOCODE. destruct (lsearch_code s1 a) eqn:LA; [discriminate NOCODE|reflexivity]. }
  intros [x1 s1] t1 START.
  assert (START2: startof t1 (x1,s1) = (Addr 0x15e999, s0)) by (etransitivity; [exact START | exact ENTRY]).
  clear START. rename START2 into START.
  apply prove_invs.
  simpl. rewrite START. x64_step. conj_tac. apply callee_saved_eq_refl.
  intros.
  erewrite startof_prefix in START; try eassumption.
  eapply models_at_invariant; try eassumption. intro MDL1.
  clear - PRE MDL MDL1 WTP WTQ DISJ CMP NOV KNOV KNP MOK FCB RB WTC START.
  unfold p in PRE. rewrite precond_restrict in PRE by first [exact DISJ | apply lsearch_invs_code].
  destruct_inv 64 PRE.
  - (* entry *)
    destruct PRE as (MEM & RDI & RSI & RDX & RCX & R8 & RSP & DF & CS).
    pose proof CS as (C1 & C2 & C3 & C4 & C5 & C6).
    repeat x64_step.
    assert (KB: k < 2^64) by (rewrite <- RDI; apply (MDL1 R_RDI 64); reflexivity).
    assert (BB: b < 2^64) by (rewrite <- RSI; apply (MDL1 R_RSI 64); reflexivity).
    assert (PB: np < 2^64) by (rewrite <- RDX; apply (MDL1 R_RDX 64); reflexivity).
    exists 0. split. lia. unfold sst. cb_reg.
    split. cb_fr.
    do 6 (split; [cb_slot; apply (MDL _ 64); reflexivity|]).
    split. cb_slot. exact PB.
    split. cb_slot. exact BB.
    split. unfold elt. rewrite N.mul_0_l, N.add_0_r, N.mod_small by exact BB. reflexivity.
    split. reflexivity.
    split. apply (frame_read8 _ _ (s0 R_RSP) 80). cb_fr. cb_blia. exact NOV.
    repeat split; try assumption. intros j J. lia.
  - (* loop head *)
    destruct PRE as (i & IN & SF & Q8 & Q16 & Q24 & Q32 & Q40 & Q48 & Q64 & Q72 & R14 & R15 & R12 & RBX & RBP & R13 & RSP & DF & NM).
    assert (NB: m Ⓠ[np] < 2^64) by apply getmem_bound.
    x64_step. x64_step.
    2: repeat x64_step.
    2: apply N.eqb_neq in BC; exists i; split; [lia|]; unfold sst; cb_reg; repeat split; first [assumption | reflexivity].
    (* i = n: store *nelp := n+1 and tail-call memcpy(elt n, key, w) *)
    apply N.eqb_eq in BC. rewrite BC in *. clear IN BC.
    do 17 x64_step.
    rewrite Q64, Q72 in *.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s5 := S) end.
    apply (models_after_steps p _ _ _ _ s5 t _ s2 t0 MDL1 WTP). intro MDL5.
    set (n := m Ⓠ[np]) in *.
    set (M5 := s2 V_MEM64 [Ⓠnp := 1 + n]).
    assert (S5M: s5 V_MEM64 = M5) by reflexivity.
    assert (S5D: s5 R_RDI = elt b w n) by reflexivity.
    eapply (tail_leaf_ni p memcpy_amd64 _ _ (memcpy_invs s5 M5 (elt b w n) k w) memcpy_exit).
    + eapply prog_subset_trans; apply prog_subset_updateall2.
    + intros a s t' EXIT NOCODE. unfold memcpy_invs.
      repeat first
      [ reflexivity | discriminate EXIT | discriminate NOCODE
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    + intros t' [x' s''] START'.
      apply memcpy_correct; first [ apply prog_subset_refl | exact START' | exact MDL5 | reflexivity | exact MOK | (unfold s5; cb_reg; assumption) ].
    + intros a s t' NC X2. unfold lsearch_invs, lsearch_exit. unfold memcpy_exit in X2.
      repeat first
      [ split | reflexivity | (exfalso; apply NC; reflexivity) | discriminate X2
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    + intros a s t' X2. unfold lsearch_exit, lsearch_invs, memcpy_invs. unfold memcpy_exit in X2.
      repeat first
      [ discriminate X2
      | (split; [reflexivity|]; unfold post_or_true, true_inv; intro POST)
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
      all: destruct POST as (PA & PB & PC' & PR & PCS).
      all: unfold lsearch_post.
      all: split; [rewrite PR; reflexivity|].
      all: split; [destruct PCS as (E1 & E2 & E3 & E4 & E5 & E6); unfold callee_saved_eq;
                   rewrite E1, E2, E3, E4, E5, E6; unfold s5; cb_reg;
                   rewrite !np_slot by first [exact NOV | lia];
                   rewrite Q8, Q16, Q24, Q32, Q40, Q48; repeat split|].
      all: right; split; [exact NM|]; split; [exact PA|].
      all: split; [intros j J; rewrite PB by exact J; unfold M5; rewrite (byte_noverlap _ k w np j _ KNP J);
                   apply SF; apply (byte_outside k w (s0 R_RSP) (80 + Fc) j KNOV J); cb_blia|].
      all: intros a NA FA.
      all: rewrite PC' by first [exact NA | (change (s5 R_RSP) with (s0 R_RSP); clear - FA FCB RB;
                                  unfold msub in *; change (2^64) with 18446744073709551616 in *; lia)].
      all: unfold M5.
      all: assert (V: (1 + n) mod 2^(8*8) = n ⊕ 1) by (rewrite N.add_comm; reflexivity).
      all: rewrite <- (setmem_mod_r _ _ 8 _ _ (1 + n)), V.
      all: exact (frame_same_store m (s2 V_MEM64) (s0 R_RSP) (80 + Fc) np _ SF a FA).
    + intros [[a|i] s] t'; reflexivity.
    + intros [[a|i] s] t'; reflexivity.
    + intros a s t' X. unfold memcpy_exit in X. addr_cases X; discriminate.
    + split; reflexivity.
    + intros. split; reflexivity.
  - (* call compar(key, elt i) *)
    destruct PRE as (i & IN & (SF & Q8 & Q16 & Q24 & Q32 & Q40 & Q48 & Q64 & Q72 & R14 & R15 & R12 & RBX & RBP & R13 & RSP & DF & NM) & RDI & RSI).
    x64_step.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s3 := S) end.
    apply (models_after_steps p _ _ _ _ s3 nil _ s2 t0 MDL1 WTP). intro MDL3.
    assert (S3M: s3 V_MEM64 = s2 V_MEM64 [Ⓠs0 R_RSP ⊖ 80 := 0x15e9d9]) by reflexivity.
    assert (S3R: s3 R_RSP = s0 R_RSP ⊖ 80) by reflexivity.
    assert (S3F: stack_frame m (s3 V_MEM64) (s0 R_RSP) (80 + Fc)) by (rewrite S3M; apply stack_frame_store; [cb_blia|cb_blia|exact SF]).
    assert (RET: cb_ret s3 = 0x15e9d9) by (unfold cb_ret; rewrite S3M, S3R, slot_same; reflexivity).
    eapply (call_ret p pc _ _ f 0x15e9d9 (cb_post cf Fc s3)).
    + apply cb_subset. intros s a H. apply DISJ, H.
    + intro s. unfold p, lsearch_code, updateall2, updateall.
      destruct (memcpy_amd64 s 0x15e9d9) eqn:M; [discriminate|].
      destruct (lsearch_amd64 s 0x15e9d9) eqn:L; [discriminate|]. vm_compute in L. discriminate L.
    + intros a s t PCA. split. apply lsearch_invs_code, DISJ, PCA. apply lsearch_exit_code, DISJ, PCA.
    + intros. split; reflexivity.
    + intros t xs' S. pose proof (CMP s3 MDL3 S3F S3R DF t xs' S) as C. rewrite RET in C. exact C.
    + intros s' t2 ENTRY' PST.
      apply (models_after_steps p _ _ _ _ s' t2 _ s2 t0 MDL1 WTP). intro MDL4.
      destruct PST as (RAX & SF' & RSP' & CS' & DF').
      assert (C: s' R_RAX mod 2^32 = cf k (elt b w i)) by (rewrite RAX; unfold s3; cb_reg; rewrite RDI, RSI; reflexivity).
      rewrite S3R in SF', RSP'.
      assert (RSP4: s' R_RSP = s0 R_RSP ⊖ 72) by (rewrite RSP'; mlia).
      assert (F4: stack_frame m (s' V_MEM64) (s0 R_RSP) (80 + Fc)) by (apply (frame_compose _ (s3 V_MEM64)); [exact S3F | exact SF' | cb_blia]).
      assert (SL: forall j, 8 <= j <= 72 -> s' V_MEM64 Ⓠ[s0 R_RSP ⊖ j] = s2 V_MEM64 Ⓠ[s0 R_RSP ⊖ j]).
      { intros j J. rewrite (slot_frame _ _ _ 80 Fc) by first [exact SF' | cb_blia]. rewrite S3M, slot_other by cb_blia. reflexivity. }
      destruct CS' as (D1 & D2 & D3 & D4 & D5 & D6). unfold s3 in D1, D2, D3, D4, D5, D6, DF'.
      cb_regin D1; cb_regin D2; cb_regin D3; cb_regin D4; cb_regin D5; cb_regin D6; cb_regin DF'.
      clear RAX RSP' SF' ENTRY' S3F MDL3 RET.
      assert (NB: m Ⓠ[np] < 2^64) by apply getmem_bound.
      repeat x64_step.
      * rewrite C in BC. apply N.eqb_eq in BC.
        split. reflexivity.
        split. unfold callee_saved_eq. cb_reg.
        rewrite !SL by lia. rewrite Q8, Q16, Q24, Q32, Q40, Q48. repeat split.
        left. exists i. split. exact IN. split. exact NM. split. exact BC. split. exact R14. exact F4.
      * rewrite C in BC. apply N.eqb_neq in BC.
        exists (1 + i). split. lia. unfold sst. cb_reg. rewrite ?D1, ?D2, ?D3, ?D4, ?D5, ?D6, ?DF', ?R14, ?R15, ?RBX, ?RBP, ?R12, ?R13, ?DF.
        rewrite !SL by lia.
        split. exact F4.
        do 8 (split; [sassumption|]).
        split. unfold elt. rewrite N.add_mod_idemp_l by discriminate. f_equal. lia.
        split. apply N.mod_small. lia.
        do 6 (split; [first [reflexivity | exact RSP4]|]).
        intros j J. destruct (N.eq_dec j i) as [->|NE]. exact BC. apply NM. lia.
Qed.
