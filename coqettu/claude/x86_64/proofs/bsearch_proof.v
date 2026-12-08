(* bsearch -- binary search of a sorted array (musl x86_64, C), calling a
   comparison function through a pointer

   SEMANTICS
   ---------
   musl src/stdlib/bsearch.c:

       void *bsearch(const void *key, const void *base, size_t nel, size_t width,
           int (*cmp)(const void *, const void *))
       {
           void *try;
           int sign;
           while (nel > 0) {
               try = (char * )base + width*(nel/2);
               sign = cmp(key, try);
               if (sign < 0) {
                   nel /= 2;
               } else if (sign > 0) {
                   base = (char * )try + width;
                   nel -= nel/2+1;
               } else {
                   return try;
               }
           }
           return NULL;
       }

   The comparison function is unknown code: its behaviour is the hypothesis
   CMP, the callback contract cb_contract of lib/x64_callback.v, composed with
   bsearch's code by call_ret.  The comparison's sign is that of the 32-bit
   int in EAX.

   SPECIFICATION (C11 7.22.5.1; man 3 bsearch, Linux man-pages 6.9.1)
   ---------------------------------------------------------------
     The bsearch() function searches an array of nmemb objects, the initial
     member of which is pointed to by base, for a member that matches the
     object pointed to by key.  The size of each member of the array is
     specified by size.
     The contents of the array should be in ascending sorted order according
     to the comparison function referenced by compar.  [C11: the array shall
     consist of all the elements that compare less than, all the elements
     that compare equal to, and all the elements that compare greater than
     the key object, in that order.]
     RETURN VALUE: The bsearch() function returns a pointer to a matching
     member of the array, or NULL if no match is found.  If there are
     multiple elements that match the key, the element returned is
     unspecified.

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            bsearch at 0x64e8c (Ghidra image base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq with Claude's private overlay
            tools/lifter/pcode2coq_private.py; see programs/bsearch_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = k (key), RSI = b (base), RDX = n (nel), RCX = w (width),
            R8 = f (cmp); RSP = rsp; DF = 0; m = memory.
            The comparison function is a program pc (disjoint from bsearch's
            code, entry f) satisfying cb_contract with result function cf
            and frame Fc whenever it is called with DF = 0, RSP = rsp - 80
            and a memory that agrees with m outside the 80 + Fc bytes below
            rsp (hypothesis CMP); Fc < 2^61.  The sign of a comparison result
            v (the low 32 bits of RAX, so v < 2^32) is rank v: 0 if positive
            (key after element), 1 if zero, 2 if negative (bit 31 set).
   Output:  At the RET (0x164ef7), with elt i = b + i*w (mod 2^64): RSP = rsp;
            RBX, RBP, R12-R15 unchanged; memory unchanged outside the 80 + Fc
            bytes below rsp; and either RAX = elt i for some i < n with
            cf k (elt i) = 0, or RAX = 0 and, if the array is sorted as C11
            requires (bsorted: rank (cf k (elt i)) is non-decreasing in i < n),
            cf k (elt i) <> 0 for every i < n.
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.bsearch_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_compose CoqEtTu.lib.x64_callback.
Require Import CoqEtTu.proofs.lfind_proof.
Open Scope N.

(* sign class of a comparison result: 0 positive, 1 zero, 2 negative *)
Definition rank (v:N) := if v =? 0 then 1 else if 2^31 <=? v then 2 else 0.

Definition bsorted (cf:N -> N -> N) (k b w n:N) :=
  forall i j, i <= j -> j < n -> rank (cf k (elt b w i)) <= rank (cf k (elt b w j)).

Definition bres (cf:N -> N -> N) (k b w n r:N) :=
  (exists i, i < n /\ cf k (elt b w i) = 0 /\ r = elt b w i) \/
  (r = 0 /\ (bsorted cf k b w n -> forall i, i < n -> cf k (elt b w i) <> 0)).

Definition bsearch_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x164ef7 => true
  | _ => false end | _ => false end.

(* the loop state: the window [lo, lo+nel) *)
Definition bst (s0:store) (cf:N -> N -> N) (m k b n w f Fc lo nel:N) (st:store) :=
  stack_frame m (st V_MEM64) (s0 R_RSP) (80 + Fc) /\
  st V_MEM64 Ⓠ[s0 R_RSP ⊖ 8] = s0 R_R15 /\ st V_MEM64 Ⓠ[s0 R_RSP ⊖ 16] = s0 R_R14 /\
  st V_MEM64 Ⓠ[s0 R_RSP ⊖ 24] = s0 R_R13 /\ st V_MEM64 Ⓠ[s0 R_RSP ⊖ 32] = s0 R_R12 /\
  st V_MEM64 Ⓠ[s0 R_RSP ⊖ 40] = s0 R_RBP /\ st V_MEM64 Ⓠ[s0 R_RSP ⊖ 48] = s0 R_RBX /\
  st V_MEM64 Ⓠ[s0 R_RSP ⊖ 64] = k /\
  st R_RBP = elt b w lo /\ st R_RBX = nel /\ st R_R12 = w /\ st R_R14 = f /\
  st R_RSP = s0 R_RSP ⊖ 72 /\ st R_DF = 0 /\ lo + nel <= n /\
  (bsorted cf k b w n -> (forall j, j < lo -> rank (cf k (elt b w j)) = 0) /\
                         (forall j, lo + nel <= j -> j < n -> rank (cf k (elt b w j)) = 2)).

Definition bsearch_invs (s0:store) (m k b n w f:N) (cf:N -> N -> N) (Fc:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0x164e8c => Some (st V_MEM64 = m /\ st R_RDI = k /\ st R_RSI = b /\ st R_RDX = n /\ st R_RCX = w /\
                      st R_R8 = f /\ st R_RSP = s0 R_RSP /\ st R_DF = 0 /\ callee_saved_eq s0 st)
  | 0x164eb0 => Some (exists lo nel, bst s0 cf m k b n w f Fc lo nel st)
  | 0x164ecd => Some (exists lo nel, bst s0 cf m k b n w f Fc lo nel st /\ 0 < nel /\
                      st R_R13 = nel / 2 /\ st R_R15 = elt b w (lo + nel / 2) /\
                      st R_RDI = k /\ st R_RSI = elt b w (lo + nel / 2))
  | 0x164ef7 => Some (bres cf k b w n (st R_RAX) /\ stack_frame m (st V_MEM64) (s0 R_RSP) (80 + Fc) /\
                      st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st)
  | _ => None
  end | _ => None end.

Lemma bsearch_invs_code: forall s0 m k b n w f cf Fc a s t, bsearch_amd64 s a = None ->
  bsearch_invs s0 m k b n w f cf Fc ((Addr a,s)::t) = None.
Proof.
  intros s0 m k b n w f cf Fc a s t. unfold bsearch_invs, bsearch_amd64.
  repeat first [ reflexivity | discriminate | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
Qed.

Lemma bsearch_exit_code: forall a s t, bsearch_amd64 s a = None -> bsearch_exit ((Addr a,s)::t) = false.
Proof.
  intros a s t. unfold bsearch_exit, bsearch_amd64.
  repeat first [ reflexivity | discriminate | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
Qed.

Lemma rank_nz: forall v, rank v <> 1 -> v <> 0.
Proof. intros v H E. subst v. apply H. reflexivity. Qed.

Lemma elt_add: forall b w lo q, (q * w + elt b w lo) mod 2^64 = elt b w (lo + q).
Proof. intros. unfold elt. rewrite N.add_mod_idemp_r by discriminate. f_equal. ring. Qed.

Lemma elt_add1: forall b w i, (elt b w i + w) mod 2^64 = elt b w (i + 1).
Proof. intros. unfold elt. rewrite N.add_mod_idemp_l by discriminate. f_equal. ring. Qed.

Lemma shr1: forall x, x >> 1 = x / 2.
Proof. intro. rewrite N.shiftr_div_pow2. reflexivity. Qed.

Lemma rank_le2: forall v, rank v <= 2.
Proof. intro v. unfold rank. destruct (v =? 0), (2^31 <=? v); lia. Qed.

Lemma rank_neg: forall v, v <> 0 -> 2^31 <= v -> rank v = 2.
Proof. intros v Z N. unfold rank. apply N.eqb_neq in Z. apply N.leb_le in N. rewrite Z, N. reflexivity. Qed.

Lemma rank_pos: forall v, v <> 0 -> ~ 2^31 <= v -> rank v = 0.
Proof.
  intros v Z N. unfold rank. apply N.eqb_neq in Z. rewrite Z.
  destruct (2^31 <=? v) eqn:L. apply N.leb_le in L. contradiction. reflexivity.
Qed.

Lemma sgn32: forall r, slt 32 ((r >> 0) mod 2^32 .& (r >> 0) mod 2^32) 0 = (2^31 <=? r mod 2^32).
Proof.
  intro r. rewrite N.shiftr_0_r, N.land_diag, slt32_0 by (apply N.mod_lt; discriminate).
  apply testbit31_ge, N.mod_lt. discriminate.
Qed.

Lemma msub_small: forall x y, y <= x < 2^64 -> msub 64 x y = x - y.
Proof.
  intros x y H. unfold msub. change (2^64) with 18446744073709551616 in *. rewrite (N.mod_small y) by lia.
  replace (x + (18446744073709551616 - y)) with ((x - y) + 1 * 18446744073709551616) by lia.
  rewrite N.mod_add by discriminate. apply N.mod_small. lia.
Qed.

Theorem bsearch_correct:
  forall prog pc s0 t s' x' m k b n w f cf Fc
         (BSEARCH: prog_subset bsearch_amd64 prog) (PC: prog_subset pc prog) (WTC: welltyped_prog x64typctx pc)
         (DISJ: forall s a, pc s a <> None -> bsearch_amd64 s a = None)
         (CMP: forall s1, models x64typctx s1 -> stack_frame m (s1 V_MEM64) (s0 R_RSP) (80 + Fc) ->
               s1 R_RSP = s0 R_RSP ⊖ 80 -> s1 R_DF = 0 -> cb_contract pc f cf Fc s1)
         (ENTRY: startof t (x',s') = (Addr 0x164e8c, s0))
         (MDL: models x64typctx s0)
         (MEM: s0 V_MEM64 = m) (K: s0 R_RDI = k) (B: s0 R_RSI = b) (Nn: s0 R_RDX = n) (W: s0 R_RCX = w)
         (F: s0 R_R8 = f) (DF: s0 R_DF = 0) (FCB: Fc < 2^61),
  satisfies_all prog (bsearch_invs s0 m k b n w f cf Fc) bsearch_exit ((x',s')::t).
Proof.
  intros prog pc s0 t s' x' m k b n w f cf Fc BSEARCH PC WTC DISJ CMP ENTRY MDL MEM K B Nn W F DF FCB.
  assert (RB: s0 R_RSP < 2^64) by (apply (MDL R_RSP 64); reflexivity).
  assert (NB: n < 2^64) by (rewrite <- Nn; apply (MDL R_RDX 64); reflexivity).
  change (2^61) with 2305843009213693952 in FCB.
  set (p := updateall2 pc bsearch_amd64).
  assert (WTP: welltyped_prog x64typctx p) by (apply cb_welltyped; [exact WTC | exact bsearch_amd64.welltyped]).
  eapply satisfies_all_pmono with (p1:=p).
  { apply updateall2_lub; assumption. }
  { intros a s1 t1 EXIT NOCODE. apply bsearch_invs_code.
    unfold p, updateall2, updateall in NOCODE. destruct (bsearch_amd64 s1 a) eqn:LA; [discriminate NOCODE|reflexivity]. }
  intros [x1 s1] t1 START.
  assert (START2: startof t1 (x1,s1) = (Addr 0x164e8c, s0)) by (etransitivity; [exact START | exact ENTRY]).
  clear START. rename START2 into START.
  apply prove_invs.
  simpl. rewrite START. x64_step. conj_tac. apply callee_saved_eq_refl.
  intros.
  erewrite startof_prefix in START; try eassumption.
  eapply models_at_invariant; try eassumption. intro MDL1.
  clear - PRE MDL MDL1 WTP DISJ CMP FCB RB NB WTC START.
  unfold p in PRE. rewrite precond_restrict in PRE by first [exact DISJ | apply bsearch_invs_code].
  destruct_inv 64 PRE.
  - (* entry *)
    destruct PRE as (MEM & RDI & RSI & RDX & RCX & R8 & RSP & DF & CS).
    repeat x64_step.
    assert (KB: k < 2^64) by (rewrite <- RDI; apply (MDL1 R_RDI 64); reflexivity).
    assert (BB: b < 2^64) by (rewrite <- RSI; apply (MDL1 R_RSI 64); reflexivity).
    pose proof CS as (C1 & C2 & C3 & C4 & C5 & C6).
    exists 0, n. unfold bst. cb_reg. rewrite ?C1, ?C2, ?C3, ?C4, ?C5, ?C6.
    split. cb_fr.
    do 6 (split; [cb_slot; apply (MDL _ 64); reflexivity|]).
    split. cb_slot. exact KB.
    split. unfold elt. rewrite N.mul_0_l, N.add_0_r, N.mod_small by exact BB. reflexivity.
    repeat split; try (assumption || reflexivity || lia).
    all: intros; lia.
  - (* loop head *)
    destruct PRE as (lo & nel & SF & Q8 & Q16 & Q24 & Q32 & Q40 & Q48 & Q64 & RBP & RBX & R12 & R14 & RSP & DF & WIN & SORT).
    repeat x64_step.
    + apply N.eqb_eq in BC. subst nel.
      split. right. split. reflexivity. intros SO i I. destruct (SORT SO) as [LO HI].
      apply rank_nz. destruct (N.lt_ge_cases i lo) as [L|L]. rewrite (LO i L). discriminate. rewrite (HI i) by lia. discriminate.
      split. exact SF. split. reflexivity. unfold callee_saved_eq. cb_reg.
      rewrite Q8, Q16, Q24, Q32, Q40, Q48. repeat split.
    + apply N.eqb_neq in BC. exists lo, nel. rewrite shr1, elt_add, Q64.
      split. unfold bst. cb_reg. do 15 (split; [first [assumption | reflexivity]|]). exact SORT.
      repeat split. lia.
  - (* call cmp(key, elt mid) *)
    destruct PRE as (lo & nel & (SF & Q8 & Q16 & Q24 & Q32 & Q40 & Q48 & Q64 & RBP & RBX & R12 & R14 & RSP & DF & WIN & SORT) & NZ & R13 & R15 & RDI & RSI).
    x64_step.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s3 := S) end.
    apply (models_after_steps p _ _ _ _ s3 nil _ s2 t0 MDL1 WTP). intro MDL3.
    assert (S3M: s3 V_MEM64 = s2 V_MEM64 [Ⓠs0 R_RSP ⊖ 80 := 0x164ed0]) by reflexivity.
    assert (S3R: s3 R_RSP = s0 R_RSP ⊖ 80) by reflexivity.
    assert (S3F: stack_frame m (s3 V_MEM64) (s0 R_RSP) (80 + Fc)) by (rewrite S3M; apply stack_frame_store; [cb_blia|cb_blia|exact SF]).
    assert (RET: cb_ret s3 = 0x164ed0) by (unfold cb_ret; rewrite S3M, S3R, slot_same; reflexivity).
    eapply (call_ret p pc _ _ f 0x164ed0 (cb_post cf Fc s3)).
    + apply cb_subset, DISJ.
    + intro s. unfold p, updateall2, updateall. destruct (bsearch_amd64 s 0x164ed0) eqn:L. discriminate.
      vm_compute in L. discriminate L.
    + intros a s t PCA. split. apply bsearch_invs_code, DISJ, PCA. apply bsearch_exit_code, DISJ, PCA.
    + intros. split; reflexivity.
    + intros t xs' S. pose proof (CMP s3 MDL3 S3F S3R DF t xs' S) as C. rewrite RET in C. exact C.
    + intros s' t2 ENTRY' PST.
      apply (models_after_steps p _ _ _ _ s' t2 _ s2 t0 MDL1 WTP). intro MDL4.
      destruct PST as (RAX & SF' & RSP' & CS' & DF').
      set (mid := lo + nel / 2) in *.
      assert (C: s' R_RAX mod 2^32 = cf k (elt b w mid)) by (rewrite RAX; unfold s3; cb_reg; rewrite RDI, RSI; reflexivity).
      rewrite S3R in SF', RSP'.
      assert (RSP4: s' R_RSP = s0 R_RSP ⊖ 72) by (rewrite RSP'; mlia).
      assert (F4: stack_frame m (s' V_MEM64) (s0 R_RSP) (80 + Fc)) by (apply (frame_compose _ (s3 V_MEM64)); [exact S3F | exact SF' | cb_blia]).
      assert (SL: forall j, 8 <= j <= 72 -> s' V_MEM64 Ⓠ[s0 R_RSP ⊖ j] = s2 V_MEM64 Ⓠ[s0 R_RSP ⊖ j]).
      { intros j J. rewrite (slot_frame _ _ _ 80 Fc) by first [exact SF' | cb_blia]. rewrite S3M, slot_other by cb_blia. reflexivity. }
      destruct CS' as (D1 & D2 & D3 & D4 & D5 & D6). unfold s3 in D1, D2, D3, D4, D5, D6, DF'.
      cb_regin D1; cb_regin D2; cb_regin D3; cb_regin D4; cb_regin D5; cb_regin D6; cb_regin DF'.
      clear RAX RSP' SF' ENTRY' S3F MDL3 RET.
      repeat x64_step.
      all: assert (QL: nel / 2 < nel) by (apply N.div_lt; lia).
      all: assert (MN: mid < n) by (unfold mid; lia).
      * (* negative: keep the left half [lo, mid) *)
        rewrite sgn32, C in BC. apply N.leb_le in BC.
        assert (NZC: cf k (elt b w mid) <> 0) by (intro E; rewrite E in BC; apply BC; reflexivity).
        exists lo, (nel / 2). unfold bst. cb_reg. rewrite ?D2, ?D3, ?D5, ?DF', ?RBP, ?R12, ?R13, ?R14, ?DF.
        rewrite !SL by lia.
        do 8 (split; [first [exact F4 | assumption]|]).
        do 6 (split; [first [reflexivity | exact RSP4]|]).
        split. lia.
        intros SO. destruct (SORT SO) as [LO HI]. split. exact LO.
        intros j J1 J2. destruct (N.le_gt_cases (lo + nel) j) as [J|J]. apply HI; assumption.
        pose proof (SO mid j ltac:(unfold mid in *; lia) J2) as R. rewrite rank_neg in R by assumption.
        pose proof (rank_le2 (cf k (elt b w j))). lia.
      * (* zero: found *)
        rewrite ?N.shiftr_0_r, ?N.land_diag, C in BC0. apply N.eqb_eq in BC0.
        split. left. exists mid. split. exact MN. split. exact BC0. exact R15.
        split. exact F4. split. reflexivity. unfold callee_saved_eq. cb_reg.
        rewrite !SL by lia. rewrite Q8, Q16, Q24, Q32, Q40, Q48. repeat split.
      * (* positive: keep the right half (mid, lo+nel) *)
        rewrite sgn32, C in BC. apply N.leb_gt in BC.
        rewrite ?N.shiftr_0_r, ?N.land_diag, C in BC0. apply N.eqb_neq in BC0.
        exists (mid + 1), (nel - nel / 2 - 1). unfold bst. cb_reg. rewrite ?D1, ?D2, ?D3, ?D5, ?D6, ?DF', ?RBX, ?R12, ?R13, ?R15, ?R14, ?DF.
        rewrite !SL by lia.
        do 8 (split; [first [exact F4 | assumption]|]).
        split. apply elt_add1.
        split. assert (NB2: nel < 2^64) by lia.
          rewrite msub_small by lia. rewrite msub_small by lia. lia.
        do 4 (split; [first [reflexivity | exact RSP4]|]).
        split. unfold mid. lia.
        intros SO. destruct (SORT SO) as [LO HI]. split.
        -- intros j J. destruct (N.lt_ge_cases j lo) as [L|L]. apply LO, L.
           pose proof (SO j mid ltac:(lia) MN) as R. rewrite (rank_pos _ BC0) in R by lia. lia.
        -- intros j J1 J2. apply HI. unfold mid in J1. lia. exact J2.
Qed.
