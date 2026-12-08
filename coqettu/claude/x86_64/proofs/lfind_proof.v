(* lfind -- linear search of an array (musl x86_64, C), calling a comparison
   function through a pointer

   SEMANTICS
   ---------
   musl src/search/lsearch.c:

       void *lfind(const void *key, const void *base, size_t *nelp,
           size_t width, int (*compar)(const void *, const void *))
       {
           char ( *p)[width] = (void * )base;
           size_t n = *nelp;
           size_t i;
           for (i = 0; i < n; i++)
               if (compar(key, p[i]) == 0)
                   return p[i];
           return 0;
       }

   The key is spilled to the stack around the calls.  The comparison
   function is unknown code: its behaviour is the hypothesis CMP, the callback
   contract cb_contract of lib/x64_callback.v (it returns to its return
   address with RAX's low 32 bits = cf key elt, touching only its own Fc-byte
   stack frame and preserving RSP, RBX, RBP, R12-R15 and DF), composed with
   lfind's code by call_ret.

   SPECIFICATION (man 3 lsearch, Linux man-pages 6.9.1)
   ---------------------------------------------------
     lfind() and lsearch() perform a linear search for key in the array
     base which has *nmemb elements of size bytes each.  The comparison
     function referenced by compar is expected to have two arguments which
     point to the key object and to an array member, in that order, and
     which returns zero if the key object matches the array member, and
     nonzero otherwise.
     RETURN VALUE: lfind() returns a pointer to a matching member of the
     array, or NULL if no match is found.

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            lfind at 0x5ea22 (Ghidra image base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq with Claude's private overlay
            tools/lifter/pcode2coq_private.py; see programs/lfind_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = k (key), RSI = b (base), RDX = np (nelp), RCX = w (width),
            R8 = f (compar); RSP = rsp; DF = 0; m = memory; n = m[np] (8 bytes).
            The comparison function is a program pc (disjoint from lfind's
            code, entry f) satisfying cb_contract with result function cf
            and frame Fc whenever it is called with DF = 0, RSP = rsp - 80
            and a memory that agrees with m outside the 80 + Fc bytes below
            rsp (hypothesis CMP).  Precondition: np's 8
            bytes lie outside the 80 bytes below rsp; Fc < 2^61.
   Output:  At the RET (0x15ea7a), with elt i = b + i*w (mod 2^64): either
            RAX = elt i for the first i < n with cf k (elt i) = 0, or
            cf k (elt i) <> 0 for every i < n and RAX = 0.  Nothing outside the
            80 + Fc bytes below rsp changes; RSP = rsp; RBX, RBP, R12-R15
            unchanged.
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.lfind_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_compose CoqEtTu.lib.x64_callback.
Open Scope N.

Definition elt (b w i:N) := (b + i * w) mod 2^64.

(* the result of a linear search: the first match, or NULL if none *)
Definition lres (cf:N -> N -> N) (k b w n r:N) :=
  (exists i, i < n /\ (forall j, j < i -> cf k (elt b w j) <> 0) /\ cf k (elt b w i) = 0 /\ r = elt b w i) \/
  ((forall j, j < n -> cf k (elt b w j) <> 0) /\ r = 0).

Definition lfind_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x15ea7a => true
  | _ => false end | _ => false end.

(* the loop state: frame, saved registers, the spilled key, the registers *)
Definition lst (s0:store) (cf:N -> N -> N) (m k b np w f Fc i:N) (st:store) :=
  stack_frame m (st V_MEM64) (s0 R_RSP) (80 + Fc) /\
  st V_MEM64 Ⓠ[s0 R_RSP ⊖ 8] = s0 R_R15 /\ st V_MEM64 Ⓠ[s0 R_RSP ⊖ 16] = s0 R_R14 /\
  st V_MEM64 Ⓠ[s0 R_RSP ⊖ 24] = s0 R_R13 /\ st V_MEM64 Ⓠ[s0 R_RSP ⊖ 32] = s0 R_R12 /\
  st V_MEM64 Ⓠ[s0 R_RSP ⊖ 40] = s0 R_RBP /\ st V_MEM64 Ⓠ[s0 R_RSP ⊖ 48] = s0 R_RBX /\
  st V_MEM64 Ⓠ[s0 R_RSP ⊖ 64] = k /\
  st R_RBX = elt b w i /\ st R_R12 = i /\ st R_RBP = m Ⓠ[np] /\ st R_R14 = w /\ st R_R13 = f /\
  st R_RSP = s0 R_RSP ⊖ 72 /\ st R_DF = 0 /\
  (forall j, j < i -> cf k (elt b w j) <> 0).

Definition lfind_invs (s0:store) (m k b np w f:N) (cf:N -> N -> N) (Fc:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0x15ea22 => Some (st V_MEM64 = m /\ st R_RDI = k /\ st R_RSI = b /\ st R_RDX = np /\ st R_RCX = w /\
                      st R_R8 = f /\ st R_RSP = s0 R_RSP /\ st R_DF = 0 /\ callee_saved_eq s0 st)
  | 0x15ea4d => Some (exists i, i <= m Ⓠ[np] /\ lst s0 cf m k b np w f Fc i st)
  | 0x15ea5d => Some (exists i, i < m Ⓠ[np] /\ lst s0 cf m k b np w f Fc i st /\ st R_RDI = k /\ st R_RSI = elt b w i /\
                      st R_R15 = elt b w i)
  | 0x15ea7a => Some (lres cf k b w (m Ⓠ[np]) (st R_RAX) /\ stack_frame m (st V_MEM64) (s0 R_RSP) (80 + Fc) /\
                      st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st)
  | _ => None
  end | _ => None end.

Lemma lfind_invs_code: forall s0 m k b np w f cf Fc a s t, lfind_amd64 s a = None ->
  lfind_invs s0 m k b np w f cf Fc ((Addr a,s)::t) = None.
Proof.
  intros s0 m k b np w f cf Fc a s t. unfold lfind_invs, lfind_amd64.
  repeat first [ reflexivity | discriminate | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
Qed.

Lemma lfind_exit_code: forall a s t, lfind_amd64 s a = None -> lfind_exit ((Addr a,s)::t) = false.
Proof.
  intros a s t. unfold lfind_exit, lfind_amd64.
  repeat first [ reflexivity | discriminate | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
Qed.

Ltac regin H := repeat first [rewrite update_updated in H | rewrite update_frame in H by discriminate].

Ltac blia := change (2^62) with 4611686018427387904 in *; change (2^63) with 9223372036854775808 in *; lia.
Ltac fr_tac := repeat (apply stack_frame_store; [blia|blia|]); apply stack_frame_refl.
Ltac slot_tac := repeat (rewrite slot_other by blia); rewrite slot_same; apply N.mod_small.

Ltac reg := repeat first [rewrite update_updated | rewrite update_frame by discriminate].
Ltac sexact := match goal with H: ?T |- ?G => constr_eq T G; exact H end.

Theorem lfind_correct:
  forall prog pc s0 t s' x' m k b np w f cf Fc
         (LFIND: prog_subset lfind_amd64 prog) (PC: prog_subset pc prog) (WTC: welltyped_prog x64typctx pc)
         (DISJ: forall s a, pc s a <> None -> lfind_amd64 s a = None)
         (CMP: forall s1, models x64typctx s1 -> stack_frame m (s1 V_MEM64) (s0 R_RSP) (80 + Fc) ->
               s1 R_RSP = s0 R_RSP ⊖ 80 -> s1 R_DF = 0 -> cb_contract pc f cf Fc s1)
         (ENTRY: startof t (x',s') = (Addr 0x15ea22, s0))
         (MDL: models x64typctx s0)
         (MEM: s0 V_MEM64 = m) (K: s0 R_RDI = k) (B: s0 R_RSI = b) (NP: s0 R_RDX = np) (W: s0 R_RCX = w)
         (F: s0 R_R8 = f) (DF: s0 R_DF = 0)
         (NOV: ~ overlap 64 np 8 (s0 R_RSP ⊖ 80) 80) (FCB: Fc < 2^61),
  satisfies_all prog (lfind_invs s0 m k b np w f cf Fc) lfind_exit ((x',s')::t).
Proof.
  intros prog pc s0 t s' x' m k b np w f cf Fc LFIND PC WTC DISJ CMP ENTRY MDL MEM K B NP W F DF NOV FCB.
  assert (RB: s0 R_RSP < 2^64) by (apply (MDL R_RSP 64); reflexivity).
  change (2^61) with 2305843009213693952 in FCB.
  set (p := updateall2 pc lfind_amd64).
  assert (WTP: welltyped_prog x64typctx p) by (apply cb_welltyped; [exact WTC | exact lfind_amd64.welltyped]).
  eapply satisfies_all_pmono with (p1:=p).
  { apply updateall2_lub; assumption. }
  { intros a s1 t1 EXIT NOCODE. unfold lfind_invs.
    unfold p, updateall2, updateall in NOCODE. destruct (lfind_amd64 s1 a) eqn:LA; [discriminate NOCODE|].
    revert LA. unfold lfind_amd64.
    repeat first
    [ reflexivity | discriminate EXIT | discriminate
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ]. }
  intros [x1 s1] t1 START.
  assert (START2: startof t1 (x1,s1) = (Addr 0x15ea22, s0)) by (etransitivity; [exact START | exact ENTRY]).
  clear START. rename START2 into START.
  apply prove_invs.
  simpl. rewrite START. x64_step. conj_tac. apply callee_saved_eq_refl.
  intros.
  erewrite startof_prefix in START; try eassumption.
  eapply models_at_invariant; try eassumption. intro MDL1.
  clear - PRE MDL MDL1 WTP DISJ CMP NOV FCB RB WTC START.
  unfold p in PRE. rewrite precond_restrict in PRE by first [exact DISJ | apply lfind_invs_code].
  destruct_inv 64 PRE.
  - (* entry *)
    destruct PRE as (MEM & RDI & RSI & RDX & RCX & R8 & RSP & DF & CS).
    pose proof CS as (C1 & C2 & C3 & C4 & C5 & C6).
    repeat x64_step.
    assert (KB: k < 2^64) by (rewrite <- RDI; apply (MDL1 R_RDI 64); reflexivity).
    assert (BB: b < 2^64) by (rewrite <- RSI; apply (MDL1 R_RSI 64); reflexivity).
    exists 0. split. lia. unfold lst. reg.
    split. fr_tac.
    do 6 (split; [slot_tac; apply (MDL _ 64); reflexivity|]).
    split. slot_tac. exact KB.
    split. unfold elt. rewrite N.mul_0_l, N.add_0_r, N.mod_small by exact BB. reflexivity.
    split. reflexivity.
    split. apply (frame_read8 _ _ (s0 R_RSP) 80). fr_tac. blia. exact NOV.
    repeat split; try assumption. intros j J. lia.
  - (* loop head *)
    destruct PRE as (i & IN & SF & Q8 & Q16 & Q24 & Q32 & Q40 & Q48 & Q64 & RBX & R12 & RBP & R14 & R13 & RSP & DF & NM).
    repeat x64_step.
    + apply N.eqb_eq in BC. split. right. split. intros j J. apply NM. lia. reflexivity.
      split. exact SF. split. reflexivity. unfold callee_saved_eq. reg.
      rewrite Q8, Q16, Q24, Q32, Q40, Q48. repeat split.
    + apply N.eqb_neq in BC. exists i. split. lia. unfold lst. reg. rewrite Q64.
      repeat split; first [assumption | reflexivity].
  - (* call compar(key, elt i) *)
    destruct PRE as (i & IN & (SF & Q8 & Q16 & Q24 & Q32 & Q40 & Q48 & Q64 & RBX & R12 & RBP & R14 & R13 & RSP & DF & NM) & RDI & RSI & R15).
    x64_step.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s3 := S) end.
    apply (models_after_steps p _ _ _ _ s3 nil _ s2 t0 MDL1 WTP). intro MDL3.
    assert (S3M: s3 V_MEM64 = s2 V_MEM64 [Ⓠs0 R_RSP ⊖ 80 := 0x15ea60]) by reflexivity.
    assert (S3R: s3 R_RSP = s0 R_RSP ⊖ 80) by reflexivity.
    assert (S3F: stack_frame m (s3 V_MEM64) (s0 R_RSP) (80 + Fc)) by (rewrite S3M; apply stack_frame_store; [blia|blia|exact SF]).
    assert (RET: cb_ret s3 = 0x15ea60) by (unfold cb_ret; rewrite S3M, S3R, slot_same; reflexivity).
    eapply (call_ret p pc _ _ f 0x15ea60 (cb_post cf Fc s3)).
    + apply cb_subset, DISJ.
    + intro s. unfold p, updateall2, updateall. destruct (lfind_amd64 s 0x15ea60) eqn:L. discriminate.
      vm_compute in L. discriminate L.
    + intros a s t PCA. split. apply lfind_invs_code, DISJ, PCA. apply lfind_exit_code, DISJ, PCA.
    + intros. split; reflexivity.
    + intros t xs' S. pose proof (CMP s3 MDL3 S3F S3R DF t xs' S) as C. rewrite RET in C. exact C.
    + intros s' t2 ENTRY' PST.
      apply (models_after_steps p _ _ _ _ s' t2 _ s2 t0 MDL1 WTP). intro MDL4.
      destruct PST as (RAX & SF' & RSP' & CS' & DF').
      assert (C: s' R_RAX mod 2^32 = cf k (elt b w i)) by (rewrite RAX; unfold s3; reg; rewrite RDI, RSI; reflexivity).
      rewrite S3R in SF', RSP'.
      assert (RSP4: s' R_RSP = s0 R_RSP ⊖ 72) by (rewrite RSP'; mlia).
      assert (F4: stack_frame m (s' V_MEM64) (s0 R_RSP) (80 + Fc)) by (apply (frame_compose _ (s3 V_MEM64)); [exact S3F | exact SF' | blia]).
      assert (SL: forall j, 8 <= j <= 72 -> s' V_MEM64 Ⓠ[s0 R_RSP ⊖ j] = s2 V_MEM64 Ⓠ[s0 R_RSP ⊖ j]).
      { intros j J. rewrite (slot_frame _ _ _ 80 Fc) by first [exact SF' | blia]. rewrite S3M, slot_other by blia. reflexivity. }
      destruct CS' as (D1 & D2 & D3 & D4 & D5 & D6). unfold s3 in D1, D2, D3, D4, D5, D6, DF'. regin D1; regin D2; regin D3; regin D4; regin D5; regin D6; regin DF'.
      rewrite C in *.
      clear RAX RSP' SF' ENTRY' S3F MDL3 RET.
      assert (NB: m Ⓠ[np] < 2^64) by apply getmem_bound.
      repeat x64_step.
      * rewrite C in BC. apply N.eqb_eq in BC.
        split. left. exists i. split. exact IN. split. exact NM. split. exact BC. exact R15.
        split. exact F4. split. reflexivity. unfold callee_saved_eq. reg.
        rewrite !SL by lia. rewrite Q8, Q16, Q24, Q32, Q40, Q48. repeat split.
      * rewrite C in BC. apply N.eqb_neq in BC.
        exists (1 + i). split. lia. unfold lst. reg. rewrite RBX, R12, R14, D2, D4, DF', RBP, DF.
        rewrite !SL by lia.
        split. exact F4.
        do 7 (split; [sexact|]).
        split. unfold elt. rewrite N.add_mod_idemp_l by discriminate. f_equal. lia.
        split. apply N.mod_small. lia.
        do 5 (split; [first [reflexivity | exact RSP4]|]).
        intros j J. destruct (N.eq_dec j i) as [->|NE]. exact BC. apply NM. lia.
Qed.
