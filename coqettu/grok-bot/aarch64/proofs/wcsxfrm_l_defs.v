(* wcsxfrm_l: program (wcsxfrm_l + wcslen + wmemcpy), frame, pre/postcondition and
   the level-indexed invariant family (wcslen level 0, wmemcpy level 1, wcsxfrm_l level 2).
   Full header (SEMANTICS, man-page SPECIFICATION, PROVENANCE, I/O specification)
   is in wcsxfrm_l_proof.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith Lia List.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokProgSubset.
From Grok.lifted Require wcsxfrm_l_armv8.
From Grok.lifted Require wcslen_armv8 wmemcpy_armv8.
From Grok.lib Require Import GrokCommon GrokStep GrokKeep GrokFrame.
From Grok.proofs Require wcslen_proof wmemcpy_proof.
Import ARM8Notations.
Open Scope N.

Definition wx_prog : program :=
  updateall2 (updateall2 wcsxfrm_l_armv8.wcsxfrm_l_armv8 wcslen_armv8.wcslen_armv8) wmemcpy_armv8.wmemcpy_armv8.

(* wcsxfrm_l's 48-byte frame: X29, X30 at sp-48/-40, X19 at sp-32, src, n at sp-16/-8 *)
Definition wx_frame (sp mem raddr q n x29 x19 : N) :=
  mem [Ⓠ sp ⊖ 48 := x29] [Ⓠ sp ⊖ 40 := raddr] [Ⓠ sp ⊖ 32 := x19] [Ⓠ sp ⊖ 16 := q] [Ⓠ sp ⊖ 8 := n].

(* Precondition: src q holds a wide string of length L (< 2^61) lying below the
   frame; the words wcsxfrm_l writes (L+1 of them if L < n, else n) lie below the frame. *)
Definition wx_pre (sp mem d q n L : N) :=
  wcslen_proof.wcs_nilfree mem q L /\ mem Ⓓ[q + 4*L] = 0 /\ L < 2^61 /\
  48 <= sp /\ sp < 2^64 /\ q + 4*L + 4 <= sp - 48 /\
  (L < n -> d + 4*L + 4 <= sp - 48) /\ (n <= L -> d + 4*n <= sp - 48).

(* Postcondition at the RET: X0 = L, SP/X29/X30/X19 restored, and memory is
   - L < n:       the frame memory with L at sp-16, then L+1 words q -> d (wmemcpy);
   - n = 0:       the frame memory (dest untouched);
   - 0 < n <= L:  the frame memory with n-1 at sp-16 and L at sp-8, then n-1 words
                  q -> d, then a zero word at d + 4(n-1). *)
Definition wx_post (sp mem raddr d q n x29 x19 L : N) (s:store) :=
  let C0 := wx_frame sp mem raddr q n x29 x19 in
  s R_X0 = L /\ s R_SP = sp /\ s R_X29 = x29 /\ s R_X30 = raddr /\ s R_X19 = x19 /\
  ((L < n /\ s V_MEM64 = wmemcpy_proof.wcpy (C0 [Ⓠ sp ⊖ 16 := L]) d q (N.to_nat (L + 1))) \/
   (n = 0 /\ s V_MEM64 = C0) \/
   (0 < n /\ n <= L /\
    s V_MEM64 = (wmemcpy_proof.wcpy (C0 [Ⓠ sp ⊖ 16 := n - 1] [Ⓠ sp ⊖ 8 := L]) d q (N.to_nat (n - 1)))
                  [Ⓓ d + 4 * (n - 1) := 0])).

Definition wx_K (d:N) := (R_X19, d) :: nil.

Section Invariants.
  (* cm, cr, cn: memory, return address and count of the current wmemcpy call *)
  Variables (sp mem raddr d q n x29 x19 L cm cr cn : N).
  Definition wx_M := wx_frame sp mem raddr q n x29 x19.
  Definition invs T (Inv Post: inv_type T) (NoInv:T) (s:store) (a:addr) : T :=
    match a with
    | 0x1284c4 => Inv 2 (s R_X0 = d /\ s R_X1 = q /\ s R_X2 = n /\ s V_MEM64 = mem /\ s R_SP = sp /\
                         s R_X30 = raddr /\ s R_X29 = x29 /\ s R_X19 = x19)
    | 0x128500 => Post 2 (wx_post sp mem raddr d q n x29 x19 L s)
    | 0x15fc18 | 0x15fc24 | 0x15fc34 =>
        wcslen_proof.invs (sp ⊖ 48) wx_M 0x1284e0 q T
          (fun m P => Inv m (P /\ keepl_st (wx_K d) s)) (fun m P => Post m (P /\ keepl_st (wx_K d) s)) NoInv s a
    | 0x16022c | 0x160240 | 0x160248 =>
        wmemcpy_proof.invs (sp ⊖ 48) cm cr d q cn T
          (fun m P => Inv (m + 1) (P /\ keepl_st (wx_K d) s)) (fun m P => Post (m + 1) (P /\ keepl_st (wx_K d) s)) NoInv s a
    | _ => NoInv
    end.
  Definition wx_exits2 := make_exits 2 wx_prog invs.
  Definition wx_invs2 := make_invs 2 wx_prog invs.
  Definition wx_exits1 := make_exits 1 wx_prog invs.
  Definition wx_invs1 := make_invs 1 wx_prog invs.
  Definition wx_exits0 := make_exits 0 wx_prog invs.
  Definition wx_invs0 := make_invs 0 wx_prog invs.
End Invariants.

Ltac contains_tac SC :=
  repeat first
  [ exact SC | discriminate SC | (rewrite SC; reflexivity)
  | match goal with |- context [match ?n with _ => _ end] => is_var n; destruct n end ].

Lemma wx_contains_len: prog_subset wcslen_armv8.wcslen_armv8 wx_prog.
Proof.
  intros s a insn SC. unfold wx_prog, updateall2, updateall, wmemcpy_armv8.wmemcpy_armv8.
  unfold wcslen_armv8.wcslen_armv8 in SC |- *. contains_tac SC.
Qed.
Lemma wx_contains_cpy: prog_subset wmemcpy_armv8.wmemcpy_armv8 wx_prog.
Proof. apply prog_subset_updateall2. Qed.

Theorem wx_prog_welltyped: welltyped_prog arm8typctx wx_prog.
Proof.
  intros s a. unfold wx_prog, updateall2, updateall.
  destruct (wmemcpy_armv8.wmemcpy_armv8 s a) as [[sz q]|] eqn:T0.
    pose proof (wmemcpy_proof.wmemcpy_welltyped s a) as WT. rewrite T0 in WT. exact WT.
  destruct (wcslen_armv8.wcslen_armv8 s a) as [[sz q]|] eqn:T1.
    pose proof (wcslen_proof.wcslen_welltyped s a) as WT. rewrite T1 in WT. exact WT.
    apply wcsxfrm_l_armv8.welltyped.
Qed.

Lemma wx_prog_mono: ∀ prog, prog_subset wcsxfrm_l_armv8.wcsxfrm_l_armv8 prog ->
  prog_subset wcslen_armv8.wcslen_armv8 prog -> prog_subset wmemcpy_armv8.wmemcpy_armv8 prog -> prog_subset wx_prog prog.
Proof.
  intros prog P2 P1 P0 s a insn H. unfold wx_prog, updateall2, updateall in H.
  destruct (wmemcpy_armv8.wmemcpy_armv8 s a) eqn:E0; [inversion H; subst; apply P0; exact E0|].
  destruct (wcslen_armv8.wcslen_armv8 s a) eqn:E1; [inversion H; subst; apply P1; exact E1|].
  apply P2; exact H.
Qed.

(* reads above the words written by wmemcpy's wcpy are unaffected *)
Lemma wcpy_read_above: ∀ m e q k len a, e + 4 * N.of_nat k <= a -> a < 2^64 -> a + len <= 2^64 ->
  getmem 64 LittleE len (wmemcpy_proof.wcpy m e q k) a = getmem 64 LittleE len m a.
Proof.
  induction k; intros len a H1 H0 H2. reflexivity.
  cbn [wmemcpy_proof.wcpy]. rewrite N.shiftl_mul_pow2. change (2^2) with 4.
  change (2^64) with 18446744073709551616 in *.
  rewrite getmem_setmem_below by lia. apply IHk; change (2^64) with 18446744073709551616; lia.
Qed.
