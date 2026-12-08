(* wcpncpy: program (wcpncpy + wcsncpy + wmemset + wcsnlen + wmemchr), frame,
   pre/postcondition and the level-indexed invariant family (wmemset 0, wcsncpy 1,
   wmemchr 2, wcsnlen 3, wcpncpy 4).
   Full header (SEMANTICS, man-page SPECIFICATION, PROVENANCE, I/O specification)
   is in wcpncpy_proof.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith Lia List.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokProgSubset.
From Grok.lifted Require wcpncpy_armv8.
From Grok.lifted Require wcsncpy_armv8 wmemset_armv8 wcsnlen_armv8 wmemchr_armv8.
From Grok.lib Require Import GrokCommon GrokStep GrokKeep GrokFrame.
From Grok.proofs Require wcslen_proof wcscpy_proof wmemset_proof wcsncpy_proof wcsnlen_proof.
Import ARM8Notations.
Open Scope N.

Definition wp_prog : program :=
  updateall2 (updateall2 wcpncpy_armv8.wcpncpy_armv8 wcsncpy_proof.wcsncpy_prog) wcsnlen_proof.wcsnlen_prog.

(* wcpncpy's 48-byte frame: X29, X30 at sp-48/-40, X19, X20 at sp-32/-24, X21 at sp-16 *)
Definition wp_frame (sp mem raddr x19 x20 x21 x29 : N) :=
  mem [Ⓠ sp ⊖ 48 := x29] [Ⓠ sp ⊖ 40 := raddr] [Ⓠ sp ⊖ 32 := x19] [Ⓠ sp ⊖ 24 := x20] [Ⓠ sp ⊖ 16 := x21].

(* Precondition: K = min(wcslen(q), n): the first K words at q are nonzero and the
   word at q+4K is zero unless K = n; q is not the null page address 0; the source
   q..q+4K+4 and the destination d..d+4n lie below sp-80 (below the frames of
   wcpncpy, wcsncpy and wcsnlen) and do not overlap. *)
Definition wp_pre (sp mem d q n K : N) :=
  K <= n /\ wcslen_proof.wcs_nilfree mem q K /\ (K = n \/ mem Ⓓ[q + 4*K] = 0) /\ 0 < q /\
  80 <= sp /\ sp < 2^64 /\ d + 4*n <= sp - 80 /\ q + 4*K + 4 <= sp - 80 /\
  (q + 4*K + 4 <= d \/ d + 4*n <= q).

Section Invariants.
  Variables (sp mem raddr d q n x19 x20 x21 x29 K : N).
  Definition wp_M := wp_frame sp mem raddr x19 x20 x21 x29.
  (* memory after wcsncpy returns: its frame, then K words q -> d, then n-K zero words *)
  Definition wp_W1 :=
    wmemset_proof.wset (wcscpy_proof.wcpy (wcsncpy_proof.ncpy_frame (sp ⊖ 48) wp_M 0x15fa50 x19 (sp ⊖ 48)) d q (N.to_nat K))
                       (d + 4*K) 0 (N.to_nat (n - K)).
  (* memory after wcsnlen returns: its frame written below ours *)
  Definition wp_W2 := wcsnlen_proof.frame_mem (sp ⊖ 48) wp_W1 0x15fa60 d q (sp ⊖ 48).
  Definition wp_KS := (R_X20, q) :: (R_X21, n) :: nil.
  Definition wp_post (s:store) :=
    s R_X0 = d + 4*K /\ s R_SP = sp /\ s R_X30 = raddr /\ s R_X19 = x19 /\ s R_X20 = x20 /\
    s R_X21 = x21 /\ s R_X29 = x29 /\ s V_MEM64 = wp_W2.
  Definition invs T (Inv Post: inv_type T) (NoInv:T) (s:store) (a:addr) : T :=
    match a with
    | 0x15fa34 => Inv 4 (s R_X0 = d /\ s R_X1 = q /\ s R_X2 = n /\ s V_MEM64 = mem /\ s R_SP = sp /\
                         s R_X30 = raddr /\ s R_X19 = x19 /\ s R_X20 = x20 /\ s R_X21 = x21 /\ s R_X29 = x29)
    | 0x15fa70 => Post 4 (wp_post s)
    | 0x15fd70 | 0x15fd8c | 0x15fd9c | 0x15fdb0 | 0x160294 | 0x1602a4 | 0x1602ac =>
        wcsncpy_proof.invs (sp ⊖ 48) wp_M 0x15fa50 d q n x19 (sp ⊖ 48) K T
          (fun m P => Inv m (P /\ keepl_st wp_KS s)) (fun m P => Post m (P /\ keepl_st wp_KS s)) NoInv s a
    | 0x15fdb4 | 0x15fdec | 0x1601d0 | 0x1601d8 | 0x1601f4 =>
        wcsnlen_proof.invs (sp ⊖ 48) wp_W1 0x15fa60 q n 0 d q (sp ⊖ 48) T
          (fun m P => Inv (m + 2) P) (fun m P => Post (m + 2) P) NoInv s a
    | _ => NoInv
    end.
  Definition wp_exits4 := make_exits 4 wp_prog invs.
  Definition wp_invs4 := make_invs 4 wp_prog invs.
  Definition wp_exits3 := make_exits 3 wp_prog invs.
  Definition wp_invs3 := make_invs 3 wp_prog invs.
  Definition wp_exits1 := make_exits 1 wp_prog invs.
  Definition wp_invs1 := make_invs 1 wp_prog invs.
End Invariants.

Ltac contains_tac SC :=
  repeat first
  [ exact SC | discriminate SC | (rewrite SC; reflexivity)
  | match goal with |- context [match ?n with _ => _ end] => is_var n; destruct n end ].

Lemma wp_contains_ncpy: prog_subset wcsncpy_proof.wcsncpy_prog wp_prog.
Proof.
  intros s a insn SC. unfold wp_prog, wcsnlen_proof.wcsnlen_prog, updateall2, updateall,
    wcsnlen_armv8.wcsnlen_armv8, wmemchr_armv8.wmemchr_armv8.
  unfold wcsncpy_proof.wcsncpy_prog, updateall2, updateall, wcsncpy_armv8.wcsncpy_armv8, wmemset_armv8.wmemset_armv8 in SC |- *.
  contains_tac SC.
Qed.
Lemma wp_contains_nlen: prog_subset wcsnlen_proof.wcsnlen_prog wp_prog.
Proof. apply prog_subset_updateall2. Qed.

Lemma ncpy_contains: prog_subset wcsncpy_armv8.wcsncpy_armv8 wcsncpy_proof.wcsncpy_prog.
Proof.
  intros s a insn SC. unfold wcsncpy_proof.wcsncpy_prog, updateall2, updateall, wmemset_armv8.wmemset_armv8.
  unfold wcsncpy_armv8.wcsncpy_armv8 in SC |- *. contains_tac SC.
Qed.

Theorem wp_prog_welltyped: welltyped_prog arm8typctx wp_prog.
Proof.
  intros s a. unfold wp_prog, updateall2 at 1, updateall.
  destruct (wcsnlen_proof.wcsnlen_prog s a) as [[sz q]|] eqn:T0.
    pose proof (wcsnlen_proof.wcsnlen_prog_welltyped s a) as WT. rewrite T0 in WT. exact WT.
  unfold updateall2, updateall.
  destruct (wcsncpy_proof.wcsncpy_prog s a) as [[sz q]|] eqn:T1.
    pose proof (wcsncpy_proof.wcsncpy_prog_welltyped s a) as WT. rewrite T1 in WT. exact WT.
    apply wcpncpy_armv8.welltyped.
Qed.

Lemma wp_prog_mono: ∀ prog, prog_subset wcpncpy_armv8.wcpncpy_armv8 prog ->
  prog_subset wcsncpy_armv8.wcsncpy_armv8 prog -> prog_subset wmemset_armv8.wmemset_armv8 prog ->
  prog_subset wcsnlen_armv8.wcsnlen_armv8 prog -> prog_subset wmemchr_armv8.wmemchr_armv8 prog ->
  prog_subset wp_prog prog.
Proof.
  intros prog P4 P3 P2 P1 P0 s a insn H. unfold wp_prog, updateall2 at 1, updateall in H.
  destruct (wcsnlen_proof.wcsnlen_prog s a) eqn:E0.
    inversion H; subst. unfold wcsnlen_proof.wcsnlen_prog, updateall2, updateall in E0.
    destruct (wmemchr_armv8.wmemchr_armv8 s a) eqn:E1; [inversion E0; subst; apply P0; exact E1|].
    apply P1; exact E0.
  unfold updateall2, updateall in H.
  destruct (wcsncpy_proof.wcsncpy_prog s a) eqn:E1.
    inversion H; subst. apply (wcsncpy_proof.wcsncpy_prog_mono prog P3 P2). exact E1.
  apply P4; exact H.
Qed.
