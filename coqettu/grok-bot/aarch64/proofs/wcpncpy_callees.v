(* wcpncpy: the wcsncpy (levels 1/0) and wcsnlen (levels 3/2) proofs transferred into
   the wcpncpy invariant family (GrokCall2 + GrokExits, GrokKeep for X20/X21 across wcsncpy).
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
From Grok.lib Require Import GrokCommon GrokStep GrokKeep GrokExits GrokCall2.
From Grok.proofs Require wcslen_proof wcscpy_proof wmemset_proof wcsncpy_proof wcsnlen_proof.
From Grok.proofs Require Import wcpncpy_defs.
Import ARM8Notations.
Open Scope N.

Ltac enum_code IL :=
  match type of IL with context [match ?a with _ => _ end] =>
    destruct a as [|q0]; [discriminate IL|]; repeat (destruct q0 as [q0|q0|]; try discriminate IL) end.

Ltac ncpy_unf IL := unfold wcsncpy_proof.wcsncpy_prog, updateall2, updateall, wcsncpy_armv8.wcsncpy_armv8,
  wmemset_armv8.wmemset_armv8 in IL.
Ltac nlen_unf IL := unfold wcsnlen_proof.wcsnlen_prog, updateall2, updateall, wcsnlen_armv8.wcsnlen_armv8,
  wmemchr_armv8.wmemchr_armv8 in IL.

Lemma ncpy_noassign: ∀ q n vx, In vx (wp_KS q n) -> prog_noassign (fst vx) wcsncpy_proof.wcsncpy_prog.
Proof. intros q n vx IN. simpl in IN. destruct IN as [<-|[<-|[]]]; simpl; prove_noassign. Qed.

Theorem wcsncpy_correct_in_wcpncpy:
  ∀ sp mem raddr d q n x19 x20 x21 x29 K s t xs'
    (PRE0: wcsncpy_proof.wcsncpy_pre (sp ⊖ 48) (wp_M sp mem raddr x19 x20 x21 x29) d q n K)
    (ENTRY: startof t xs' = (Addr 0x15fd70, s)) (MDL: models arm8typctx s)
    (SP: s R_SP = sp ⊖ 48) (MEM: s V_MEM64 = wp_M sp mem raddr x19 x20 x21 x29) (X30: s R_X30 = 0x15fa50)
    (X0: s R_X0 = d) (X1: s R_X1 = q) (X2: s R_X2 = n)
    (X19: s R_X19 = x19) (X20: s R_X20 = q) (X21: s R_X21 = n) (X29: s R_X29 = sp ⊖ 48),
  satisfies_all wp_prog (wp_invs1 sp mem raddr d q n x19 x20 x21 x29 K)
                        (wp_exits1 sp mem raddr d q n x19 x20 x21 x29 K) (xs'::t).
Proof.
  intros.
  set (G := wcsncpy_proof.invs (sp ⊖ 48) (wp_M sp mem raddr x19 x20 x21 x29) 0x15fa50 d q n x19 (sp ⊖ 48) K).
  unfold wp_invs1, wp_exits1.
  apply satisfies_all_transfer2 with (p1 := wcsncpy_proof.wcsncpy_prog)
    (I1 := keepl_invs (make_invs 1 wcsncpy_proof.wcsncpy_prog G) (wp_KS q n)).
  - exact wp_contains_ncpy.
  - intros a s1 t1 N0. unfold keepl_invs, make_invs. rewrite N0. reflexivity.
  - intros a s1 t1 insn IL. clear - IL. ncpy_unf IL. enum_code IL; reflexivity.
  - reflexivity.
  - reflexivity.
  - intros xs1 t1 START.
    apply satisfies_all_xa with (xp1 := make_exits 1 wcsncpy_proof.wcsncpy_prog G).
    + intros a s1 t2 insn IL. clear - IL. ncpy_unf IL. enum_code IL; reflexivity.
    + reflexivity.
    + apply (satisfies_all_keepl _ _ _ (wp_KS q n) (ncpy_noassign q n) xs1 t1).
      * rewrite START, ENTRY. simpl. repeat split; assumption.
      * intros xs2 t2 START2. rewrite START, ENTRY in START2.
        eapply wcsncpy_proof.wcsncpy_partial_correctness; try eassumption.
        apply ncpy_contains. apply prog_subset_updateall2.
      * reflexivity.
Qed.

Theorem wcsnlen_correct_in_wcpncpy:
  ∀ sp mem raddr d q n x19 x20 x21 x29 K s t xs'
    (ENTRY: startof t xs' = (Addr 0x15fdb4, s)) (MDL: models arm8typctx s)
    (SP: s R_SP = sp ⊖ 48) (MEM: s V_MEM64 = wp_W1 sp mem raddr d q n x19 x20 x21 x29 K) (X30: s R_X30 = 0x15fa60)
    (X0: s R_X0 = q) (X1: s R_X1 = n) (X19: s R_X19 = d) (X20: s R_X20 = q) (X29: s R_X29 = sp ⊖ 48),
  satisfies_all wp_prog (wp_invs3 sp mem raddr d q n x19 x20 x21 x29 K)
                        (wp_exits3 sp mem raddr d q n x19 x20 x21 x29 K) (xs'::t).
Proof.
  intros.
  set (G := wcsnlen_proof.invs (sp ⊖ 48) (wp_W1 sp mem raddr d q n x19 x20 x21 x29 K) 0x15fa60 q n 0 d q (sp ⊖ 48)).
  unfold wp_invs3, wp_exits3.
  apply satisfies_all_transfer2 with (p1 := wcsnlen_proof.wcsnlen_prog)
    (I1 := make_invs 1 wcsnlen_proof.wcsnlen_prog G).
  - exact wp_contains_nlen.
  - intros a s1 t1 N0. unfold make_invs. rewrite N0. reflexivity.
  - intros a s1 t1 insn IL. clear - IL. nlen_unf IL. enum_code IL; reflexivity.
  - reflexivity.
  - reflexivity.
  - intros xs1 t1 START.
    apply satisfies_all_xa with (xp1 := make_exits 1 wcsnlen_proof.wcsnlen_prog G).
    + intros a s1 t2 insn IL. clear - IL. nlen_unf IL. enum_code IL; reflexivity.
    + reflexivity.
    + assert (E: startof t1 xs1 = (Addr 0x15fdb4, s)) by (rewrite START; exact ENTRY).
      eapply wcsnlen_proof.wcsnlen_partial_correctness; try eassumption.
      apply wcsnlen_proof.wcsnlen_prog_contains. apply prog_subset_updateall2.
Qed.
