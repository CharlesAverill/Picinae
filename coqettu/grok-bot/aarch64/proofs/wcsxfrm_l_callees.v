(* wcsxfrm_l: the wcslen (level 0) and wmemcpy (level 1) proofs transferred into the
   wcsxfrm_l invariant family (GrokCall2 + GrokExits + GrokKeep), carrying X19 = dest.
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
From Grok.lib Require Import GrokCommon GrokStep GrokKeep GrokExits GrokCall2.
From Grok.proofs Require wcslen_proof wmemcpy_proof.
From Grok.proofs Require Import wcsxfrm_l_defs.
Import ARM8Notations.
Open Scope N.

Ltac enum_code IL :=
  match type of IL with context [match ?a with _ => _ end] =>
    destruct a as [|q0]; [discriminate IL|]; repeat (destruct q0 as [q0|q0|]; try discriminate IL) end.

Lemma len_noassign: ∀ d vx, In vx (wx_K d) -> prog_noassign (fst vx) wcslen_armv8.wcslen_armv8.
Proof. intros d vx IN. destruct IN as [<-|[]]. simpl. prove_noassign. Qed.

Lemma cpy_noassign: ∀ d vx, In vx (wx_K d) -> prog_noassign (fst vx) wmemcpy_armv8.wmemcpy_armv8.
Proof. intros d vx IN. destruct IN as [<-|[]]. simpl. prove_noassign. Qed.

Theorem wcslen_correct_in_wcsxfrm_l:
  ∀ sp mem raddr d q n x29 x19 L cm cr cn s t xs'
    (ENTRY: startof t xs' = (Addr 0x15fc18, s)) (MDL: models arm8typctx s)
    (SP: s R_SP = sp ⊖ 48) (MEM: s V_MEM64 = wx_M sp mem raddr q n x29 x19) (X30: s R_X30 = 0x1284e0)
    (X0: s R_X0 = q) (X19: s R_X19 = d),
  satisfies_all wx_prog (wx_invs0 sp mem raddr d q n x29 x19 L cm cr cn)
                        (wx_exits0 sp mem raddr d q n x29 x19 L cm cr cn) (xs'::t).
Proof.
  intros.
  set (G := wcslen_proof.invs (sp ⊖ 48) (wx_M sp mem raddr q n x29 x19) 0x1284e0 q).
  unfold wx_invs0, wx_exits0.
  apply satisfies_all_transfer2 with (p1 := wcslen_armv8.wcslen_armv8)
    (I1 := keepl_invs (make_invs 0 wcslen_armv8.wcslen_armv8 G) (wx_K d)).
  - exact wx_contains_len.
  - intros a s1 t1 N0. unfold keepl_invs, make_invs. rewrite N0. reflexivity.
  - intros a s1 t1 insn IL. clear - IL. unfold wcslen_armv8.wcslen_armv8 in IL. enum_code IL; reflexivity.
  - reflexivity.
  - reflexivity.
  - intros xs1 t1 START.
    apply satisfies_all_xa with (xp1 := make_exits 0 wcslen_armv8.wcslen_armv8 G).
    + intros a s1 t2 insn IL. clear - IL. unfold wcslen_armv8.wcslen_armv8 in IL. enum_code IL; reflexivity.
    + reflexivity.
    + apply (satisfies_all_keepl _ _ _ (wx_K d) (len_noassign d) xs1 t1).
      * rewrite START, ENTRY. simpl. split; [exact X19 | exact I].
      * intros xs2 t2 START2. rewrite START, ENTRY in START2.
        eapply wcslen_proof.wcslen_partial_correctness; try eassumption. apply prog_subset_refl.
      * reflexivity.
Qed.

Theorem wmemcpy_correct_in_wcsxfrm_l:
  ∀ sp mem raddr d q n x29 x19 L cm cr cn s t xs'
    (ENTRY: startof t xs' = (Addr 0x16022c, s)) (MDL: models arm8typctx s)
    (SP: s R_SP = sp ⊖ 48) (MEM: s V_MEM64 = cm) (X30: s R_X30 = cr)
    (X0: s R_X0 = d) (X1: s R_X1 = q) (X2: s R_X2 = cn) (X19: s R_X19 = d),
  satisfies_all wx_prog (wx_invs1 sp mem raddr d q n x29 x19 L cm cr cn)
                        (wx_exits1 sp mem raddr d q n x29 x19 L cm cr cn) (xs'::t).
Proof.
  intros.
  set (G := wmemcpy_proof.invs (sp ⊖ 48) cm cr d q cn).
  unfold wx_invs1, wx_exits1.
  apply satisfies_all_transfer2 with (p1 := wmemcpy_armv8.wmemcpy_armv8)
    (I1 := keepl_invs (make_invs 0 wmemcpy_armv8.wmemcpy_armv8 G) (wx_K d)).
  - exact wx_contains_cpy.
  - intros a s1 t1 N0. unfold keepl_invs, make_invs. rewrite N0. reflexivity.
  - intros a s1 t1 insn IL. clear - IL. unfold wmemcpy_armv8.wmemcpy_armv8 in IL. enum_code IL; reflexivity.
  - reflexivity.
  - reflexivity.
  - intros xs1 t1 START.
    apply satisfies_all_xa with (xp1 := make_exits 0 wmemcpy_armv8.wmemcpy_armv8 G).
    + intros a s1 t2 insn IL. clear - IL. unfold wmemcpy_armv8.wmemcpy_armv8 in IL. enum_code IL; reflexivity.
    + reflexivity.
    + apply (satisfies_all_keepl _ _ _ (wx_K d) (cpy_noassign d) xs1 t1).
      * rewrite START, ENTRY. simpl. split; [exact X19 | exact I].
      * intros xs2 t2 START2. rewrite START, ENTRY in START2.
        eapply wmemcpy_proof.wmemcpy_partial_correctness; try eassumption. apply prog_subset_refl.
      * reflexivity.
Qed.
