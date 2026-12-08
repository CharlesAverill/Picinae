(* strcasestr callee lemmas: containment/typing for cs_prog; strlen's proof
   transferred with X19..X23 kept (GrokCall + GrokKeep), and strncasecmp's
   whole proof (strncasecmp + tolower) transferred per call (GrokCall).
   Full header is in strcasestr_proof.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith Lia List.
From Stdlib Require Import FunctionalExtensionality.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokProgSubset.
From Grok.lifted Require strlen_armv8 strncasecmp_armv8 tolower_armv8.
From Grok.lifted Require strcasestr_armv8.
From Grok.lib Require Import GrokCommon GrokStep GrokCall GrokKeep.
From Grok.proofs Require strlen_proof.
From Grok.proofs Require Import tolower_proof strcasecmp_proof strncasecmp_proof.
From Grok.proofs Require Import strcasestr_defs.
Import ARM8Notations.
Open Scope N.


Lemma cs_rng_cs: ∀ s0 a insn, strcasestr_armv8.strcasestr_armv8 s0 a = Some insn -> cs_rng a = true.
Proof.
  intros s0 a insn IL. unfold strcasestr_armv8.strcasestr_armv8 in IL.
  destruct a as [|q0]; [discriminate IL|]. repeat (destruct q0 as [q0|q0|]; try discriminate IL); reflexivity.
Qed.
Lemma sl_rng_sl: ∀ s0 a insn, strlen_armv8.strlen_armv8 s0 a = Some insn -> cs_rng a = false /\ sl_rng a = true.
Proof.
  intros s0 a insn IL. unfold strlen_armv8.strlen_armv8 in IL.
  destruct a as [|q0]; [discriminate IL|]. repeat (destruct q0 as [q0|q0|]; try discriminate IL); split; reflexivity.
Qed.
Lemma nc_rng: ∀ s0 a insn, strncasecmp_prog s0 a = Some insn -> cs_rng a = false /\ sl_rng a = false.
Proof.
  intros s0 a insn IL. unfold strncasecmp_prog, updateall2, updateall, strncasecmp_armv8.strncasecmp_armv8,
    tolower_armv8.tolower_armv8 in IL.
  destruct a as [|q0]; [discriminate IL|]. repeat (destruct q0 as [q0|q0|]; try discriminate IL); split; reflexivity.
Qed.
Lemma nc_tl_disj: ∀ s0 a insn, strncasecmp_armv8.strncasecmp_armv8 s0 a = Some insn -> tolower_armv8.tolower_armv8 s0 a = None.
Proof.
  intros s0 a insn IL. unfold strncasecmp_armv8.strncasecmp_armv8 in IL.
  destruct a as [|q0]; [discriminate IL|]. repeat (destruct q0 as [q0|q0|]; try discriminate IL); reflexivity.
Qed.
Lemma nc_contains1: prog_subset strncasecmp_armv8.strncasecmp_armv8 strncasecmp_prog.
Proof.
  intros s a insn SC. unfold strncasecmp_prog, updateall2, updateall.
  rewrite (nc_tl_disj _ _ _ SC). exact SC.
Qed.
Lemma nc_contains0: prog_subset tolower_armv8.tolower_armv8 strncasecmp_prog.
Proof. apply prog_subset_updateall2. Qed.

Lemma cs_contains0: prog_subset strlen_armv8.strlen_armv8 cs_prog.
Proof. apply prog_subset_updateall2. Qed.
Lemma cs_containsN: prog_subset strncasecmp_prog cs_prog.
Proof.
  intros s a insn SC. unfold cs_prog, updateall2 at 1, updateall.
  destruct (strlen_armv8.strlen_armv8 s a) eqn:E.
    apply sl_rng_sl in E. apply nc_rng in SC. destruct E as [_ E]. destruct SC as [_ SC]. congruence.
  apply prog_subset_updateall2. exact SC.
Qed.
Lemma cs_contains2: prog_subset strcasestr_armv8.strcasestr_armv8 cs_prog.
Proof.
  intros s a insn SC. unfold cs_prog, updateall2 at 1, updateall.
  destruct (strlen_armv8.strlen_armv8 s a) eqn:E.
    apply sl_rng_sl in E. apply cs_rng_cs in SC. destruct E as [E _]. congruence.
  unfold updateall2, updateall. destruct (strncasecmp_prog s a) eqn:E2.
    apply nc_rng in E2. apply cs_rng_cs in SC. destruct E2 as [E2 _]. congruence.
  exact SC.
Qed.

Theorem cs_prog_welltyped: welltyped_prog arm8typctx cs_prog.
Proof.
  intros s a. unfold cs_prog, updateall2, updateall.
  destruct (strlen_armv8.strlen_armv8 s a) as [[sz q]|] eqn:TL.
    pose proof (strlen_armv8.welltyped s a) as WT. rewrite TL in WT. exact WT.
  destruct (strncasecmp_prog s a) as [[sz q]|] eqn:TN.
    pose proof (strncasecmp_prog_welltyped s a) as WT. rewrite TN in WT. exact WT.
  apply strcasestr_armv8.welltyped.
Qed.

Lemma cs_prog_mono: ∀ prog, prog_subset strcasestr_armv8.strcasestr_armv8 prog ->
  prog_subset strncasecmp_armv8.strncasecmp_armv8 prog -> prog_subset tolower_armv8.tolower_armv8 prog ->
  prog_subset strlen_armv8.strlen_armv8 prog -> prog_subset cs_prog prog.
Proof.
  intros prog P2 P1 PT P0. unfold cs_prog.
  rewrite <- (updateall2_prog_subset _ _ P0).
  apply updateall2_prog_mono.
  rewrite <- (updateall2_prog_subset _ _ (strncasecmp_prog_mono _ P1 PT)).
  apply updateall2_prog_mono. exact P2.
Qed.

Lemma cs_lv: ∀ sp mem raddr x19 x20 x21 x22 x23 x29 h nd Lh Ln s a b m,
  cs_invs sp mem raddr x19 x20 x21 x22 x23 x29 h nd Lh Ln (option (bool*N))
    (fun m _ => Some (false,m)) (fun m _ => Some (true,m)) None s a = Some (b,m) -> m = 2.
Proof.
  intros until m. intro H. unfold cs_invs in H.
  destruct a as [|q]; [discriminate H|].
  repeat (destruct q as [q|q|]; try discriminate H); inversion H; reflexivity.
Qed.
Lemma sl_lv: ∀ sp mem raddr p s a b m,
  strlen_proof.invs sp mem raddr p (option (bool*N))
    (fun m _ => Some (false,m)) (fun m _ => Some (true,m)) None s a = Some (b,m) ->
  m = 0 /\ (b = true -> a = 0x15f000).
Proof.
  intros until m. intro H. unfold strlen_proof.invs in H.
  destruct a as [|q]; [discriminate H|].
  repeat (destruct q as [q|q|]; try discriminate H); inversion H; split; first [reflexivity | discriminate].
Qed.
Lemma nc_lv: ∀ sp mem raddr p q n x19 x20 x21 x22 x23 x29 s a b m,
  ninvs sp mem raddr p q n x19 x20 x21 x22 x23 x29 (option (bool*N))
    (fun m _ => Some (false,m)) (fun m _ => Some (true,m)) None s a = Some (b,m) ->
  m = 1 /\ (b = true -> a = 0x15f0a4 \/ a = 0x15f0ac).
Proof.
  intros until m. intro H. unfold ninvs in H.
  destruct a as [|q0]; [discriminate H|].
  repeat (destruct q0 as [q0|q0|]; try discriminate H); inversion H; split;
    first [reflexivity | discriminate | (intros _; left; reflexivity) | (intros _; right; reflexivity)].
Qed.

Lemma cs_noassign: ∀ sp x21 x22 x23 h nd vx, In vx (cs_KS sp x21 x22 x23 h nd) -> prog_noassign (fst vx) strlen_armv8.strlen_armv8.
Proof. intros until vx. intro IN. simpl in IN. destruct IN as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]; simpl; prove_noassign. Qed.

Lemma cs_sf: ∀ sp mem raddr x19 x20 x21 x22 x23 x29 h nd Lh Ln mc i mc' i',
  same_invset_family (invs sp mem raddr x19 x20 x21 x22 x23 x29 h nd Lh Ln mc i)
                     (invs sp mem raddr x19 x20 x21 x22 x23 x29 h nd Lh Ln mc' i').
Proof. intros. reflexivity. Qed.
