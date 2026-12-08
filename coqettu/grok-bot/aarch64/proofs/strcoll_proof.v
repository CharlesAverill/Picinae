(* strcoll -- musl 1.2.6 (Alpine 1.2.6-r6), aarch64: load the thread's locale, then tail branch to __strcoll_l

   SEMANTICS
   ---------
   musl: strcoll(a, b) = __strcoll_l(a, b, CURRENT_LOCALE).  Compiled as
     mrs x2, tpidr_el0 ; ldur x2, [x2, #-0x30] ; b __strcoll_l
   and __strcoll_l is itself a single branch to strcmp (proofs/__strcoll_l_proof.v), which
   ignores its third argument.  The lifter does not model TPIDR_EL0, so the
   mrs is a Nop: x2 is left unconstrained, and the locale load reads an
   arbitrary address.  Neither matters: the theorem holds for every value of
   x2 and every memory read, and memory is not written before strcmp runs.

   SPECIFICATION
   -------------
   man strcoll: compares s1 and s2 according to the LC_COLLATE category of the
   current locale; musl's collation is plain byte comparison (strcmp).
   Exactly the specification of strcmp (see proofs/strcmp_proof.v): the theorem
   below has the hypotheses and the invariant set of strcmp_partial_correctness,
   started at the entry of strcoll; proved with GrokTail.step_satisfies_all
   (two steps) and GrokTail.tailcall_satisfies_all into __strcoll_l.

   PROVENANCE
   ----------
   Binary:  alpine_musl/aarch64/lib/libc.musl-aarch64.so.1 (symlink to
            ld-musl-aarch64.so.1), from musl-1.2.6-r6.apk (Alpine aarch64,
            apk sha256 180b2e52dbd452919c3271ed9dddf06826cee9a387650c81c00c7ac393031c5b)
            sha256 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
            strcoll at 0x28064 (ELF vaddr); 0x128064 in Ghidra (image base 0x100000)
   Lifter:  Ghidra 12.0 PUBLIC (headless, pyghidraRun) + pcode2coq_headless.py,
            our copy in ../lifter (picinae-llm tools/ghidra-lifter at a4bae9c +
            local fixes, see ../lifter/README_GROK.md), options
            --globalAddressing --typeCheck, project aarch64/ghidra2;
            see ../lifted/strcoll_armv8.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS64)
   ------------------------------------
   Input:   X0 = a, X1 = b (as for strcmp); X2 is ignored.
   Output:  as for strcmp; the program must contain strcoll, __strcoll_l and strcmp.
 *)

From Stdlib Require Import Utf8 NArith ZArith Lia List.
Require Import Picinae_armv8.
From Grok.lifted Require Import strcoll_armv8 __strcoll_l_armv8 strcmp_armv8.
From Grok.lib Require Import GrokCommon GrokTail.
From Grok.proofs Require Import strcmp_proof __strcoll_l_proof.
Import ARM8Notations.
Open Scope N.

Theorem strcoll_nwc: ∀ s2 s1, strcoll_armv8 s1 = strcoll_armv8 s2.
Proof. reflexivity. Qed.

Theorem strcoll_welltyped: welltyped_prog arm8typctx strcoll_armv8.
Proof. Picinae_typecheck. Qed.

Ltac xinv := repeat match goal with
 | H: exec_stmt _ _ (Seq _ _) _ _ _ |- _ => inversion H; subst; clear H
 | H: exec_stmt _ _ (Move _ _) _ _ _ |- _ => inversion H; subst; clear H
 | H: exec_stmt _ _ Nop _ _ _ |- _ => inversion H; subst; clear H
end.

Lemma step_models: ∀ p a s sz q c1 s1 x1, welltyped_prog archtyps p -> p s a = Some (sz,q) ->
  models archtyps s -> exec_stmt archtyps s q c1 s1 x1 -> models archtyps (reset_temps s s1).
Proof.
  intros p a s sz q c1 s1 x1 WP LU M XS. specialize (WP s a). rewrite LU in WP. destruct WP as [c2 TS].
  assert (M1: models archtyps s1) by (eapply pres_frame_exec_stmt; eassumption).
  intros v w H. unfold reset_temps, reset_vars. rewrite H. apply M1, H.
Qed.

Definition co_pre (sp mem raddr p q : N) (s:store) :=
  models arm8typctx s /\ s R_SP = sp /\ s V_MEM64 = mem /\ s R_X30 = raddr /\ s R_X0 = p /\ s R_X1 = q.

Ltac co_q a := let v := eval cbv in (strcoll_armv8 (fun _ => 0) a) in
  match v with Some (_, ?q) => exact q end.


Theorem strcoll_partial_correctness:
  ∀ prog s sp mem raddr p q t xs'
    (PW: prog_subset strcoll_armv8 prog) (PL: prog_subset __strcoll_l_armv8 prog) (PROG: prog_subset strcmp_armv8 prog)
    (ENTRY: startof t xs' = (Addr 0x128064, s))
    (MDL: models arm8typctx s) (SP: s R_SP = sp) (MEM: s V_MEM64 = mem) (X30: s R_X30 = raddr) (X0: s R_X0 = p) (X1: s R_X1 = q),
  satisfies_all prog (strcmp_invs sp mem raddr p q) (strcmp_exits sp mem raddr p q) (xs'::t).
Proof.
  intros.
  set (I := strcmp_invs sp mem raddr p q). set (X := strcmp_exits sp mem raddr p q).
  (* mrs x2, tpidr_el0 (lifted as Nop) *)
  apply (step_satisfies_all prog I X)
    with (a0 := 0x128064) (a1 := 0x128068) (sz := 4) (q := ltac:(co_q 0x128064))
         (P := co_pre sp mem raddr p q) (Q := co_pre sp mem raddr p q) (s := s).
  1,2: intros [[a|i] s1] t1 t2; reflexivity.
  1,2,3: try reflexivity; intros; reflexivity.
  intro s1. apply PW. reflexivity.
  2: { intros s1 t1 xs1 START1 PQ.
  (* ldur x2, [x2, #-0x30] *)
  apply (step_satisfies_all prog I X)
    with (a0 := 0x128068) (a1 := 0x12806c) (sz := 4) (q := ltac:(co_q 0x128068))
         (P := co_pre sp mem raddr p q) (Q := co_pre sp mem raddr p q) (s := s1).
  1,2: intros [[a|i] s2] t2 t3; reflexivity.
  1,2,3: try reflexivity; intros; reflexivity.
  intro s2. apply PW. reflexivity.
  2: { intros s2 t2 xs2 START2 PQ2.
  (* b __strcoll_l *)
  apply (tailcall_satisfies_all prog I X)
    with (a0 := 0x12806c) (a1 := 0x128060) (P := co_pre sp mem raddr p q) (s := s2).
  1,2: intros [[a|i] s3] t3 t4; reflexivity.
  1,2,3: try reflexivity; intros; reflexivity.
  intro s3. apply PW. reflexivity.
  intros s3 s4 EQ (M & H1 & H2 & H3 & H4 & H5). unfold co_pre. rewrite <- !EQ.
    repeat split; try assumption. intros v w CV. rewrite <- EQ. exact (M v w CV).
  intros s3 t3 xs3 START3 (M & H1 & H2 & H3 & H4 & H5).
    eapply __strcoll_l_partial_correctness; eassumption.
  exact START2. exact PQ2. }
  intros s2 c1 s3 x1 (M & H1 & H2 & H3 & H4 & H5) XS.
  assert (MU := step_models strcoll_armv8 0x128068 s2 4 _ c1 s3 x1 strcoll_welltyped eq_refl M XS).
  xinv. split. reflexivity.
  unfold co_pre. unfold reset_temps, reset_vars in *. cbn in *.
  repeat split; assumption.
  exact START1. exact PQ. }
  intros s1 c1 s2 x1 (M & H1 & H2 & H3 & H4 & H5) XS.
  assert (MU := step_models strcoll_armv8 0x128064 s1 4 _ c1 s2 x1 strcoll_welltyped eq_refl M XS).
  xinv. split. reflexivity.
  unfold co_pre. unfold reset_temps, reset_vars in *. cbn in *.
  repeat split; assumption.
  exact ENTRY.
  unfold co_pre. repeat split; assumption.
Qed.
