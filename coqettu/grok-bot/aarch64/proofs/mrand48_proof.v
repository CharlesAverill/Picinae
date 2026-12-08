(* mrand48 -- musl 1.2.6 (Alpine 1.2.6-r6), aarch64: point X0 at the
   internal seed __seed48 (Ghidra 0x1c00b0), then tail branch

   SEMANTICS
   ---------
   musl src/prng/mrand48.c:
       long mrand48(void) { return jrand48(__seed48); }
   compiled to  adrp x0,0x1c0000; add x0,x0,#0xb0; b jrand48.
   __seed48 (unsigned short[7], .data, Ghidra 0x1c00b0) holds the 48-bit
   state X in its first three shorts and the multiplier a and addend c
   after them (0x1c00b6..0x1c00bd), as used by jrand48.

   SPECIFICATION (man 3 drand48, Linux man-pages 6.9.1)
   ----------------------------------------------------
            long mrand48(void);
            The mrand48() and jrand48() functions return signed long
            integers uniformly distributed over the interval [-2^31, 2^31).
            ... The functions drand48(), lrand48(), and mrand48() use an
            internal buffer to store Xi.

   PROVENANCE
   ----------
   Binary:  alpine_musl/aarch64/lib/libc.musl-aarch64.so.1 (symlink to
            ld-musl-aarch64.so.1), from musl-1.2.6-r6.apk (Alpine aarch64,
            apk sha256 180b2e52dbd452919c3271ed9dddf06826cee9a387650c81c00c7ac393031c5b)
            sha256 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
            mrand48 at 0x47ef0 (ELF vaddr); 0x147ef0 in Ghidra (image base 0x100000)
   Lifter:  Ghidra 12.0 PUBLIC (headless, pyghidraRun) + pcode2coq_headless.py,
            our copy in ../lifter (picinae-llm tools/ghidra-lifter at a4bae9c +
            local fixes, see ../lifter/README_GROK.md), options
            --globalAddressing --typeCheck, project aarch64/ghidra2;
            see ../lifted/mrand48_armv8.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS64)
   ------------------------------------
   Input:   X30 = raddr, X29 = x29, SP = sp (16 <= sp), memory mem (X0 ignored);
            jr_disj sp 0x1c00b0 (the seed is disjoint from the 16-byte frame
            below sp); the program contains mrand48 and jrand48_armv8 FUN_00147e20_armv8.
   Output:  exactly jrand48's postcondition (proofs/jrand48_proof.v) with
            xi = 0x1c00b0: at RET 0x147eec, X0 = bits 16..47 of the new state,
            sign-extended to 64 bits, SP/X29/X30 restored, and the new state
            stored back into __seed48.
 *)

From Stdlib Require Import Utf8 NArith ZArith Lia List.
Require Import Picinae_armv8.
From Grok.lifted Require Import mrand48_armv8 jrand48_armv8 FUN_00147e20_armv8.
From Grok.lib Require Import GrokCommon GrokTail.
From Grok.proofs Require Import jrand48_proof.
Import ARM8Notations.
Open Scope N.

Theorem mrand48_welltyped: welltyped_prog arm8typctx mrand48_armv8.
Proof. Picinae_typecheck. Qed.

Ltac xinv := repeat match goal with
 | H: exec_stmt _ _ (Seq _ _) _ _ _ |- _ => inversion H; subst; clear H
 | H: exec_stmt _ _ (Move _ _) _ _ _ |- _ => inversion H; subst; clear H
 | H: exec_stmt _ _ Nop _ _ _ |- _ => inversion H; subst; clear H
 | H: eval_exp _ _ _ _ _ |- _ => inversion H; subst; clear H
end.

Lemma step_models: ∀ p a s sz q c1 s1 x1, welltyped_prog archtyps p -> p s a = Some (sz,q) ->
  models archtyps s -> exec_stmt archtyps s q c1 s1 x1 -> models archtyps (reset_temps s s1).
Proof.
  intros p a s sz q c1 s1 x1 WP LU M XS. specialize (WP s a). rewrite LU in WP. destruct WP as [c2 TS].
  assert (M1: models archtyps s1) by (eapply pres_frame_exec_stmt; eassumption).
  intros v w H. unfold reset_temps, reset_vars. rewrite H. apply M1, H.
Qed.


Lemma add_x0: ∀ s0 sz q s c1 s1 x1, mrand48_armv8 s0 0x147ef4 = Some (sz,q) ->
  exec_stmt archtyps s q c1 s1 x1 ->
  x1 = None /\ reset_temps s s1 R_X0 = (s R_X0 + 176) mod 2^64 /\
  (∀ v, In v (V_MEM64 :: R_SP :: R_X30 :: R_X29 :: nil) -> reset_temps s s1 v = s v).
Proof.
  intros s0 sz q s c1 s1 x1 LU XS. cbv [mrand48_armv8] in LU. inversion LU; subst; clear LU.
  xinv.
  repeat match goal with H: _ = Some ?w |- _ => is_var w; cbn in H; inversion H; subst; clear H end.
  split. reflexivity. split.
  unfold reset_temps, reset_vars. cbn. reflexivity.
  intros v IN. repeat (destruct IN as [<-|IN]; [unfold reset_temps, reset_vars; cbn; reflexivity|]). destruct IN.
Qed.

Definition lr_pre (sp mem raddr x29: N) (s:store) :=
  models arm8typctx s /\ s R_SP = sp /\ s V_MEM64 = mem /\ s R_X30 = raddr /\ s R_X29 = x29.
Definition lr_pre1 (sp mem raddr x29 x0: N) (s:store) := lr_pre sp mem raddr x29 s /\ s R_X0 = x0.

Ltac lr_q a := let v := eval cbv in (mrand48_armv8 (fun _ => 0) a) in
  match v with Some (_, ?q) => exact q end.

Theorem mrand48_partial_correctness:
  ∀ prog s sp (mem: memory) raddr x29 t xs'
    (PW: prog_subset mrand48_armv8 prog) (P0: prog_subset jrand48_armv8 prog) (P1: prog_subset FUN_00147e20_armv8 prog)
    (ENTRY: startof t xs' = (Addr 0x147ef0, s))
    (MDL: models arm8typctx s) (SP: s R_SP = sp) (MEM: s V_MEM64 = mem) (X30: s R_X30 = raddr) (X29: s R_X29 = x29)
    (SPL: 16 <= sp) (DJ: jr_disj sp 0x1c00b0),
  satisfies_all prog (jrand48_invs sp mem raddr x29 0x1c00b0) (jrand48_exits sp mem raddr x29 0x1c00b0) (xs'::t).
Proof.
  intros.
  set (I := jrand48_invs sp mem raddr x29 0x1c00b0). set (X := jrand48_exits sp mem raddr x29 0x1c00b0).
  (* adrp x0, 0x1c0000 *)
  apply (step_satisfies_all prog I X)
    with (a0 := 0x147ef0) (a1 := 0x147ef4) (sz := 4) (q := ltac:(lr_q 0x147ef0))
         (P := lr_pre sp mem raddr x29) (Q := lr_pre1 sp mem raddr x29 0x1c0000) (s := s).
  1,2: intros [[a|i] s1] t1 t2; reflexivity.
  1,2,3: try reflexivity; intros; reflexivity.
  intro s1. apply PW. reflexivity.
  2: { intros s1 t1 xs1 START1 PQ.
  (* add x0, x0, #0xb0 *)
  apply (step_satisfies_all prog I X)
    with (a0 := 0x147ef4) (a1 := 0x147ef8) (sz := 4) (q := ltac:(lr_q 0x147ef4))
         (P := lr_pre1 sp mem raddr x29 0x1c0000) (Q := lr_pre1 sp mem raddr x29 0x1c00b0) (s := s1).
  1,2: intros [[a|i] s2] t2 t3; reflexivity.
  1,2,3: try reflexivity; intros; reflexivity.
  intro s2. apply PW. reflexivity.
  2: { intros s2 t2 xs2 START2 PQ2.
  (* b target *)
  apply (tailcall_satisfies_all prog I X)
    with (a0 := 0x147ef8) (a1 := 0x147ed0) (P := lr_pre1 sp mem raddr x29 0x1c00b0) (s := s2).
  1,2: intros [[a|i] s3] t3 t4; reflexivity.
  1,2,3: try reflexivity; intros; reflexivity.
  intro s3. apply PW. reflexivity.
  intros s3 s4 EQ ((M & H1 & H2 & H3 & H4) & H5). unfold lr_pre1, lr_pre. rewrite <- !EQ.
    repeat split; try assumption. intros v w CV. rewrite <- EQ. exact (M v w CV).
  intros s3 t3 xs3 START3 ((M & H1 & H2 & H3 & H4) & H5).
    eapply jrand48_partial_correctness; eassumption.
  exact START2. exact PQ2. }
  intros s2 c1 s3 x1 ((M & H1 & H2 & H3 & H4) & H5) XS.
  destruct (add_x0 s2 4 _ s2 c1 s3 x1 eq_refl XS) as (-> & RX0 & KEEP).
  split. reflexivity.
  assert (MU := step_models mrand48_armv8 0x147ef4 s2 4 _ c1 s3 None mrand48_welltyped eq_refl M XS).
  unfold lr_pre1, lr_pre. rewrite RX0, H5. rewrite !KEEP by (cbn; tauto). repeat split; assumption.
  exact START1. exact PQ. }
  intros s1 c1 s2 x1 (M & H1 & H2 & H3 & H4) XS.
  assert (MU := step_models mrand48_armv8 0x147ef0 s1 4 _ c1 s2 x1 mrand48_welltyped eq_refl M XS).
  xinv. split. reflexivity.
  unfold lr_pre1, lr_pre. unfold reset_temps, reset_vars in *. cbn in *.
  repeat split; try assumption; reflexivity.
  exact ENTRY.
  unfold lr_pre. repeat split; assumption.
Qed.
