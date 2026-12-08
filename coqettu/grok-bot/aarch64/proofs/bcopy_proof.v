(* bcopy -- musl 1.2.6 (Alpine 1.2.6-r6), aarch64: swap the two pointer arguments, then tail branch to memmove

   SEMANTICS
   ---------
   musl's src/legacy/bcopy.c (compiled into libc as a normal function):
       void bcopy(const void *s1, void *s2, size_t n) { memmove(s2, s1, n); }
   compiled as
       mov x3, x0 ; mov x0, x1 ; mov x1, x3 ; b memmove (0x15e708)
   so memmove runs with X0 = s2 (dest), X1 = s1 (src), X2 = n, and its RET
   returns to bcopy's caller (bcopy's return value is void; X0 = s2 is left
   behind by memmove).  X3 is clobbered.

   SPECIFICATION (man 3 bcopy, Linux man-pages 6.9.1)
   ---------------------------------------------------
     SYNOPSIS
            void bcopy(const void src[n], void dest[n], size_t n);
     DESCRIPTION
            The bcopy() function copies n bytes from src to dest.  The result
            is correct, even when both areas overlap.
   The theorem bcopy_partial_correctness has the precondition and the
   invariant family of memmove_partial_correctness (proofs/memmove_proof.v)
   for memmove(dest, src, n), started at the entry of bcopy: the three movs
   are stepped with GrokTail.step_satisfies_all and the branch with
   GrokTail.tailcall_satisfies_all.  Preconditions: n < 2^62,
   src + n < 2^64, dest + n < 2^64 (memmove's).

   PROVENANCE
   ----------
   Binary:  alpine_musl/aarch64/lib/libc.musl-aarch64.so.1 (symlink to
            ld-musl-aarch64.so.1), from musl-1.2.6-r6.apk (Alpine aarch64,
            apk sha256 180b2e52dbd452919c3271ed9dddf06826cee9a387650c81c00c7ac393031c5b)
            sha256 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
            bcopy at 0x5e0ec (ELF vaddr); 0x15e0ec in Ghidra (image base 0x100000);
            memmove 0x5e708 / 0x15e708, memcpy 0x18270 / 0x118270
   Lifter:  Ghidra 12.0 PUBLIC (headless, pyghidraRun, with the local sleigh
            patch of ../ghidra_patches, which does not touch these instructions)
            + pcode2coq_headless.py, our copy in ../lifter (picinae-llm
            tools/ghidra-lifter at a4bae9c + local fixes, see
            ../lifter/README_GROK.md), options --globalAddressing --typeCheck,
            project aarch64/ghidra2; see ../lifted/bcopy_armv8.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS64)
   ------------------------------------
   Input:   X0 = src, X1 = dest, X2 = n, SP = sp, X30 = raddr, memory mem;
            the program must contain bcopy, memmove and memcpy.
   Output:  At every RET reached (memmove's, or memcpy's after memmove's tail
            call; memmove_post = memcpy_post): SP = sp, X30 = raddr,
            X0 = dest, byte dest+i equals the entry byte mem[src+i] for every
            i < n (also when the areas overlap), every byte outside
            [dest, dest+n) is unchanged.  Partial correctness only.
 *)

From Stdlib Require Import Utf8 NArith Lia List.
Require Import Picinae_armv8.
From Grok.lifted Require Import bcopy_armv8 memmove_armv8 memcpy_armv8.
From Grok.lib Require Import GrokCommon GrokTail GrokPrefix.
From Grok.proofs Require Import memmove_all_defs memmove_all_proof.
Import ARM8Notations.
Open Scope N.

Theorem bcopy_nwc: ∀ s2 s1, bcopy_armv8 s1 = bcopy_armv8 s2.
Proof. reflexivity. Qed.

Theorem bcopy_welltyped: welltyped_prog arm8typctx bcopy_armv8.
Proof. Picinae_typecheck. Qed.

Ltac xinv := repeat match goal with
 | H: exec_stmt _ _ (Seq _ _) _ _ _ |- _ => inversion H; subst; clear H
 | H: exec_stmt _ _ (Move _ _) _ _ _ |- _ => inversion H; subst; clear H
 | H: eval_exp _ _ (Var _) _ _ |- _ => inversion H; subst; clear H
end.

(* register/memory state between bcopy's instructions; X3 only tracked when k3 = true *)
Definition bc_st (sp mem raddr n r0 r1 r3 : N) (k3 : bool) (s:store) :=
  models arm8typctx s /\ s R_SP = sp /\ s V_MEM64 = mem /\ s R_X30 = raddr /\ s R_X2 = n /\
  s R_X0 = r0 /\ s R_X1 = r1 /\ (k3 = true -> s R_X3 = r3).

Ltac bc_q a := let v := eval cbv in (bcopy_armv8 (fun _ => 0) a) in
  match v with Some (_, ?q) => exact q end.

Ltac bc_close := repeat split; first
  [ assumption | reflexivity
  | (let HH := fresh in intro HH; first [discriminate HH | assumption]) ].

Lemma bc_step1: ∀ sp mem raddr n src d s1 c1 s2 x1, bc_st sp mem raddr n src d 0 false s1 ->
  exec_stmt archtyps s1 (Move R_X3 (Var R_X0)) c1 s2 x1 ->
  exitof (0x15e0ec + 4) x1 = Addr 0x15e0f0 /\ bc_st sp mem raddr n src d src true (reset_temps s1 s2).
Proof.
  intros sp mem raddr n src d s1 c1 s2 x1 (M & H1 & H2 & H3 & H4 & H5 & H6 & H7) XS.
  try specialize (H7 eq_refl).
  assert (MU := step_models bcopy_armv8 s1 0x15e0ec 4 _ c1 s2 x1 bcopy_welltyped eq_refl M XS).
  xinv. split; [reflexivity|].
  unfold bc_st. split; [exact MU|]. unfold reset_temps, reset_vars. simpl_stores. bc_close.
Qed.

Lemma bc_step2: ∀ sp mem raddr n src d s1 c1 s2 x1, bc_st sp mem raddr n src d src true s1 ->
  exec_stmt archtyps s1 (Move R_X0 (Var R_X1)) c1 s2 x1 ->
  exitof (0x15e0f0 + 4) x1 = Addr 0x15e0f4 /\ bc_st sp mem raddr n d d src true (reset_temps s1 s2).
Proof.
  intros sp mem raddr n src d s1 c1 s2 x1 (M & H1 & H2 & H3 & H4 & H5 & H6 & H7) XS.
  try specialize (H7 eq_refl).
  assert (MU := step_models bcopy_armv8 s1 0x15e0f0 4 _ c1 s2 x1 bcopy_welltyped eq_refl M XS).
  xinv. split; [reflexivity|].
  unfold bc_st. split; [exact MU|]. unfold reset_temps, reset_vars. simpl_stores. bc_close.
Qed.

Lemma bc_step3: ∀ sp mem raddr n src d s1 c1 s2 x1, bc_st sp mem raddr n d d src true s1 ->
  exec_stmt archtyps s1 (Move R_X1 (Var R_X3)) c1 s2 x1 ->
  exitof (0x15e0f4 + 4) x1 = Addr 0x15e0f8 /\ bc_st sp mem raddr n d src 0 false (reset_temps s1 s2).
Proof.
  intros sp mem raddr n src d s1 c1 s2 x1 (M & H1 & H2 & H3 & H4 & H5 & H6 & H7) XS.
  try specialize (H7 eq_refl).
  assert (MU := step_models bcopy_armv8 s1 0x15e0f4 4 _ c1 s2 x1 bcopy_welltyped eq_refl M XS).
  xinv. split; [reflexivity|].
  unfold bc_st. split; [exact MU|]. unfold reset_temps, reset_vars. simpl_stores. bc_close.
Qed.

Theorem bcopy_partial_correctness:
  ∀ prog s mem src d n sp raddr t xs'
    (PB: prog_subset bcopy_armv8 prog) (P1: prog_subset memmove_armv8 prog) (P0: prog_subset memcpy_armv8 prog)
    (ENTRY: startof t xs' = (Addr 0x15e0ec, s)) (MDL: models arm8typctx s)
    (X0: s R_X0 = src) (X1: s R_X1 = d) (X2: s R_X2 = n) (MEM: s V_MEM64 = mem)
    (SP: s R_SP = sp) (X30: s R_X30 = raddr)
    (ND: d + n < 2^64) (NS: src + n < 2^64) (NB: n < 2^62),
  satisfies_all prog (memmove_invs mem d src n sp raddr) (memmove_exits mem d src n sp raddr) (xs'::t).
Proof.
  intros.
  assert (CALLEE: ∀ s3 t3 xs3, startof t3 xs3 = (Addr 0x15e708, s3) -> bc_st sp mem raddr n d src 0 false s3 ->
            satisfies_all prog (memmove_invs mem d src n sp raddr) (memmove_exits mem d src n sp raddr) (xs3::t3)).
  { intros s3 t3 xs3 START3 (M & H1 & H2 & H3 & H4 & H5 & H6 & _).
    apply (memmove_partial_correctness prog s3); try assumption.
    unfold memmove_pre. repeat split; assumption. }
  assert (PRE: bc_st sp mem raddr n src d 0 false s) by (unfold bc_st; bc_close).
  clear X0 X1 X2 MEM SP X30 MDL.
  unfold memmove_invs, memmove_exits in *.
  destruct (mv_overlapb d src n); [|destruct (n <=? 128)].
  all: set (I := _ : trace -> option Prop) in CALLEE |- *; set (X := _ : trace -> bool) in CALLEE |- *.
  all: assert (HI: ∀ x t1 t2, I (x::t1) = I (x::t2)) by (intros [[a|i] s1] t1 t2; reflexivity).
  all: assert (HX: ∀ x t1 t2, X (x::t1) = X (x::t2)) by (intros [[a|i] s1] t1 t2; reflexivity).
  all: assert (XNIL: X nil = false) by reflexivity.
  (* mov x3, x0 *)
  all: apply (step_satisfies_all prog I X HI HX XNIL 0x15e0ec 0x15e0f0 4 (ltac:(bc_q 0x15e0ec))
                (fun s t => eq_refl) (fun s t => eq_refl) (fun s1 => PB s1 0x15e0ec _ eq_refl)
                (bc_st sp mem raddr n src d 0 false) (bc_st sp mem raddr n src d src true)
                (bc_step1 sp mem raddr n src d)) with (s := s); [|exact ENTRY|exact PRE].
  (* mov x0, x1 *)
  all: intros s1 t1 xs1 START1 PQ1.
  all: apply (step_satisfies_all prog I X HI HX XNIL 0x15e0f0 0x15e0f4 4 (ltac:(bc_q 0x15e0f0))
                (fun s t => eq_refl) (fun s t => eq_refl) (fun s1 => PB s1 0x15e0f0 _ eq_refl)
                (bc_st sp mem raddr n src d src true) (bc_st sp mem raddr n d d src true)
                (bc_step2 sp mem raddr n src d)) with (s := s1); [|exact START1|exact PQ1].
  (* mov x1, x3 *)
  all: intros s2 t2 xs2 START2 PQ2.
  all: apply (step_satisfies_all prog I X HI HX XNIL 0x15e0f4 0x15e0f8 4 (ltac:(bc_q 0x15e0f4))
                (fun s t => eq_refl) (fun s t => eq_refl) (fun s1 => PB s1 0x15e0f4 _ eq_refl)
                (bc_st sp mem raddr n d d src true) (bc_st sp mem raddr n d src 0 false)
                (bc_step3 sp mem raddr n src d)) with (s := s2); [|exact START2|exact PQ2].
  (* b memmove *)
  all: intros s3 t3 xs3 START3 PQ3.
  all: apply (tailcall_satisfies_all prog I X HI HX XNIL 0x15e0f8 0x15e708
                (fun s t => eq_refl) (fun s t => eq_refl) (fun s1 => PB s1 0x15e0f8 _ eq_refl)
                (bc_st sp mem raddr n d src 0 false)) with (s := s3).
  all: first
    [ exact CALLEE | exact START3 | exact PQ3
    | (intros s4 s5 EQ (M & H1 & H2 & H3 & H4 & H5 & H6 & H7); unfold bc_st; rewrite <- !EQ;
       repeat split; try assumption; try (intro HH; discriminate HH); intros v w CV; rewrite <- EQ; exact (M v w CV)) ].
Qed.
