(* strrchr -- musl 1.2.6 (Alpine 1.2.6-r6), aarch64, compiled C (calls strlen, tail-calls memrchr)

   SEMANTICS
   ---------
   musl's src/string/strrchr.c:
       return __memrchr(s, c, strlen(s) + 1);
   The binary pushes a 48-byte frame (X29, X30 at sp-48/sp-40, X19 at
   sp-32, the 32-bit c at sp-4), keeps s in X19, calls strlen (0x15efa8),
   reloads c, sets X2 = strlen(s) + 1, X0 = s, restores X19/X29/X30 and SP,
   and tail-calls memrchr (b 0x15e83c).  strlen's whole proof
   (strlen_proof.v) is reused via lib/GrokCall.v (satisfies_all_transfer),
   with X19 = s carried across the call by lib/GrokKeep.v; memrchr's
   invariants (memrchr_defs.v) are instantiated at level 1 and its VCs are
   closed with the shared closers of memrchr_lib.v.

   SPECIFICATION (man 3 strrchr, Linux man-pages 6.9.1)
   ----------------------------------------------------
     SYNOPSIS
            #include <string.h>
            char *strrchr(const char *s, int c);

     DESCRIPTION
            The strrchr() function returns a pointer to the last occurrence
            of the character c in the string s.
            Here "character" means "byte"; these functions do not work with
            wide or multibyte characters.

     RETURN VALUE
            The strrchr() function returns a pointer to the matched
            character or NULL if the character is not found.  The
            terminating null byte is considered part of the string, so that
            if c is specified as '\0', these functions return a pointer to
            the terminator.

   THEOREM AND PRECONDITIONS
   -------------------------
   strrchr_partial_correctness:
   - k is the length of s in the memory seen by strlen, i.e. after the
     frame is pushed (rr_frame: mem with x29, raddr, x19, c stored at
     sp-48, sp-40, sp-32, sp-4); this equals the entry memory whenever the
     string does not overlap [sp-48, sp).  n = k + 1.
   - memrchr's precondition: 0 < s, s + n < 2^64, and, only when memrchr
     takes its NEON block path (n > 14 and (s + n) mod 16 = 0), its three
     .rodata constants are intact in the framed memory (rodata_ok, see
     memrchr_full_defs.v).  Both memrchr paths are verified; the proof steps
     the ORR-fused program rr_opt = GrokPilOpt.opt_prog orr_fuse rr_prog and transfers
     the result to rr_prog with satisfies_all_opt (no trusted code added).

   PROVENANCE
   ----------
   Binary:  alpine_musl/aarch64/lib/libc.musl-aarch64.so.1 (symlink to
            ld-musl-aarch64.so.1), from musl-1.2.6-r6.apk (Alpine aarch64,
            apk sha256 180b2e52dbd452919c3271ed9dddf06826cee9a387650c81c00c7ac393031c5b)
            sha256 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
            strrchr at 0x5f228 (ELF vaddr); 0x15f228 in Ghidra (image base 0x100000);
            callees strlen 0x15efa8, memrchr 0x15e83c.
   Lifter:  Ghidra 12.0 PUBLIC (headless, pyghidraRun) + pcode2coq_headless.py,
            our copy in ../lifter (picinae-llm tools/ghidra-lifter at a4bae9c +
            local fixes, see ../lifter/README_GROK.md), options
            --globalAddressing --typeCheck; see ../lifted/strrchr_armv8.v,
            memrchr_armv8.v, strlen_armv8.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS64)
   ------------------------------------
   Input:   X0 = s = p, X1 = c; X30 = raddr, SP = sp, X19 = x19, X29 = x29;
            mem = memory on entry.  Let m' = rr_frame sp mem raddr x19 x29 c
            and c8 = c mod 2^8 (= c8 (c mod 2^32), memrchr_lib.c8_32).
   Output:  At memrchr's RET (0x15e948; mrc_post at level 1): memory = m',
            SP = sp, X30 = raddr, X19 = x19, X29 = x29, and either
            X0 = p + j for some j < n with m'[p+j] = c8 and no byte equal to c8
            in [p+j+1, p+n), or X0 = 0 and no byte equal to c8 in [p, p+n).
            (Bytes [p, p+n) are the string including its terminator.)
            X20..X28 and Z8..Z15 are never written by strrchr, strlen or
            memrchr (strrchr_preserves_other_callee_saved).
 *)
From Stdlib Require Import Utf8 NArith Lia List.
Require Import Picinae_armv8.
From Grok.lifted Require strrchr_armv8 memrchr_armv8 strlen_armv8.
From Grok.lib Require Import GrokCommon GrokStep GrokCall GrokKeep.
From Grok.lib Require Import GrokPilOpt GrokPilOptInv GrokLaneW GrokWords GrokNeon.
From Grok.proofs Require Import strlen_proof memrchr_defs memrchr_lib memrchr_full_defs memrchr_full_lib.
From Grok.proofs Require Import strrchr_defs strrchr_callees strrchr_vc_vld strrchr_vc_vtbl strrchr_vc_vzip strrchr_vc_vcmp strrchr_vc_vorr.
Import ARM8Notations.
Open Scope N.

Theorem strrchr_partial_correctness:
  ∀ prog s sp mem raddr x19 x29 p c n k t xs'
    (P2: prog_subset strrchr_armv8.strrchr_armv8 prog) (P1: prog_subset memrchr_armv8.memrchr_armv8 prog) (P0: prog_subset strlen_armv8.strlen_armv8 prog)
    (ENTRY: startof t xs' = (Addr 0x15f228, s)) (MDL: models arm8typctx s)
    (SP: s R_SP = sp) (MEM: s V_MEM64 = mem) (X30: s R_X30 = raddr) (X0: s R_X0 = p) (X1: s R_X1 = c)
    (X19: s R_X19 = x19) (X29: s R_X29 = x29)
    (NF: nilfree (rr_frame sp mem raddr x19 x29 c) p k) (NZ: rr_frame sp mem raddr x19 x29 c Ⓑ[p + k] = 0)
    (KN: n = k + 1) (PP: 0 < p) (PN: p + n < 2^64) (ROD: 14 < n -> (p + n) mod 16 = 0 -> rodata_ok (rr_frame sp mem raddr x19 x29 c)),
  satisfies_all prog (invs1 sp mem raddr x19 x29 p c n) (exits1 sp mem raddr x19 x29 p c n) (xs'::t).
Proof.
  intros.
  eapply satisfies_all_pmono with (p1:=rr_prog).
    apply rr_prog_mono; assumption.
    intros a s1 t1 EXIT NOCODE. unfold invs1, make_invs. rewrite NOCODE. reflexivity.
    intros xs1 t1 START. rewrite ENTRY in START.
    clear - MDL SP MEM X30 X0 X1 X19 X29 NF NZ KN PP PN ROD START. rename t1 into t. rename xs1 into xs'. rename START into ENTRY.
  (* step the ORR-fused program (GrokPilOpt): same traces, so satisfies_all is equivalent *)
  apply (satisfies_all_opt orr_fuse). fold rr_opt.
  apply prove_invs.
  simpl. rewrite ENTRY. arm8_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply rr_opt_welltyped. intro MDL1.
  clear - PRE MDL1 NF NZ KN PP PN ROD. rename t1 into t.
  destruct_inv 64 PRE.
  - (* entry 0x15e83c: scalar loop (n <= 14 or unaligned end) or NEON loop with j = 0 *)
    clear NF NZ KN PP PN ROD.
    destruct PRE as (X0 & X1 & X2 & MEM & SP & X30 & PP & PN & ROD & X19 & X29).
    repeat grok_step; try match goal with H: models _ _ |- _ => clear H end; bools_to_props_mr.
    all: try solve [timeout 60 mrc_enter n].
    all: mrf_n15.
    all: match goal with R: _ -> _ -> rodata_ok ?M |- _ => assert (ROD': rodata_ok M) by (destruct (N.eq_dec ((p + n) mod 16) 0) as [EQ|EQ];
           [apply ROD; [clear - E1 E2; lia | exact EQ] | exfalso; lia]) end.
    all: clear ROD; destruct ROD' as (R0 & R1 & R2).
    all: assert (N15: 15 <= n) by (clear - E1 E2; lia).
    all: refine (ex_intro _ 0 _); rewrite R0, R1, R2.
    all: split; [exact N15|]. all: split; [apply N.le_0_l|]. all: split; [reflexivity|].
    all: split; [rewrite msub_small by (clear - N15 PN; lia); rewrite N.shiftr_div_pow2; reflexivity|].
    all: split; [rewrite msub_small by (clear - N15 PN PP; lia); clear - N15 PN PP; lia|].
    all: split; [rewrite N.mul_0_r, N.sub_0_r, N.add_0_r; apply N.mod_small; clear - PN; lia|].
    all: repeat match goal with |- _ /\ _ => split end; try reflexivity; try assumption.
    all: try (rewrite N.mul_0_r, N.sub_0_r; apply nomatch_empty).
    all: try (rewrite !c8_32; reflexivity).  (* key = c mod 2^8 = c8 (c mod 2^32) *)
  - (* NEON loop head 0x15e890 *)
    clear NF NZ KN PP PN ROD.
    destruct PRE as (j & N15 & JB & X2 & X4 & X3 & Z28 & Z23 & Z22 & Z25 & Z27 & X0 & X1 & PP & PN & NM & MEM & SP & X30 & X19 & X29).
    pose proof (mf_divfacts n) as DV.
    repeat grok_step; try match goal with H: models _ _ |- _ => clear H end; bools_to_props_mr.
    + (* loop test passed: block j *)
      exists j. rewrite (N.mod_small (1 + j)) in * by (clear - JB PN DV; lia).
      rewrite (N.mod_small ((n - 15) / 16)) in * by (clear - PN DV; lia).
      match goal with BC: (if ?a then _ else _) .| (if ?b then _ else _) = _ |- _ =>
        destruct a eqn:?; destruct b eqn:?; cbn in BC; try discriminate end.
      bools_to_props_mr.
      repeat match goal with |- _ /\ _ => split end; try reflexivity; try assumption; lia.
    + (* loop done: scalar tail with k = n - 16 j *)
      exists (n - 16 * j). rewrite (N.mod_small (1 + j)) in * by (clear - JB PN DV; lia).
      repeat match goal with |- _ /\ _ => split end; try reflexivity; try assumption.
      all: try lia.
      all: try (apply mf_tail_x2; [assumption|assumption|lia]).
      all: rewrite msub1 by lia; reflexivity.
  - (* memrchr NEON block, ldr 0x15e89c: strrchr_vc_vld.v *)
    exact (strrchr_vc_vld _ _ _ _ _ _ _ _ _ _ MDL1 PRE).
  - (* memrchr NEON block, tbl 0x15e8a0: strrchr_vc_vtbl.v *)
    exact (strrchr_vc_vtbl _ _ _ _ _ _ _ _ _ _ MDL1 PRE).
  - (* memrchr NEON block, zips 0x15e8a4..0x15e8b8: strrchr_vc_vzip.v *)
    exact (strrchr_vc_vzip _ _ _ _ _ _ _ _ _ _ MDL1 PRE).
  - (* memrchr NEON block, compares 0x15e8bc..0x15e8c8: strrchr_vc_vcmp.v *)
    exact (strrchr_vc_vcmp _ _ _ _ _ _ _ _ _ _ MDL1 PRE).
  - (* memrchr NEON block, orr/umaxp/fmov 0x15e8cc..0x15e8dc: strrchr_vc_vorr.v *)
    exact (strrchr_vc_vorr _ _ _ _ _ _ _ _ _ _ MDL1 PRE).
  - (* NEON test 0x15e8e0 (cbnz x5) *)
    clear NF NZ KN PP PN ROD.
    destruct PRE as (j & N15 & JB & X2 & X4 & X3 & Z28 & Z23 & Z22 & Z25 & Z27 & X0 & X1 & PP & PN & NM & NM5 & MEM & SP & X30 & X19 & X29).
    pose proof (mf_divfacts n) as DV.
    repeat grok_step; try match goal with H: models _ _ |- _ => clear H end; bools_to_props_mr.
    + (* match in the block: scalar tail from k = n - 16 j *)
      exists (n - 16 * j).
      repeat match goal with |- _ /\ _ => split end; try reflexivity; try assumption.
      all: try lia.
      all: try (apply mf_tail_x2; [assumption|assumption|lia]).
      all: rewrite msub1 by lia; reflexivity.
    + (* no match: next block *)
      exists (j + 1).
      repeat match goal with |- _ /\ _ => split end; try reflexivity; try assumption; try lia.
      all: try (apply mf_add16; [assumption|assumption|lia]).
      replace (n - 16 * (j + 1)) with (n - 16 * j - 16) by lia; apply NM5; assumption.
  - (* scalar tail 0x15e8f8 *)
    clear NF NZ KN PP PN ROD.
    destruct PRE as (kk & KN & X2 & X3 & X1 & PP & PN & NM & MEM & SP & X30 & X19 & X29).
    repeat grok_step; try match goal with H: models _ _ |- _ => clear H end; bools_to_props_mr.
    all: first [ solve [mrc_null kk NM BC] | solve [mrc_found kk NM BC BC0] | solve [mrf_next kk NM BC BC0] ].
  - (* scalar loop 0x15e924 *)
    clear NF NZ KN PP PN ROD.
    destruct PRE as (kk & KN & X2 & X4 & X1 & PP & PN & NM & MEM & SP & X30 & X19 & X29).
    repeat grok_step; try match goal with H: models _ _ |- _ => clear H end; bools_to_props_mr.
    all: first [ solve [mrc_null kk NM BC] | solve [mrc_found kk NM BC BC0] | solve [mrc_next kk NM BC BC0] ].
  - (* strrchr entry 0x15f228 *)
    destruct PRE as (X0 & X1 & MEM & SP & X30 & X19 & X29).
    pose proof (MDL1 R_SP 64 eq_refl) as SP64. rewrite SP in SP64. simpl in SP64.
    pose proof (MDL1 R_X0 64 eq_refl) as P64. rewrite X0 in P64. simpl in P64.
    pose proof (MDL1 R_X1 64 eq_refl) as C64. rewrite X1 in C64. simpl in C64.
    pose proof (MDL1 R_X30 64 eq_refl) as R64. rewrite X30 in R64. simpl in R64.
    pose proof (MDL1 R_X29 64 eq_refl) as W29. rewrite X29 in W29. simpl in W29.
    pose proof (MDL1 R_X19 64 eq_refl) as W19. rewrite X19 in W19. simpl in W19.
    do 6 arm8_step.
    set (s2 := update _ _ _).
    eapply models_after_steps. eassumption. apply rr_opt_welltyped. intro MDL2.
    (* perform_call needs the invariant sets built over the stepped program rr_opt *)
    unfold invs1, exits1. rewrite <- (make_invs_opt_fun orr_fuse 1 rr_prog), <- (make_exits_opt_fun orr_fuse 1 rr_prog). fold rr_opt.
    eapply (perform_call 0). reflexivity.
    intros. unfold rr_opt; rewrite make_invs_opt_fun, make_exits_opt_fun.
    apply (proj2 (satisfies_all_opt orr_fuse _ _ _ _)). eapply strlen_correct_in_strrchr; first [ eassumption | reflexivity ].
    reflexivity.
    intros.
    (* back to invariant sets over rr_prog, the shape arm8_step handles elsewhere *)
    unfold rr_opt; rewrite (make_invs_opt_fun orr_fuse 1 rr_prog), (make_exits_opt_fun orr_fuse 1 rr_prog); fold rr_opt.
    unfold s2 in PRE. psimpl in PRE.
    assert (MDL': models arm8typctx s').
      eapply preservation_exec_prog; try eassumption. apply rr_opt_welltyped.
    set (t' := t2++t0++_::t) in *. clearbody s2 t'.
    clear - PRE MDL' SP64 P64 C64 R64 W29 W19 NF NZ KN PP PN ROD.
    rename MDL' into MDL. rename s' into s.
    destruct_inv 64 PRE.
    destruct PRE as ((k' & KLT & R0 & NF' & Z & MEM & SP & X30) & XR19).
    assert (k' = k) by (eapply strlen_post_unique; eassumption).
    subst k'.
    unfold rr_mem, rr_frame in MEM.
    repeat arm8_step.
    (* one tactic per conjunct: a blanket `try reflexivity` on (1 ⊕ k = n) ran out of memory *)
    split; [reflexivity|]. split; [reflexivity|].
    split; [rewrite KN, N.add_comm; apply N.mod_small; lia|].
    split; [reflexivity|]. split; [apply N.mod_small; assumption|].
    split; [apply N.mod_small; assumption|]. split; [assumption|]. split; [assumption|].
    split; [exact ROD|]. split; apply N.mod_small; assumption.
Qed.

(* Frame: the AAPCS64 callee-saved registers other than X19/X29/X30 are never
   written by strrchr, strlen or memrchr. *)
Theorem strrchr_preserves_other_callee_saved:
  ∀ r, In r (R_X20 :: R_X21 :: R_X22 :: R_X23 :: R_X24 :: R_X25 :: R_X26 :: R_X27 :: R_X28 ::
             R_Z8 :: R_Z9 :: R_Z10 :: R_Z11 :: R_Z12 :: R_Z13 :: R_Z14 :: R_Z15 :: nil) ->
  forall_endstates rr_prog (fun _ s _ s' => s r = s' r).
Proof. prove_regs_noassign. Qed.
