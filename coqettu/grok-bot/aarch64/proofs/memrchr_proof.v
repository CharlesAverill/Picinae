(* memrchr -- musl 1.2.6 (Alpine 1.2.6-r6), aarch64, compiled C (src/string/memrchr.c)

   SEMANTICS
   ---------
   void *memrchr(const void *s, int c, size_t n): scans the n bytes at s
   backwards for the byte (unsigned char)c and returns a pointer to the
   last occurrence, or a null pointer if there is none.  musl's C:
     const unsigned char *s = m; c = (unsigned char)c;
     while (n--) if (s[n]==c) return s+n;   (as a void pointer)
     return 0;
   GCC vectorised the loop: when n > 14 and s+n is 16-byte aligned the
   binary first runs a NEON block search (0x15e85c..0x15e8e8: tbl, zip,
   cmeq, orr, umaxp; 16 bytes per iteration, from the end), then a scalar
   tail (0x15e8f8..0x15e914); otherwise it runs only the scalar byte loop
   at 0x15e918..0x15e940.  Both paths are verified.

   SPECIFICATION (man 3 memrchr, Linux man-pages 6.9.1)
   ----------------------------------------------------
     The memrchr() function is like the memchr() function, except that it
     searches backward from the end of the n bytes pointed to by s instead
     of forward from the beginning.
     The memchr() and memrchr() functions return a pointer to the matching
     byte or NULL if the character does not occur in the given memory area.

   THEOREM AND PRECONDITIONS
   -------------------------
   memrchr_partial_correctness (both paths):
   - 0 < s and s + n < 2^64: the loops compare the cursor against s - 1,
     so the object must not start at address 0 or wrap the address space.
   - only when the NEON path is taken (n > 14 and (s + n) mod 16 = 0):
     rodata_ok mem -- memory holds the binary's read-only constants the
     NEON path loads (0x16ed20: 0; 0x16ed30: the tbl byte-reversal index
     vector; 0x16ed40: -16), see memrchr_full_defs.v.  (The previous
     theorem excluded the NEON path by assuming n <= 14 or (s + n) mod 16
     <> 0; that assumption is gone.)

   PROOF METHOD
   ------------
   The proof steps opt_prog orr_fuse memrchr_armv8: the lifted program after the
   certified PIL pass GrokPilOpt (lib/GrokPilOpt.v), which fuses the 16
   byte-wise moves Ghidra emits for each vector ORR into one 128-bit move.
   GrokPilOpt.satisfies_all_opt (opt_prog f p and p have exactly the same
   executions) transfers the result to the unmodified lift memrchr_armv8,
   so the pass is not trusted.  NEON lanes are read with GrokLaneW /
   GrokWords / GrokNeon.  The NEON block 0x15e89c..0x15e8dc is checked as
   five VC lemmas (one proof term each, to stay under the 8 GB cap):
   memrchr_vc_vld (ldr), _vtbl (tbl), _vzip (zips), _vcmp (cmeq), _vorr
   (orr/umaxp/fmov), with intermediate invariants mrf_vld/vtbl/vzip/vcmp
   in memrchr_full_defs.v.

   PROVENANCE
   ----------
   Binary:  alpine_musl/aarch64/lib/libc.musl-aarch64.so.1 (symlink to
            ld-musl-aarch64.so.1), from musl-1.2.6-r6.apk (Alpine aarch64,
            apk sha256 180b2e52dbd452919c3271ed9dddf06826cee9a387650c81c00c7ac393031c5b)
            sha256 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
            memrchr at 0x5e83c (ELF vaddr); 0x15e83c in Ghidra (image base 0x100000)
   Lifter:  Ghidra 12.0 PUBLIC (headless, pyghidraRun) + pcode2coq_headless.py,
            our copy in ../lifter (picinae-llm tools/ghidra-lifter at a4bae9c +
            local fixes, see ../lifter/README_GROK.md), options
            --globalAddressing --typeCheck; see ../lifted/memrchr_armv8.v.
            AArch64 sleigh spec with the Grok Bot TBL/UMAXP patch (../ghidra_patches/;
            stock Ghidra lifts both to no-ops).
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS64)
   ------------------------------------
   Input:   X0 = s = p, X1 = c, X2 = n; X30 = return address raddr; SP = sp;
            mem = memory on entry.  c8 = c mod 2^8.  (Invariants: memrchr_full_defs.v.)
   Output:  At the RET (0x15e948), either X0 = p + k for some k < n with
            mem[p+k] = c8 and no byte equal to c8 in [p+k+1, p+n), or X0 = 0
            and no byte equal to c8 in [p, p+n).  Memory, SP and X30 are
            unchanged; the AAPCS64 callee-saved registers are unchanged
            (memrchr_preserves_callee_saved).
 *)
From Stdlib Require Import Utf8 NArith Lia List.
Require Import Picinae_armv8.
From Grok.lifted Require Import memrchr_armv8.
From Grok.lib Require Import GrokCommon GrokStep GrokCov GrokPilOpt GrokLaneW GrokWords GrokNeon.
From Grok.proofs Require Import memrchr_defs memrchr_lib memrchr_full_defs memrchr_full_lib memrchr_vc_vld memrchr_vc_vtbl memrchr_vc_vzip memrchr_vc_vcmp memrchr_vc_vorr.
Import ARM8Notations.
Open Scope N.

Theorem memrchr_welltyped: welltyped_prog arm8typctx memrchr_armv8.
Proof. Picinae_typecheck. Qed.

Theorem memrchr_nwc: ∀ s2 s1, memrchr_armv8 s1 = memrchr_armv8 s2.
Proof. reflexivity. Qed.

Theorem memrchr_preserves_callee_saved:
  ∀ r, In r aapcs64_callee_saved ->
  forall_endstates memrchr_armv8 (fun _ s _ s' => s r = s' r).
Proof. prove_regs_noassign. Qed.

Theorem memrchr_preserves_x30:
  forall_endstates memrchr_armv8 (fun _ s _ s' => s R_X30 = s' R_X30).
Proof. apply noassign_prog_same. prove_noassign. Qed.

(* The optimised program (GrokPilOpt.opt_prog orr_fuse: ORR byte moves fused) is what the proof steps. *)
Theorem memrchr_opt_welltyped: welltyped_prog arm8typctx memrchr_opt.
Proof. exact mf_opt_welltyped. Qed.

Theorem memrchr_opt_correct: ∀ s sp mem raddr x19 x29 p c n t xs'
    (ENTRY: startof t xs' = (Addr 0x15e83c, s))
    (MDL: models arm8typctx s) (HPRE: mrf_pre sp mem raddr x19 x29 p c n s),
  satisfies_all memrchr_opt (memrchr_full_invs 0 sp mem raddr x19 x29 p c n)
                            (memrchr_full_exits 0 sp mem raddr x19 x29 p c n) (xs'::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. arm8_step. exact HPRE.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply memrchr_opt_welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  - (* entry 0x15e83c: scalar loop (n <= 14 or unaligned end) or NEON loop with j = 0 *)
    destruct PRE as (X0 & X1 & X2 & MEM & SP & X30 & PP & PN & ROD & X19 & X29).
    repeat grok_step; try match goal with H: models _ _ |- _ => clear H end; bools_to_props_mr.
    all: try solve [timeout 60 mrc_enter n].
    all: mrf_n15.
    all: assert (ROD': rodata_ok mem) by (destruct (N.eq_dec ((p + n) mod 16) 0) as [M|M];
           [apply ROD; [clear - E1 E2; lia | exact M] | exfalso; lia]).
    all: clear ROD; destruct ROD' as (R0 & R1 & R2).
    all: assert (N15: 15 <= n) by (clear - E1 E2; lia).
    all: refine (ex_intro _ 0 _); rewrite R0, R1, R2.
    all: split; [exact N15|]. all: split; [apply N.le_0_l|]. all: split; [reflexivity|].
    all: split; [rewrite msub_small by (clear - N15 PN; lia); rewrite N.shiftr_div_pow2; reflexivity|].
    all: split; [rewrite msub_small by (clear - N15 PN PP; lia); clear - N15 PN PP; lia|].
    all: split; [rewrite N.mul_0_r, N.sub_0_r, N.add_0_r; apply N.mod_small; clear - PN; lia|].
    all: repeat match goal with |- _ /\ _ => split end; try reflexivity; try assumption.
    all: try (rewrite N.mul_0_r, N.sub_0_r; apply nomatch_empty).
  - (* NEON loop head 0x15e890 *)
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
  - (* NEON block, ldr 0x15e89c: memrchr_vc_vld.v *)
    exact (memrchr_vc_vld _ _ _ _ _ _ _ _ _ _ MDL1 PRE).
  - (* NEON block, tbl 0x15e8a0: memrchr_vc_vtbl.v *)
    exact (memrchr_vc_vtbl _ _ _ _ _ _ _ _ _ _ MDL1 PRE).
  - (* NEON block, zips 0x15e8a4..0x15e8b8: memrchr_vc_vzip.v *)
    exact (memrchr_vc_vzip _ _ _ _ _ _ _ _ _ _ MDL1 PRE).
  - (* NEON block, compares 0x15e8bc..0x15e8c8: memrchr_vc_vcmp.v *)
    exact (memrchr_vc_vcmp _ _ _ _ _ _ _ _ _ _ MDL1 PRE).
  - (* NEON block, orr/umaxp/fmov 0x15e8cc..0x15e8dc: memrchr_vc_vorr.v *)
    exact (memrchr_vc_vorr _ _ _ _ _ _ _ _ _ _ MDL1 PRE).
  - (* NEON test 0x15e8e0 (cbnz x5) *)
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
    destruct PRE as (k & KN & X2 & X3 & X1 & PP & PN & NM & MEM & SP & X30 & X19 & X29).
    repeat grok_step; try match goal with H: models _ _ |- _ => clear H end; bools_to_props_mr.
    all: first [ solve [mrc_null k NM BC] | solve [mrc_found k NM BC BC0] | solve [mrf_next k NM BC BC0] ].
  - (* scalar loop 0x15e924 *)
    destruct PRE as (k & KN & X2 & X4 & X1 & PP & PN & NM & MEM & SP & X30 & X19 & X29).
    repeat grok_step; try match goal with H: models _ _ |- _ => clear H end; bools_to_props_mr.
    all: first [ solve [mrc_null k NM BC] | solve [mrc_found k NM BC BC0] | solve [mrc_next k NM BC BC0] ].
Qed.

(* Main theorem, about the unmodified lifted program (via GrokPilOpt.satisfies_all_opt). *)
Theorem memrchr_partial_correctness: ∀ prog s sp mem raddr x19 x29 p c n t xs'
    (PROG: prog_subset memrchr_armv8 prog)
    (ENTRY: startof t xs' = (Addr 0x15e83c, s))
    (MDL: models arm8typctx s) (HPRE: mrf_pre sp mem raddr x19 x29 p c n s),
  satisfies_all prog (memrchr_full_invs 0 sp mem raddr x19 x29 p c n)
                     (memrchr_full_exits 0 sp mem raddr x19 x29 p c n) (xs'::t).
Proof.
  intros.
  eapply satisfies_all_pmono with (p1:=memrchr_armv8). exact PROG.
    intros a s1 t1 EXIT NOCODE. unfold memrchr_full_invs, make_invs. rewrite NOCODE. reflexivity.
    intros xs1 t1 START. rewrite ENTRY in START.
    apply (satisfies_all_opt orr_fuse). eapply memrchr_opt_correct; eassumption.
Qed.
