(* Additional parity-priority tail wrappers: ispunct_l and iswblank_l

   SEMANTICS
   ---------
   Both entries ignore the locale argument and tail-branch to the corresponding
   verified non-_l function.  Their theorems preserve the complete underlying
   specifications, including ispunct's saved-stack frame and the exact Boolean
   results of isblank on this musl build.

   PROVENANCE
   ----------
   Binary:  coqettu/alpine_musl/armv7/lib/ld-musl-armhf.so.1, musl 1.2.6-r6
            sha256 30ad527c462b535e1b83932f70f1b6f3b00d999f95683fc1c3a877d0ac8e779e
            ispunct_l at 0x4d9f2; iswblank_l at 0x4da44 (lifted addresses).
   Lifter:  Ghidra 12.0 (headless) + pcode2coq, global addressing.
   Model:   This specification and proof were written by Kimi, an AI model by
            Moonshot AI, and machine-checked by Rocq.  The underlying proofs
            stop before POP or BX LR where the ISA-mode-switch userop occurs.
 *)

From Stdlib Require Import NArith.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import
  armv7_tail
  ispunct_armv7 ispunct_family ispunct_proof ispunct_l_armv7
  isblank_armv7 isblank_proof iswblank_armv7 iswblank_proof iswblank_l_armv7.
Import ARM7Notations.
Open Scope N.

Definition ispunct_l_entry : addr := 0x4d9f2.
Definition iswblank_l_entry : addr := 0x4da44.

Theorem ispunct_l_correct :
  forall prog (EXTW : prog_subset ispunct_l_armv7 prog)
         (EXTB : prog_subset ispunct_program prog) ps t xs
         (ENTRY : startof t xs = (Addr ispunct_l_entry, ps))
         (MDL : models arm7typctx ps),
    satisfies_all prog
      (make_invs 1 ispunct_program (ispunct_family ps ps))
      (make_exits 1 ispunct_program (ispunct_family ps ps)) (xs :: t).
Proof.
  intros. eapply tail_jmp_correct with (pjump := ispunct_l_armv7)
    (entry := ispunct_l_entry) (target := ispunct_entry).
  - eassumption.
  - reflexivity.
  - intros [[] s] t'; reflexivity.
  - intros [[] s] t'; reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - eassumption.
  - eassumption.
  - intros. eapply ispunct_correct; eassumption.
Qed.

Theorem iswblank_l_correct :
  forall prog (EXTW : prog_subset iswblank_l_armv7 prog)
         (EXTB : prog_subset iswblank_armv7 prog)
         (EXTC : prog_subset isblank_armv7 prog) s0 t xs
         (ENTRY : startof t xs = (Addr iswblank_l_entry, s0))
         (MDL : models arm7typctx s0),
    satisfies_all prog (isblank_invs s0) isblank_exit (xs :: t).
Proof.
  intros. eapply tail_jmp_correct with (pjump := iswblank_l_armv7)
    (entry := iswblank_l_entry) (target := iswblank_entry).
  - eassumption.
  - reflexivity.
  - intros [[] s] t'; reflexivity.
  - intros [[] s] t'; reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - eassumption.
  - eassumption.
  - intros. eapply iswblank_correct; eassumption.
Qed.
