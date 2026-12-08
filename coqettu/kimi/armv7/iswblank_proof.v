(* iswblank -- wide blank-character predicate

   SEMANTICS
   ---------
   This musl build implements iswblank as a direct tail branch to isblank.
   The theorem inherits isblank's exact full-register result and preservation
   conditions, including its modular arithmetic outside the ASCII range.

   PROVENANCE
   ----------
   Binary:  coqettu/alpine_musl/armv7/lib/ld-musl-armhf.so.1, musl 1.2.6-r6
            sha256 30ad527c462b535e1b83932f70f1b6f3b00d999f95683fc1c3a877d0ac8e779e
            iswblank at lifted entry 0x4da40; isblank at 0x4d972.
   Lifter:  Ghidra 12.0 (headless) + pcode2coq, global addressing.
   Model:   This specification and proof were written by Kimi, an AI model by
            Moonshot AI, and machine-checked by Rocq.  The proof stops before
            the callee's BX LR because the ISA-mode-switch userop is unmodeled.
 *)

From Stdlib Require Import NArith.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import
  armv7_tail isblank_armv7 isblank_proof iswblank_armv7.
Import ARM7Notations.
Open Scope N.

Definition iswblank_entry : addr := 0x4da40.

Theorem iswblank_nwc : forall s1 s2, iswblank_armv7 s1 = iswblank_armv7 s2.
Proof. reflexivity. Qed.

Theorem iswblank_welltyped : welltyped_prog arm7typctx iswblank_armv7.
Proof. exact welltyped. Qed.

Theorem iswblank_correct :
  forall prog (EXTW : prog_subset iswblank_armv7 prog)
         (EXTB : prog_subset isblank_armv7 prog) s0 t xs
         (ENTRY : startof t xs = (Addr iswblank_entry, s0))
         (MDL : models arm7typctx s0),
    satisfies_all prog (isblank_invs s0) isblank_exit (xs :: t).
Proof.
  intros. eapply tail_jmp_correct with (pjump := iswblank_armv7)
    (entry := iswblank_entry) (target := isblank_entry).
  - eassumption.
  - reflexivity.
  - intros [[] s] t'; reflexivity.
  - intros [[] s] t'; reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - eassumption.
  - eassumption.
  - intros. eapply isblank_correct; eassumption.
Qed.
