(* bcmp -- compare two byte arrays

   SEMANTICS
   ---------
   This entry is a direct tail branch to the verified memcmp implementation.
   It therefore has memcmp's exact first-difference result, which is stronger
   than bcmp's required zero/nonzero distinction.

   SPECIFICATION (POSIX bcmp)
   --------------------------
   For byte arrays of length n, the result is zero exactly when the arrays are
   equal.  The inherited postcondition identifies the first unequal byte when
   one exists and proves that memory, SP, LR, and callee-saved registers are
   preserved.

   PROVENANCE
   ----------
   Binary:  coqettu/alpine_musl/armv7/lib/ld-musl-armhf.so.1, musl 1.2.6-r6
            sha256 30ad527c462b535e1b83932f70f1b6f3b00d999f95683fc1c3a877d0ac8e779e
            bcmp at lifted entry 0x5af80; memcmp at 0x5b0b2.
   Lifter:  Ghidra 12.0 (headless) + pcode2coq, global addressing.
   Model:   This specification and proof were written by Kimi, an AI model by
            Moonshot AI, and machine-checked by Rocq.  The proof stops before
            the callee's BX LR because the ISA-mode-switch userop is unmodeled.
 *)

From Stdlib Require Import NArith.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import
  armv7_tail memcmp_armv7 memcmp_proof bcmp_armv7.
Import ARM7Notations.
Open Scope N.

Definition bcmp_entry : addr := 0x5af80.

Theorem bcmp_nwc : forall s1 s2, bcmp_armv7 s1 = bcmp_armv7 s2.
Proof. reflexivity. Qed.

Theorem bcmp_welltyped : welltyped_prog arm7typctx bcmp_armv7.
Proof. exact welltyped. Qed.

Theorem bcmp_correct :
  forall prog (EXTW : prog_subset bcmp_armv7 prog)
         (EXTB : prog_subset memcmp_armv7 prog) s0 t xs
         (ENTRY : startof t xs = (Addr bcmp_entry, s0))
         (MDL : models arm7typctx s0),
    satisfies_all prog (memcmp_invs s0) memcmp_exit (xs :: t).
Proof.
  intros. eapply tail_jmp_correct with (pjump := bcmp_armv7)
    (entry := bcmp_entry) (target := memcmp_entry).
  - eassumption.
  - reflexivity.
  - intros [[] s] t'; reflexivity.
  - intros [[] s] t'; reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - eassumption.
  - eassumption.
  - intros. eapply memcmp_correct; eassumption.
Qed.
