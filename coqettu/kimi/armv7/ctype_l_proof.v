(* Locale-insensitive character classification and conversion wrappers

   SEMANTICS
   ---------
   Each entry performs one direct tail branch to its already-verified base
   function.  The locale argument is therefore irrelevant on ARMv7 musl, and
   the complete base-function result, memory behavior, and register
   preservation properties hold unchanged.

   PROVENANCE
   ----------
   Binary:  coqettu/alpine_musl/armv7/lib/ld-musl-armhf.so.1, musl 1.2.6-r6
            sha256 30ad527c462b535e1b83932f70f1b6f3b00d999f95683fc1c3a877d0ac8e779e
   Lifter:  Ghidra 12.0 (headless) + pcode2coq, global addressing.
   Model:   This specification and proof were written by Kimi, an AI model by
            Moonshot AI, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS, Thumb state)
   -----------------------------------------------
   Each theorem starts at the named _l entry in an arbitrary program containing
   both that wrapper and its callee.  It establishes the callee's complete
   invariant family and exit condition.  As in the base proofs, execution stops
   before BX LR because the ISA-mode-switch userop is not modeled.
 *)

From Stdlib Require Import NArith.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import
  armv7_tail
  isalnum_armv7 isalnum_proof isalnum_l_armv7
  isalpha_armv7 isalpha_proof isalpha_l_armv7
  isblank_armv7 isblank_proof isblank_l_armv7
  iscntrl_armv7 iscntrl_proof iscntrl_l_armv7
  isdigit_armv7 isdigit_proof isdigit_l_armv7
  isgraph_armv7 isgraph_proof isgraph_l_armv7
  islower_armv7 islower_proof islower_l_armv7
  isprint_armv7 isprint_proof isprint_l_armv7
  isspace_armv7 isspace_proof isspace_l_armv7
  isupper_armv7 isupper_proof isupper_l_armv7
  isxdigit_armv7 isxdigit_proof isxdigit_l_armv7
  tolower_armv7 tolower_proof tolower_l_armv7
  toupper_armv7 toupper_proof toupper_l_armv7.
Import ARM7Notations.
Open Scope N.

Definition isalnum_l_entry : addr := 0x4d950.
Definition isalpha_l_entry : addr := 0x4d964.
Definition isblank_l_entry : addr := 0x4d980.
Definition iscntrl_l_entry : addr := 0x4d992.
Definition isdigit_l_entry : addr := 0x4d9a2.
Definition isgraph_l_entry : addr := 0x4d9b2.
Definition islower_l_entry : addr := 0x4d9c2.
Definition isprint_l_entry : addr := 0x4d9d2.
Definition isspace_l_entry : addr := 0x4da08.
Definition isupper_l_entry : addr := 0x4da18.
Definition isxdigit_l_entry : addr := 0x4dbd2.
Definition tolower_l_entry : addr := 0x4dbea.
Definition toupper_l_entry : addr := 0x4dbfc.

Ltac prove_ctype_tail wrapper entry_addr target_addr base_correct :=
  eapply tail_jmp_correct with (pjump := wrapper)
    (entry := entry_addr) (target := target_addr);
  [ eassumption
  | reflexivity
  | intros [[] s] t'; reflexivity
  | intros [[] s] t'; reflexivity
  | reflexivity
  | reflexivity
  | reflexivity
  | eassumption
  | eassumption
  | intros; eapply base_correct; eassumption ].

Theorem isalnum_l_correct :
  forall prog (EXTW : prog_subset isalnum_l_armv7 prog)
         (EXTB : prog_subset isalnum_armv7 prog) s0 t xs
         (ENTRY : startof t xs = (Addr isalnum_l_entry, s0))
         (MDL : models arm7typctx s0),
    satisfies_all prog (isalnum_invs s0) isalnum_exit (xs :: t).
Proof.
  intros. prove_ctype_tail isalnum_l_armv7 isalnum_l_entry isalnum_entry isalnum_correct.
Qed.

Theorem isalpha_l_correct :
  forall prog (EXTW : prog_subset isalpha_l_armv7 prog)
         (EXTB : prog_subset isalpha_armv7 prog) s0 t xs
         (ENTRY : startof t xs = (Addr isalpha_l_entry, s0))
         (MDL : models arm7typctx s0),
    satisfies_all prog (isalpha_invs s0) isalpha_exit (xs :: t).
Proof.
  intros. prove_ctype_tail isalpha_l_armv7 isalpha_l_entry isalpha_entry isalpha_correct.
Qed.

Theorem isblank_l_correct :
  forall prog (EXTW : prog_subset isblank_l_armv7 prog)
         (EXTB : prog_subset isblank_armv7 prog) s0 t xs
         (ENTRY : startof t xs = (Addr isblank_l_entry, s0))
         (MDL : models arm7typctx s0),
    satisfies_all prog (isblank_invs s0) isblank_exit (xs :: t).
Proof.
  intros. prove_ctype_tail isblank_l_armv7 isblank_l_entry isblank_entry isblank_correct.
Qed.

Theorem iscntrl_l_correct :
  forall prog (EXTW : prog_subset iscntrl_l_armv7 prog)
         (EXTB : prog_subset iscntrl_armv7 prog) s0 t xs
         (ENTRY : startof t xs = (Addr iscntrl_l_entry, s0))
         (MDL : models arm7typctx s0),
    satisfies_all prog (iscntrl_invs s0) iscntrl_exit (xs :: t).
Proof.
  intros. prove_ctype_tail iscntrl_l_armv7 iscntrl_l_entry iscntrl_entry iscntrl_correct.
Qed.

Theorem isdigit_l_correct :
  forall prog (EXTW : prog_subset isdigit_l_armv7 prog)
         (EXTB : prog_subset isdigit_armv7 prog) s0 t xs
         (ENTRY : startof t xs = (Addr isdigit_l_entry, s0))
         (MDL : models arm7typctx s0),
    satisfies_all prog (isdigit_invs s0) isdigit_exit (xs :: t).
Proof.
  intros. prove_ctype_tail isdigit_l_armv7 isdigit_l_entry isdigit_entry isdigit_correct.
Qed.

Theorem isgraph_l_correct :
  forall prog (EXTW : prog_subset isgraph_l_armv7 prog)
         (EXTB : prog_subset isgraph_armv7 prog) s0 t xs
         (ENTRY : startof t xs = (Addr isgraph_l_entry, s0))
         (MDL : models arm7typctx s0),
    satisfies_all prog (isgraph_invs s0) isgraph_exit (xs :: t).
Proof.
  intros. prove_ctype_tail isgraph_l_armv7 isgraph_l_entry isgraph_entry isgraph_correct.
Qed.

Theorem islower_l_correct :
  forall prog (EXTW : prog_subset islower_l_armv7 prog)
         (EXTB : prog_subset islower_armv7 prog) s0 t xs
         (ENTRY : startof t xs = (Addr islower_l_entry, s0))
         (MDL : models arm7typctx s0),
    satisfies_all prog (islower_invs s0) islower_exit (xs :: t).
Proof.
  intros. prove_ctype_tail islower_l_armv7 islower_l_entry islower_entry islower_correct.
Qed.

Theorem isprint_l_correct :
  forall prog (EXTW : prog_subset isprint_l_armv7 prog)
         (EXTB : prog_subset isprint_armv7 prog) s0 t xs
         (ENTRY : startof t xs = (Addr isprint_l_entry, s0))
         (MDL : models arm7typctx s0),
    satisfies_all prog (isprint_invs s0) isprint_exit (xs :: t).
Proof.
  intros. prove_ctype_tail isprint_l_armv7 isprint_l_entry isprint_entry isprint_correct.
Qed.

Theorem isspace_l_correct :
  forall prog (EXTW : prog_subset isspace_l_armv7 prog)
         (EXTB : prog_subset isspace_armv7 prog) s0 t xs
         (ENTRY : startof t xs = (Addr isspace_l_entry, s0))
         (MDL : models arm7typctx s0),
    satisfies_all prog (isspace_invs s0) isspace_exit (xs :: t).
Proof.
  intros. prove_ctype_tail isspace_l_armv7 isspace_l_entry isspace_entry isspace_correct.
Qed.

Theorem isupper_l_correct :
  forall prog (EXTW : prog_subset isupper_l_armv7 prog)
         (EXTB : prog_subset isupper_armv7 prog) s0 t xs
         (ENTRY : startof t xs = (Addr isupper_l_entry, s0))
         (MDL : models arm7typctx s0),
    satisfies_all prog (isupper_invs s0) isupper_exit (xs :: t).
Proof.
  intros. prove_ctype_tail isupper_l_armv7 isupper_l_entry isupper_entry isupper_correct.
Qed.

Theorem isxdigit_l_correct :
  forall prog (EXTW : prog_subset isxdigit_l_armv7 prog)
         (EXTB : prog_subset isxdigit_armv7 prog) s0 t xs
         (ENTRY : startof t xs = (Addr isxdigit_l_entry, s0))
         (MDL : models arm7typctx s0),
    satisfies_all prog (isxdigit_invs s0) isxdigit_exit (xs :: t).
Proof.
  intros. prove_ctype_tail isxdigit_l_armv7 isxdigit_l_entry isxdigit_entry isxdigit_correct.
Qed.

Theorem tolower_l_correct :
  forall prog (EXTW : prog_subset tolower_l_armv7 prog)
         (EXTB : prog_subset tolower_armv7 prog) s0 t xs
         (ENTRY : startof t xs = (Addr tolower_l_entry, s0))
         (MDL : models arm7typctx s0),
    satisfies_all prog (tolower_invs s0) tolower_exit (xs :: t).
Proof.
  intros. prove_ctype_tail tolower_l_armv7 tolower_l_entry tolower_entry tolower_correct.
Qed.

Theorem toupper_l_correct :
  forall prog (EXTW : prog_subset toupper_l_armv7 prog)
         (EXTB : prog_subset toupper_armv7 prog) s0 t xs
         (ENTRY : startof t xs = (Addr toupper_l_entry, s0))
         (MDL : models arm7typctx s0),
    satisfies_all prog (toupper_invs s0) toupper_exit (xs :: t).
Proof.
  intros. prove_ctype_tail toupper_l_armv7 toupper_l_entry toupper_entry toupper_correct.
Qed.
