(* __isalnum_l ... __wcscoll_l -- musl's internal-name aliases of the _l
   functions (musl x86_64, C)

   SEMANTICS
   ---------
   musl defines e.g. int __isalnum_l(int c, locale_t l) { ... } and
   weak_alias(__isalnum_l, isalnum_l): both names are exported at the same
   address, so they are the same lifted program and the same contract.
   Each theorem below restates the proved X_l_correct under the name
   __X_l_correct (addresses checked with readelf by tools/gen_aliases.py,
   which generated this file).

   SPECIFICATION
   -------------
   As for the X_l functions (ctype_l_proof.v, wctype_proof.v,
   case_l_proof.v, strcoll_l_proof.v, wcscoll_l_proof.v).

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            (Ghidra image base 0x100000; addresses as in the X_l proofs)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq (tools/ghidra-lifter) with
            --globalAddressing; see programs/X_l_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input/Output: exactly those of X_l (same address, same code).
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Require Import CoqEtTu.proofs.ctype_proof CoqEtTu.proofs.ispunct_proof CoqEtTu.proofs.strcasecmp_proof
               CoqEtTu.proofs.strcmp_proof CoqEtTu.proofs.strncasecmp_proof CoqEtTu.proofs.wcscmp_proof.
Require Import CoqEtTu.proofs.case_l_proof CoqEtTu.proofs.ctype_l_proof CoqEtTu.proofs.strcoll_l_proof CoqEtTu.proofs.wcscoll_l_proof CoqEtTu.proofs.wctype_proof.
Require Import CoqEtTu.programs.isalnum_amd64 CoqEtTu.programs.isalnum_l_amd64 CoqEtTu.programs.isalpha_amd64 CoqEtTu.programs.isalpha_l_amd64 CoqEtTu.programs.isblank_amd64 CoqEtTu.programs.isblank_l_amd64 CoqEtTu.programs.iscntrl_amd64 CoqEtTu.programs.iscntrl_l_amd64 CoqEtTu.programs.isdigit_amd64 CoqEtTu.programs.isdigit_l_amd64 CoqEtTu.programs.isgraph_amd64 CoqEtTu.programs.isgraph_l_amd64 CoqEtTu.programs.islower_amd64 CoqEtTu.programs.islower_l_amd64 CoqEtTu.programs.isprint_amd64 CoqEtTu.programs.isprint_l_amd64 CoqEtTu.programs.isspace_amd64 CoqEtTu.programs.isspace_l_amd64 CoqEtTu.programs.isupper_amd64 CoqEtTu.programs.isupper_l_amd64 CoqEtTu.programs.iswcntrl_amd64 CoqEtTu.programs.iswcntrl_l_amd64 CoqEtTu.programs.iswdigit_amd64 CoqEtTu.programs.iswdigit_l_amd64 CoqEtTu.programs.iswxdigit_amd64 CoqEtTu.programs.iswxdigit_l_amd64 CoqEtTu.programs.isxdigit_amd64 CoqEtTu.programs.isxdigit_l_amd64 CoqEtTu.programs.strcasecmp_amd64 CoqEtTu.programs.strcasecmp_l_amd64 CoqEtTu.programs.strcmp_amd64 CoqEtTu.programs.strcoll_l_amd64 CoqEtTu.programs.strncasecmp_amd64 CoqEtTu.programs.strncasecmp_l_amd64 CoqEtTu.programs.tolower_amd64 CoqEtTu.programs.tolower_l_amd64 CoqEtTu.programs.toupper_amd64 CoqEtTu.programs.toupper_l_amd64 CoqEtTu.programs.wcscmp_amd64 CoqEtTu.programs.wcscoll_l_amd64.

(* __isalnum_l = isalnum_l at 0x415a9 *)
Theorem __isalnum_l_correct:
  forall prog s t s' x' c
         (SUB: prog_subset isalnum_l_amd64 prog) (SUBF: prog_subset isalnum_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x1415a9, s))
         (MDL: models x64typctx s) (C: s R_RDI = c),
  satisfies_all prog (isalnum_l_invs s c) isalnum_exit ((x',s')::t).
Proof. exact isalnum_l_correct. Qed.

(* __isalpha_l = isalpha_l at 0x415bd *)
Theorem __isalpha_l_correct:
  forall prog s t s' x' c
         (SUB: prog_subset isalpha_l_amd64 prog) (SUBF: prog_subset isalpha_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x1415bd, s))
         (MDL: models x64typctx s) (C: s R_RDI = c),
  satisfies_all prog (isalpha_l_invs s c) isalpha_exit ((x',s')::t).
Proof. exact isalpha_l_correct. Qed.

(* __isblank_l = isblank_l at 0x415dd *)
Theorem __isblank_l_correct:
  forall prog s t s' x' c
         (SUB: prog_subset isblank_l_amd64 prog) (SUBF: prog_subset isblank_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x1415dd, s))
         (MDL: models x64typctx s) (C: s R_RDI = c),
  satisfies_all prog (isblank_l_invs s c) isblank_exit ((x',s')::t).
Proof. exact isblank_l_correct. Qed.

(* __iscntrl_l = iscntrl_l at 0x415f4 *)
Theorem __iscntrl_l_correct:
  forall prog s t s' x' c
         (SUB: prog_subset iscntrl_l_amd64 prog) (SUBF: prog_subset iscntrl_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x1415f4, s))
         (MDL: models x64typctx s) (C: s R_RDI = c),
  satisfies_all prog (iscntrl_l_invs s c) iscntrl_exit ((x',s')::t).
Proof. exact iscntrl_l_correct. Qed.

(* __isdigit_l = isdigit_l at 0x41605 *)
Theorem __isdigit_l_correct:
  forall prog s t s' x' c
         (SUB: prog_subset isdigit_l_amd64 prog) (SUBF: prog_subset isdigit_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x141605, s))
         (MDL: models x64typctx s) (C: s R_RDI = c),
  satisfies_all prog (isdigit_l_invs s c) isdigit_exit ((x',s')::t).
Proof. exact isdigit_l_correct. Qed.

(* __isgraph_l = isgraph_l at 0x41616 *)
Theorem __isgraph_l_correct:
  forall prog s t s' x' c
         (SUB: prog_subset isgraph_l_amd64 prog) (SUBF: prog_subset isgraph_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x141616, s))
         (MDL: models x64typctx s) (C: s R_RDI = c),
  satisfies_all prog (isgraph_l_invs s c) isgraph_exit ((x',s')::t).
Proof. exact isgraph_l_correct. Qed.

(* __islower_l = islower_l at 0x41627 *)
Theorem __islower_l_correct:
  forall prog s t s' x' c
         (SUB: prog_subset islower_l_amd64 prog) (SUBF: prog_subset islower_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x141627, s))
         (MDL: models x64typctx s) (C: s R_RDI = c),
  satisfies_all prog (islower_l_invs s c) islower_exit ((x',s')::t).
Proof. exact islower_l_correct. Qed.

(* __isprint_l = isprint_l at 0x41638 *)
Theorem __isprint_l_correct:
  forall prog s t s' x' c
         (SUB: prog_subset isprint_l_amd64 prog) (SUBF: prog_subset isprint_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x141638, s))
         (MDL: models x64typctx s) (C: s R_RDI = c),
  satisfies_all prog (isprint_l_invs s c) isprint_exit ((x',s')::t).
Proof. exact isprint_l_correct. Qed.

(* __isspace_l = isspace_l at 0x41678 *)
Theorem __isspace_l_correct:
  forall prog s t s' x' c
         (SUB: prog_subset isspace_l_amd64 prog) (SUBF: prog_subset isspace_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x141678, s))
         (MDL: models x64typctx s) (C: s R_RDI = c),
  satisfies_all prog (isspace_l_invs s c) isspace_exit ((x',s')::t).
Proof. exact isspace_l_correct. Qed.

(* __isupper_l = isupper_l at 0x41689 *)
Theorem __isupper_l_correct:
  forall prog s t s' x' c
         (SUB: prog_subset isupper_l_amd64 prog) (SUBF: prog_subset isupper_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x141689, s))
         (MDL: models x64typctx s) (C: s R_RDI = c),
  satisfies_all prog (isupper_l_invs s c) isupper_exit ((x',s')::t).
Proof. exact isupper_l_correct. Qed.

(* __isxdigit_l = isxdigit_l at 0x41919 *)
Theorem __isxdigit_l_correct:
  forall prog s t s' x' c
         (SUB: prog_subset isxdigit_l_amd64 prog) (SUBF: prog_subset isxdigit_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x141919, s))
         (MDL: models x64typctx s) (C: s R_RDI = c),
  satisfies_all prog (isxdigit_l_invs s c) isxdigit_exit ((x',s')::t).
Proof. exact isxdigit_l_correct. Qed.

(* __tolower_l = tolower_l at 0x41933 *)
Theorem __tolower_l_correct:
  forall prog s t s' x' c
         (SUB: prog_subset tolower_l_amd64 prog) (SUBF: prog_subset tolower_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x141933, s))
         (MDL: models x64typctx s) (C: s R_RDI = c),
  satisfies_all prog (tolower_l_invs s c) tolower_exit ((x',s')::t).
Proof. exact tolower_l_correct. Qed.

(* __toupper_l = toupper_l at 0x41947 *)
Theorem __toupper_l_correct:
  forall prog s t s' x' c
         (SUB: prog_subset toupper_l_amd64 prog) (SUBF: prog_subset toupper_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x141947, s))
         (MDL: models x64typctx s) (C: s R_RDI = c),
  satisfies_all prog (toupper_l_invs s c) toupper_exit ((x',s')::t).
Proof. exact toupper_l_correct. Qed.

(* __iswcntrl_l = iswcntrl_l at 0x4173a *)
Theorem __iswcntrl_l_correct:
  forall prog s t s' x' c
         (SUB: prog_subset iswcntrl_l_amd64 prog) (SUBF: prog_subset iswcntrl_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x14173a, s))
         (MDL: models x64typctx s) (C: s R_RDI = c),
  satisfies_all prog (iswcntrl_l_invs s c) iswcntrl_exit ((x',s')::t).
Proof. exact iswcntrl_l_correct. Qed.

(* __iswdigit_l = iswdigit_l at 0x417b1 *)
Theorem __iswdigit_l_correct:
  forall prog s t s' x' c
         (SUB: prog_subset iswdigit_l_amd64 prog) (SUBF: prog_subset iswdigit_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x1417b1, s))
         (MDL: models x64typctx s) (C: s R_RDI = c),
  satisfies_all prog (iswdigit_l_invs s c) iswdigit_exit ((x',s')::t).
Proof. exact iswdigit_l_correct. Qed.

(* __iswxdigit_l = iswxdigit_l at 0x418f8 *)
Theorem __iswxdigit_l_correct:
  forall prog s t s' x' c
         (SUB: prog_subset iswxdigit_l_amd64 prog) (SUBF: prog_subset iswxdigit_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x1418f8, s))
         (MDL: models x64typctx s) (C: s R_RDI = c),
  satisfies_all prog (iswxdigit_l_invs s c) iswxdigit_exit ((x',s')::t).
Proof. exact iswxdigit_l_correct. Qed.

(* __strcasecmp_l = strcasecmp_l at 0x65944 *)
Theorem __strcasecmp_l_correct:
  forall prog s t s' x' m l r
         (SUB: prog_subset strcasecmp_l_amd64 prog) (SUBF: prog_subset strcasecmp_amd64 prog) (TOLOWER: prog_subset tolower_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x165944, s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (L: s R_RDI = l) (R: s R_RSI = r)
         (OK: casecmp_ok m l r (s R_RSP)),
  satisfies_all prog (strcasecmp_l_invs s m l r) strcasecmp_exit ((x',s')::t).
Proof. exact strcasecmp_l_correct. Qed.

(* __strncasecmp_l = strncasecmp_l at 0x65b34 *)
Theorem __strncasecmp_l_correct:
  forall prog s t s' x' m l r n
         (SUB: prog_subset strncasecmp_l_amd64 prog) (SUBF: prog_subset strncasecmp_amd64 prog) (TOLOWER: prog_subset tolower_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x165b34, s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (L: s R_RDI = l) (R: s R_RSI = r) (Nn: s R_RDX = n)
         (OK: ncase_ok l r n (s R_RSP)),
  satisfies_all prog (strncasecmp_l_invs s m l r n) strncasecmp_exit ((x',s')::t).
Proof. exact strncasecmp_l_correct. Qed.

(* __strcoll_l = strcoll_l at 0x461b2 *)
Theorem __strcoll_l_correct:
  forall prog s t s' x' m l r
         (STRCOLL_L: prog_subset strcoll_l_amd64 prog) (STRCMP: prog_subset strcmp_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x1461b2, s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (L: s R_RDI = l) (R: s R_RSI = r),
  satisfies_all prog (strcoll_l_invs s m l r) strcoll_l_exit ((x',s')::t).
Proof. exact strcoll_l_correct. Qed.

(* __wcscoll_l = wcscoll_l at 0x4642d *)
Theorem __wcscoll_l_correct:
  forall prog s t s' x' m l r
         (WCSCOLL_L: prog_subset wcscoll_l_amd64 prog) (WCSCMP: prog_subset wcscmp_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x14642d, s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (L: s R_RDI = l) (R: s R_RSI = r),
  satisfies_all prog (wcscoll_l_invs s m l r) wcscoll_l_exit ((x',s')::t).
Proof. exact wcscoll_l_correct. Qed.
