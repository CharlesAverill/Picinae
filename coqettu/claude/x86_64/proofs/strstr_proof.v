(* strstr -- locate a substring (musl x86_64, C), composed with strchr (and through it strchrnul
   and strlen) and, for needles of 5+ bytes, musl's two-way search (with memcmp and memchr)

   SEMANTICS
   ---------
   musl src/string/strstr.c:

       char *strstr(const char *h, const char *n)
       {
           if (!n[0]) return (char * )h;
           h = strchr(h, *n);
           if (!h || !n[1]) return (char * )h;
           if (!h[1]) return 0;
           if (!n[2]) return twobyte_strstr((void * )h, (void * )n);
           if (!h[2]) return 0;
           if (!n[3]) return threebyte_strstr((void * )h, (void * )n);
           if (!h[3]) return 0;
           if (!n[4]) return fourbyte_strstr((void * )h, (void * )n);
           return twoway_strstr((void * )h, (void * )n);
       }

   The 2-, 3- and 4-byte searches are inlined: a 16/24/32-bit window of the
   last haystack bytes (built with ROL and BSWAP) is compared with the
   needle's (strstr_wrap.v; window arithmetic in strstr_win.v).  strchr's
   contract (strchr_proof.v) is used through call_leaf_ni (strstr_call.v),
   and twoway_strstr's (twoway_proof.v) through tail_leaf_ni (strstr_tail.v).

   SPECIFICATION (man 3 strstr, Linux man-pages 6.9.1)
   ---------------------------------------------------
     The strstr() function finds the first occurrence of the substring
     needle in the string haystack.  The terminating null bytes ('\0') are
     not compared.
     RETURN VALUE: These functions return a pointer to the beginning of the
     located substring, or NULL if the substring is not found.
     (C11 7.24.5.7: if needle points to a string with zero length, the
     function returns haystack.)

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            strstr at 0x349a0, strchr at 0x659b5, twoway_strstr at 0x245c0,
            memcmp at 0x34480, memchr at 0x23940 (Ghidra image base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq with Claude's private overlay
            tools/lifter/pcode2coq_private.py; programs/strstr_amd64.v
            (check_lift: 95 of 95 instructions) and programs/twoway_strstr_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = h, RSI = n; RSP = rsp; DF = 0; m = memory.  Precondition
            (ss_ok): h is a string of length Lh and n one of length Ln;
            Lh + (Ln | 63) < 2^62; the bytes h[0 .. Lh + (Ln|63)] and
            n[0 .. Ln] lie outside the 0x888 bytes below rsp; and no byte of
            the haystack string is at address 0 (h + j <> 0 mod 2^64 for
            j <= Lh; strchr and memchr signal "not found" with NULL).
   Output:  At a RET (strstr's 0x1349ae or 0x134b02, or twoway_strstr's
            0x124645): RAX = h + a for the least a with a + Ln <= Lh and
            h[a .. a+Ln) = n[0 .. Ln) (so h itself for an empty needle), or
            NULL if there is no such a (tw_result); no byte outside the 0x888
            bytes below rsp has changed; RSP = rsp; RBX, RBP, R12-R15 are
            unchanged.
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.strstr_amd64 CoqEtTu.programs.strchr_amd64 CoqEtTu.programs.strchrnul_amd64
               CoqEtTu.programs.strlen_amd64 CoqEtTu.programs.twoway_strstr_amd64
               CoqEtTu.programs.memcmp_amd64 CoqEtTu.programs.memchr_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_compose CoqEtTu.lib.x64_callback.
Require Import CoqEtTu.proofs.strlen_proof CoqEtTu.proofs.strchrnul_proof CoqEtTu.proofs.strchr_proof
               CoqEtTu.proofs.twoway_inv CoqEtTu.proofs.strstr_inv CoqEtTu.proofs.strstr_win
               CoqEtTu.proofs.strstr_wrap CoqEtTu.proofs.strstr_call CoqEtTu.proofs.strstr_tail.
Open Scope N.

Lemma ss_precond: forall s0 m h n Lh Ln a st t,
  get_precondition strstr_code (ss_invs s0 m h n Lh Ln) ss_exit a st t =
  get_precondition strstr_amd64 (ss_invs s0 m h n Lh Ln) ss_exit a st t.
Proof.
  intros. unfold get_precondition. destruct (ss_exit _) eqn:XT; [reflexivity|].
  unfold strstr_code, updateall2 at 1, updateall.
  destruct (updateall2 strchr_program twoway_code st a) eqn:OT; [|reflexivity].
  destruct (strstr_amd64 st a) eqn:SS; [reflexivity|].
  unfold ss_invs.
  repeat first
  [ reflexivity | discriminate XT | (vm_compute in SS; discriminate SS)
  | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
Qed.

Theorem strstr_correct:
  forall prog s0 t s' x' m h n Lh Ln
         (SS: prog_subset strstr_amd64 prog) (STRCHR: prog_subset strchr_amd64 prog)
         (STRCHRNUL: prog_subset strchrnul_amd64 prog) (STRLEN: prog_subset strlen_amd64 prog)
         (TW: prog_subset twoway_strstr_amd64 prog) (MEMCMP: prog_subset memcmp_amd64 prog)
         (MEMCHR: prog_subset memchr_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x1349a0, s0))
         (MDL: models x64typctx s0)
         (MEM: s0 V_MEM64 = m) (H: s0 R_RDI = h) (N: s0 R_RSI = n) (OK: ss_ok m h n Lh Ln (s0 R_RSP))
         (HZ: forall j, j <= Lh -> h ⊕ j <> 0),
  satisfies_all prog (ss_invs s0 m h n Lh Ln) ss_exit ((x',s')::t).
Proof.
  intros prog s0 t s' x' m h n Lh Ln SS STRCHR STRCHRNUL STRLEN TW MEMCMP MEMCHR ENTRY MDL MEM H N OK HZ.
  assert (RB: s0 R_RSP < 2^64) by (apply (MDL R_RSP 64); reflexivity).
  set (p := strstr_code).
  eapply satisfies_all_pmono with (p1:=p).
  { unfold p, strstr_code, strchr_program, strchrnul_program, twoway_code. repeat apply updateall2_lub; assumption. }
  { intros a s1 t1 EXIT NOCODE. unfold ss_invs.
    repeat first
    [ reflexivity | discriminate EXIT | (vm_compute in NOCODE; discriminate NOCODE)
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ]. }
  intros [x1 s1] t1 START.
  assert (START2: startof t1 (x1,s1) = (Addr 0x1349a0, s0)) by (etransitivity; [exact START | exact ENTRY]).
  clear START. rename START2 into START.
  apply prove_invs.
  simpl. rewrite START. x64_step.
  do 4 (split; [first [assumption | reflexivity]|]). split. apply callee_saved_eq_refl. exact OK.
  intros.
  erewrite startof_prefix in START; try eassumption.
  eapply models_at_invariant; try eassumption. apply ss_code_welltyped. intro MDL1.
  clear - PRE MDL1 RB HZ.
  unfold p in PRE. rewrite ss_precond in PRE.
  destruct_inv 64 PRE.
  all: first [ apply ss_entry | apply ss_call | apply ss_l2 | apply ss_l3 | apply ss_l4 | apply ss_tail ]; assumption.
Qed.

Print Assumptions strstr_correct.
