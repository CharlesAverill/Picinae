(* sigemptyset sigfillset sigismember sigorset sigandset sigisemptyset
   mbsinit getpagesize issetugid -- small leaf functions (musl x86_64, C)

   SEMANTICS
   ---------
   musl (src/signal/*.c, src/multibyte/mbsinit.c, src/legacy/getpagesize.c,
   src/misc/issetugid.c); on x86_64 sigset_t is 128 bytes but only the first
   64-bit word holds signals 1..64 (_NSIG = 65):

       int sigemptyset(sigset_t *set) { set->__bits[0] = 0; ...; return 0; }
       int sigfillset(sigset_t *set)  { set->__bits[0] = 0xfffffffc7fffffffUL; ...; return 0; }
           (all signals except 32, 33, 34, which musl reserves internally)
       int sigismember(const sigset_t *set, int sig)
       { unsigned s = sig-1; if (s >= _NSIG-1) return 0;
         return !!(set->__bits[s/8/sizeof *set->__bits] & 1UL<<(s&8*sizeof *set->__bits - 1)); }
       int sigorset(sigset_t *dest, const sigset_t *left, const sigset_t *right)
       { dest = left | right word-wise; return 0; }      (sigandset likewise with &)
       int sigisemptyset(const sigset_t *set) { return set->__bits[0] == 0; ... }
       int mbsinit(const mbstate_t *st) { return !st || !*(unsigned * )st; }
       int getpagesize(void) { return PAGE_SIZE; }             (4096 on x86_64)
       int issetugid(void) { return libc.secure; }             (char at 0x1a4882)

   (With _NSIG = 65 the compiled code touches only the first word.)

   SPECIFICATION (man 3 sigsetops, mbsinit, getpagesize, issetugid,
   Linux man-pages 6.9.1, paraphrased)
   -----------------------------------------------------------------
     sigemptyset/sigfillset initialize a signal set to empty/full;
     sigismember tests whether signum is a member (0 for an invalid number
     here); sigorset/sigandset put the union/intersection in dest and return
     0; sigisemptyset returns 1 if the set contains no signals.  mbsinit
     returns nonzero if *ps is an initial state (or ps is NULL).
     getpagesize returns the page size.  issetugid returns whether the
     process is running set-user/group-ID (musl: its secure-mode flag).

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            (addresses: each theorem's entry; Ghidra image base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq (tools/ghidra-lifter) with
            --globalAddressing; see programs/<f>_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI, RSI, RDX = the arguments x, y, z; m = memory.  No
            precondition.
   Output:  At the RET: RAX = fr m x y z and memory = fm m x y z (stated per
            theorem); RSP and RBX, RBP, R12-R15 unchanged.
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.sigemptyset_amd64 CoqEtTu.programs.sigfillset_amd64
               CoqEtTu.programs.sigorset_amd64
               CoqEtTu.programs.sigandset_amd64 CoqEtTu.programs.sigisemptyset_amd64
               CoqEtTu.programs.mbsinit_amd64 CoqEtTu.programs.getpagesize_amd64
               CoqEtTu.programs.issetugid_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia Bool.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.proofs.divs_proof.
Open Scope N.

Definition l3_exit (r1 r2:N) (t:trace) :=
  match t with (Addr a,_)::_ => (a =? r1) || (a =? r2) | _ => false end.

Definition l3_invs (e r1 r2:N) (fr:memory -> N -> N -> N -> N) (fm:memory -> N -> N -> N -> memory)
           (s0:store) (m x y z:N) (t:trace) :=
  match t with (Addr a,s)::_ =>
    if a =? e then Some (s V_MEM64 = m /\ s R_RDI = x /\ s R_RSI = y /\ s R_RDX = z /\
                         s R_RSP = s0 R_RSP /\ callee_saved_eq s0 s)
    else if (a =? r1) || (a =? r2) then
      Some (s R_RAX = fr m x y z /\ s V_MEM64 = fm m x y z /\ s R_RSP = s0 R_RSP /\ callee_saved_eq s0 s)
    else None
  | _ => None end.

Ltac l3_tac wt :=
  intros prog s0 t s' x' m x y z P ENTRY MDL MEM X Y Z;
  eapply satisfies_all_pmono; [exact P| |];
  [ intros a s1 t1 EXIT NOCODE; unfold l3_invs, l3_exit in *;
    repeat match goal with |- context [a =? ?e] => destruct (N.eqb_spec a e) as [->|_] end;
    first [discriminate NOCODE | discriminate EXIT | reflexivity]
  | ];
  intros [x1 s1] t1 START; rewrite ENTRY in START;
  apply prove_invs;
  [ simpl; rewrite START; x64_step; conj_tac; apply callee_saved_eq_refl
  | intros tt1 aa1 ss1 tt2 UT SPL PRE;
    erewrite startof_prefix in START; try eassumption;
    eapply models_at_invariant; try eassumption; [exact wt|]; intro MDL1;
    destruct_inv 64 PRE;
    destruct PRE as [MEM' [X' [Y' [Z' [RSP CS]]]]];
    repeat x64_step ].

Theorem sigemptyset_correct:
  forall prog s t s' x' m x y z (P: prog_subset sigemptyset_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x15f402, s)) (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (X: s R_RDI = x) (Y: s R_RSI = y) (Z: s R_RDX = z),
  satisfies_all prog (l3_invs 0x15f402 0x15f40b 0x15f40b (fun _ _ _ _ => 0) (fun m x _ _ => m [Ⓠx := 0]) s m x y z)
                (l3_exit 0x15f40b 0x15f40b) ((x',s')::t).
Proof. l3_tac sigemptyset_amd64.welltyped. all: conj_tac. Qed.

Theorem sigfillset_correct:
  forall prog s t s' x' m x y z (P: prog_subset sigfillset_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x15f40c, s)) (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (X: s R_RDI = x) (Y: s R_RSI = y) (Z: s R_RDX = z),
  satisfies_all prog (l3_invs 0x15f40c 0x15f41b 0x15f41b (fun _ _ _ _ => 0)
                        (fun m x _ _ => m [Ⓠx := 0xfffffffc7fffffff]) s m x y z)
                (l3_exit 0x15f41b 0x15f41b) ((x',s')::t).
Proof. l3_tac sigfillset_amd64.welltyped. all: conj_tac. Qed.

Theorem sigorset_correct:
  forall prog s t s' x' m x y z (P: prog_subset sigorset_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x15f56c, s)) (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (X: s R_RDI = x) (Y: s R_RSI = y) (Z: s R_RDX = z),
  satisfies_all prog (l3_invs 0x15f56c 0x15f577 0x15f577 (fun _ _ _ _ => 0)
                        (fun m x y z => m [Ⓠx := m Ⓠ[y] .| m Ⓠ[z]]) s m x y z)
                (l3_exit 0x15f577 0x15f577) ((x',s')::t).
Proof. l3_tac sigorset_amd64.welltyped. all: conj_tac. Qed.

Theorem sigandset_correct:
  forall prog s t s' x' m x y z (P: prog_subset sigandset_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x15f3bd, s)) (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (X: s R_RDI = x) (Y: s R_RSI = y) (Z: s R_RDX = z),
  satisfies_all prog (l3_invs 0x15f3bd 0x15f3c8 0x15f3c8 (fun _ _ _ _ => 0)
                        (fun m x y z => m [Ⓠx := m Ⓠ[y] .& m Ⓠ[z]]) s m x y z)
                (l3_exit 0x15f3c8 0x15f3c8) ((x',s')::t).
Proof. l3_tac sigandset_amd64.welltyped. all: conj_tac. Qed.

Theorem sigisemptyset_correct:
  forall prog s t s' x' m x y z (P: prog_subset sigisemptyset_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x15f4ed, s)) (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (X: s R_RDI = x) (Y: s R_RSI = y) (Z: s R_RDX = z),
  satisfies_all prog (l3_invs 0x15f4ed 0x15f4f6 0x15f4f6 (fun m x _ _ => N.b2n (m Ⓠ[x] =? 0))
                        (fun m _ _ _ => m) s m x y z)
                (l3_exit 0x15f4f6 0x15f4f6) ((x',s')::t).
Proof. l3_tac sigisemptyset_amd64.welltyped. all: split; [destruct (_ =? _); reflexivity | conj_tac]. Qed.

Theorem mbsinit_correct:
  forall prog s t s' x' m x y z (P: prog_subset mbsinit_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x1581d9, s)) (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (X: s R_RDI = x) (Y: s R_RSI = y) (Z: s R_RDX = z),
  satisfies_all prog (l3_invs 0x1581d9 0x1581ec 0x1581ec
                        (fun m x _ _ => if x =? 0 then 1 else N.b2n (m Ⓓ[x] =? 0))
                        (fun m _ _ _ => m) s m x y z)
                (l3_exit 0x1581ec 0x1581ec) ((x',s')::t).
Proof.
  l3_tac mbsinit_amd64.welltyped.
  all: repeat match goal with BC: (?a =? 0) = _ |- context [?a =? 0] => rewrite BC end.
  all: split; [cbv beta iota; first [reflexivity | (destruct (_ =? _); reflexivity)] |
               split; [first [exact MEM' | sreflexivity] | conj_tac]].
Qed.

Theorem getpagesize_correct:
  forall prog s t s' x' m x y z (P: prog_subset getpagesize_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x143994, s)) (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (X: s R_RDI = x) (Y: s R_RSI = y) (Z: s R_RDX = z),
  satisfies_all prog (l3_invs 0x143994 0x143999 0x143999 (fun _ _ _ _ => 4096) (fun m _ _ _ => m) s m x y z)
                (l3_exit 0x143999 0x143999) ((x',s')::t).
Proof. l3_tac getpagesize_amd64.welltyped. all: conj_tac. Qed.

Theorem issetugid_correct:
  forall prog s t s' x' m x y z (P: prog_subset issetugid_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x156a1f, s)) (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (X: s R_RDI = x) (Y: s R_RSI = y) (Z: s R_RDX = z),
  satisfies_all prog (l3_invs 0x156a1f 0x156a26 0x156a26 (fun m _ _ _ => scast 8 32 (m Ⓑ[0x1a4882]))
                        (fun m _ _ _ => m) s m x y z)
                (l3_exit 0x156a26 0x156a26) ((x',s')::t).
Proof. l3_tac issetugid_amd64.welltyped. all: split; [unfold scast; exact (ofZ_hi_lo 32 _) | conj_tac]. Qed.
