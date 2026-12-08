(* sigaddset -- add a signal to a signal set

   SEMANTICS
   ---------
   sigaddset(set, signum) sets bit sig-1 of the first word of sigset_t (signal n is bit n-1; see
   amd64_sigemptyset_proof.v).  It fails with errno = EINVAL when signum is
   outside 1..64, when set is NULL, and also when signum is 32 or 33: glibc
   reserves those two real-time signals for its threading library (SIGCANCEL
   and SIGSETXID) and refuses to let applications add or remove them.  The
   man page does not mention this; it only says EINVAL means "sig is not a
   valid signal".

   SPECIFICATION (man 3 sigsetops, Linux man-pages 5.10, Ubuntu 22.04)
   ------------------------------------------------------------------

     int sigaddset(sigset_t *set, int signum);

     sigaddset() and sigdelset() add and delete respectively signal signum from set.

     sigemptyset(), sigfillset(), sigaddset(), and sigdelset() return 0 on
     success and -1 on error.

     EINVAL sig is not a valid signal.

   REPAIR NOTES (glibc 2.35 -> 2.44)
   ---------------------------------
   Ported from ../claude/amd64_sigaddset_proof.v (the glibc 2.35 proof of sigaddset_amd64)
   by repair/port_proof.py.  Unchanged instructions: 18 of 18 (identical code).
   Mechanical change (addresses only): the code addresses in the invariant,
   exit and table matches and the entry point were moved to the 2.44 lift:
     0 -> 0x146640, 38 -> 0x146666, 67 -> 0x146683
   Moved data / external addresses (from aligned instructions):
     0x319e10 -> 0x317de8
   Hand changes: none.

   PROVENANCE
   ----------
   Binary:  /usr/lib/x86_64-linux-gnu/libc.so.6, glibc 2.44-1ubuntu2 (Ubuntu 26.10)
            sha256 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
            symbol sigaddset at Ghidra address 0x146640 (image base 0x100000)
   Lifter:  Ghidra 12.1 (headless, PyGhidra) with the x86 SLEIGH patch in
            lifter/sleigh, + the pcode2coq copy in lifter/pcode2coq (l35 IL style,
            which reproduces the IL of the 2.35 lifts), driven by lifter/lift.ps1;
            see sigaddset_amd64.v (global addresses).
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = set, ESI = signum (n = RSI mod 2^32), FS_BASE = fs.
   Output:  If 1 <= n <= 64, n <> 32, n <> 33 and set <> NULL: RAX = 0 and
            the first word of the set becomes N.setbit word (n-1).
            Otherwise: RAX = 0xffffffff (-1) and errno = EINVAL (22).
            RSP is unchanged; no other memory changes.
 *)

Require Import Picinae_amd64.
Require Import sigaddset_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Require Import amd64_common.
Import ListNotations.
Open Scope N.

Theorem sigaddset_nwc: forall s2 s1, sigaddset_amd64 s1 = sigaddset_amd64 s2.
Proof. reflexivity. Qed.

Theorem sigaddset_welltyped: welltyped_prog x64typctx sigaddset_amd64.
Proof. Picinae_typecheck. Qed.

Theorem sigaddset_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates sigaddset_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition errno_slot := 0x317de8.
Definition einval (m:memory) (fs:N) := m [Ⓓ fs ⊕ m Ⓠ[errno_slot] := 22].

Definition sigaddset_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with 0x146666 | 0x146683 => true | _ => false end | _ => false end.

Definition sig_ok (n:N) := 1 <= n <= 64 /\ n <> 32 /\ n <> 33.

Definition sigaddset_post (m:memory) (set n fs rsp:N) (s:store) :=
  s R_RSP = rsp /\
  (sig_ok n -> set <> 0 -> s R_RAX = 0 /\ s V_MEM64 = m [Ⓠ set := N.setbit (m Ⓠ[set]) (n - 1)]) /\
  (~ (sig_ok n /\ set <> 0) -> s R_RAX = 0xffffffff /\ s V_MEM64 = einval m fs).

Definition sigaddset_invs (m:memory) (set n fs rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0x146640 => Some (s V_MEM64 = m /\ s R_RDI = set /\ s R_RSI mod 2^32 = n /\ s R_FS_BASE = fs /\ s R_RSP = rsp)
  | 0x146666 | 0x146683 => Some (sigaddset_post m set n fs rsp s)
  | _ => None
  end | _ => None end.

Theorem sigaddset_correct:
  forall s t s' x' m set n fs rsp
         (ENTRY: startof t (x',s') = (Addr 0x146640,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (SET: s R_RDI = set) (SIG: s R_RSI mod 2^32 = n)
         (FS: s R_FS_BASE = fs) (RSP: s R_RSP = rsp),
  satisfies_all sigaddset_amd64 (sigaddset_invs m set n fs rsp) sigaddset_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply sigaddset_welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  destruct PRE as [MEM [SET [SIG [FS RSP]]]].
  repeat x64_step.
  all: repeat match goal with
       | H: (_ <? _) = true |- _ => apply N.ltb_lt in H
       | H: (_ <? _) = false |- _ => apply N.ltb_ge in H
       | H: (_ =? _) = true |- _ => apply N.eqb_eq in H
       | H: (_ =? _) = false |- _ => apply N.eqb_neq in H
       end.
  all: repeat match goal with H: context [if ?a <? ?b then _ else _] |- _ => destruct (N.ltb_spec a b)
                            | H: context [if ?a =? ?b then _ else _] |- _ => destruct (N.eqb_spec a b) end.
  all: repeat match goal with H: context [N.lor] |- _ => progress cbn [N.lor N.lxor] in H
                            | H: context [N.lxor] |- _ => progress cbn [N.lor N.lxor] in H end.
  all: try discriminate.
  all: split; [assumption|].
  all: unfold sig_ok, msub in *; change (2^6) with 64 in *; change (2^8) with 256 in *;
       change (2^32) with 4294967296 in *.
  all: split; intros.
  all: try (exfalso; lia).
  all: try (exfalso; match goal with H: ~ _ |- _ => apply H; split; [lia | assumption] end).
  all: try (split; [reflexivity | unfold einval, errno_slot; rewrite setmem_mod_l; reflexivity]).
  all: assert (K: (s1 R_RSI + (64 - 1 mod 64)) mod 64 = n - 1) by lia.
  all: rewrite K; split; reflexivity.
Qed.
