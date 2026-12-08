(* sigandset -- intersection of two signal sets (GNU extension)

   SEMANTICS
   ---------
   sigandset(dest, left, right) stores the intersection of the first 64-bit words of
   left and right into the first word of dest (signals 1..64; the other 120
   bytes of sigset_t are not touched).  If any pointer is NULL it fails with
   errno = EINVAL.

   SPECIFICATION (man 3 sigsetops, Linux man-pages 5.10, Ubuntu 22.04)
   ------------------------------------------------------------------

     int sigandset(sigset_t *dest, const sigset_t *left, const sigset_t *right);

     sigandset() places the intersection of the sets left and right in dest.
     sigorset() places the union of the sets left and right in dest.

     sigandset() and sigorset() return 0 on success, and -1 on failure.

   REPAIR NOTES (glibc 2.35 -> 2.44)
   ---------------------------------
   Ported from ../claude/amd64_sigandset_proof.v (the glibc 2.35 proof of sigandset_amd64)
   by repair/port_proof.py.  Unchanged instructions: 18 of 18 (identical code).
   Mechanical change (addresses only): the code addresses in the invariant,
   exit and table matches and the entry point were moved to the 2.44 lift:
     0 -> 0x146820, 36 -> 0x146844, 59 -> 0x14685b
   Moved data / external addresses (from aligned instructions):
     0x319e10 -> 0x317de8
   Hand changes: none.

   PROVENANCE
   ----------
   Binary:  /usr/lib/x86_64-linux-gnu/libc.so.6, glibc 2.44-1ubuntu2 (Ubuntu 26.10)
            sha256 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
            symbol sigandset at Ghidra address 0x146820 (image base 0x100000)
   Lifter:  Ghidra 12.1 (headless, PyGhidra) with the x86 SLEIGH patch in
            lifter/sleigh, + the pcode2coq copy in lifter/pcode2coq (l35 IL style,
            which reproduces the IL of the 2.35 lifts), driven by lifter/lift.ps1;
            see sigandset_amd64.v (global addresses).
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = dest, RSI = left, RDX = right, FS_BASE = fs.
   Output:  All three nonzero: RAX = 0 and memory = m[dest := m[left] .&
            m[right]] (8-byte store).  Otherwise RAX = 0xffffffff (-1) and
            errno = EINVAL (22).  RSP is unchanged.
 *)

Require Import Picinae_amd64.
Require Import sigandset_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Require Import amd64_common.
Import ListNotations.
Open Scope N.

Theorem sigandset_nwc: forall s2 s1, sigandset_amd64 s1 = sigandset_amd64 s2.
Proof. reflexivity. Qed.

Theorem sigandset_welltyped: welltyped_prog x64typctx sigandset_amd64.
Proof. Picinae_typecheck. Qed.

Theorem sigandset_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates sigandset_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition errno_slot := 0x317de8.
Definition einval (m:memory) (fs:N) := m [Ⓓ fs ⊕ m Ⓠ[errno_slot] := 22].

Definition sigandset_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with 0x146844 | 0x14685b => true | _ => false end | _ => false end.

Definition sigandset_post (m:memory) (d l r fs rsp:N) (s:store) :=
  s R_RSP = rsp /\
  (d <> 0 -> l <> 0 -> r <> 0 -> s R_RAX = 0 /\ s V_MEM64 = m [Ⓠ d := m Ⓠ[l] .& m Ⓠ[r]]) /\
  (~ (d <> 0 /\ l <> 0 /\ r <> 0) -> s R_RAX = 0xffffffff /\ s V_MEM64 = einval m fs).

Definition sigandset_invs (m:memory) (d l r fs rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0x146820 => Some (s V_MEM64 = m /\ s R_RDI = d /\ s R_RSI = l /\ s R_RDX = r /\ s R_FS_BASE = fs /\ s R_RSP = rsp)
  | 0x146844 | 0x14685b => Some (sigandset_post m d l r fs rsp s)
  | _ => None
  end | _ => None end.

Theorem sigandset_correct:
  forall s t s' x' m d l r fs rsp
         (ENTRY: startof t (x',s') = (Addr 0x146820,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (D: s R_RDI = d) (L: s R_RSI = l) (R: s R_RDX = r)
         (FS: s R_FS_BASE = fs) (RSP: s R_RSP = rsp),
  satisfies_all sigandset_amd64 (sigandset_invs m d l r fs rsp) sigandset_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply sigandset_welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  destruct PRE as [MEM [D [L [R [FS RSP]]]]].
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
  all: split; intros.
  all: try (exfalso; lia).
  all: try (exfalso; match goal with H: ~ _ |- _ => apply H; split; [|split]; assumption end).
  all: try (split; [reflexivity | unfold einval, errno_slot; rewrite setmem_mod_l; reflexivity]).
  all: split; reflexivity.
Qed.
