(* cfsetospeed -- set the output baud rate in a termios structure

   SEMANTICS
   ---------
   cfsetospeed(t, speed) (Ghidra symbol cfsetospeed_compat in 2.44)
   checks that speed is a baud-rate code (no bits outside CBAUD = 0x100f),
   looks up the code's rate in bits/s in glibc's table, stores that rate in
   t->c_ospeed (offset 56) and the code in the CBAUD bits of t->c_cflag
   (offset 8): c_cflag = (c_cflag & ~CBAUD) | speed.  A code with bits
   outside CBAUD, or BOTHER (0x1000, whose table entry is -1), sets
   errno = EINVAL and returns -1 without touching t.
   (glibc 2.35 stored the code itself in c_ospeed and accepted BOTHER.)

   SPECIFICATION (man 3 termios, Linux man-pages 5.10, Ubuntu 22.04)
   -----------------------------------------------------------------

     int cfsetospeed(struct termios *termios_p, speed_t speed);

     cfsetospeed() sets the output baud rate stored in the termios structure
     pointed to by termios_p to speed, which must be one of these constants:
     B0, B50, B75, ..., B38400, B57600, B115200, ..., B4000000.

     cfsetispeed() and cfsetospeed() return 0 if successful and -1 on error.

   REPAIR NOTES (glibc 2.35 -> 2.44)
   ---------------------------------
   Ported from ../claude/amd64_cfsetospeed_proof.v (the glibc 2.35 proof of cfsetospeed_amd64)
   by repair/port_proof.py.  Unchanged instructions: 13 of 17.
   Mechanical change (addresses only): the code addresses in the invariant,
   exit and table matches and the entry point were moved to the 2.44 lift:
     0 -> 0x29b960, 41 -> 0x29b99c, 61 -> 0x29b9b3
   Moved data / external addresses (from aligned instructions):
     0x319e10 -> 0x317de8
   Hand changes: full rewrite of the spec and proof script; the 2.44 code
     differs (13 of 17 old instructions survive only in the error path).
     The 2.44 code: if speed & ~CBAUD (0xffffeff0) <> 0, EINVAL; else
     look the code up in a 32-entry int table at 0x2dde00, index
     (speed >> 12) << 4 | (speed & 15); entry -1 (BOTHER, 0x1000) -> EINVAL;
     else store the entry (the rate in bits/s) and update c_cflag.  The
     table bytes were read from the lifted binary (Ghidra project).
     * cfsetospeed_post: speed_ok n is replaced by code_ok n plus "table
       entry <> -1", and c_ospeed gets the table entry instead of n.
     * proof script rewritten for the three paths (BOTHER, valid, invalid),
       with new helper lemmas in amd64_termios.v (baud_load, inc_wrap,
       mod16_32) and the table lemma baud_slot_table.
     * amd64_termios.v: errno_slot moved 0x319e10 -> 0x317de8 (2.44 GOT).
     * SEMANTICS and INPUT/OUTPUT text rewritten.

   PROVENANCE
   ----------
   Binary:  /usr/lib/x86_64-linux-gnu/libc.so.6, glibc 2.44-1ubuntu2 (Ubuntu 26.10)
            sha256 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
            symbol cfsetospeed at Ghidra address 0x29b960 (image base 0x100000)
   Lifter:  Ghidra 12.1 (headless, PyGhidra) with the x86 SLEIGH patch in
            lifter/sleigh, + the pcode2coq copy in lifter/pcode2coq (l35 IL style,
            which reproduces the IL of the 2.35 lifts), driven by lifter/lift.ps1;
            see cfsetospeed_compat_amd64.v (global addresses).
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = t, ESI = speed (n = RSI mod 2^32), FS_BASE = fs.
   Output:  If code_ok n (n & 0xffffeff0 = 0) and the table entry
            m Ⓓ[baud_slot n] <> -1 (amd64_termios.v): RAX = 0, and memory
            becomes m [Ⓓ t+56 := m Ⓓ[baud_slot n]]
                      [Ⓓ t+8 := (m Ⓓ[t+8] & 0xffffeff0) | n].
            Otherwise: RAX = 0xffffffff (-1) and errno = EINVAL (22).
            RSP is unchanged; no other memory changes.
   Table:   baud_slot_table (amd64_termios.v): when memory holds glibc's
            table (baud_table_in m), m Ⓓ[baud_slot n] = baud n, the rate of
            code n, and it is -1 exactly for n = BOTHER.
 *)

Require Import Picinae_amd64.
Require Import cfsetospeed_compat_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Require Import amd64_common.
Require Import amd64_termios.
Import ListNotations.
Open Scope N.

Theorem cfsetospeed_nwc: forall s2 s1, cfsetospeed_compat_amd64 s1 = cfsetospeed_compat_amd64 s2.
Proof. reflexivity. Qed.

Theorem cfsetospeed_welltyped: welltyped_prog x64typctx cfsetospeed_compat_amd64.
Proof. Picinae_typecheck. Qed.

Theorem cfsetospeed_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates cfsetospeed_compat_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition cfsetospeed_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with 0x29b99c | 0x29b9b3 => true | _ => false end | _ => false end.

Definition cfsetospeed_post (m:memory) (a n fs rsp:N) (s:store) :=
  s R_RSP = rsp /\
  (code_ok n -> m Ⓓ[baud_slot n] <> 0xffffffff -> s R_RAX = 0 /\
     s V_MEM64 = m [Ⓓ 56 + a := m Ⓓ[baud_slot n]] [Ⓓ 8 + a := m Ⓓ[8 + a] .& 0xffffeff0 .| n]) /\
  (~ (code_ok n /\ m Ⓓ[baud_slot n] <> 0xffffffff) ->
     s R_RAX = 0xffffffff /\ s V_MEM64 = einval m fs).

Definition cfsetospeed_invs (m:memory) (a n fs rsp:N) (t:trace) :=
  match t with (Addr x,s)::_ => match x with
  | 0x29b960 => Some (s V_MEM64 = m /\ s R_RDI = a /\ s R_RSI mod 2^32 = n /\ s R_FS_BASE = fs /\ s R_RSP = rsp)
  | 0x29b99c | 0x29b9b3 => Some (cfsetospeed_post m a n fs rsp s)
  | _ => None
  end | _ => None end.

Theorem cfsetospeed_correct:
  forall s t s' x' m a n fs rsp
         (ENTRY: startof t (x',s') = (Addr 0x29b960,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (A: s R_RDI = a) (SPD: s R_RSI mod 2^32 = n)
         (FS: s R_FS_BASE = fs) (RSP: s R_RSP = rsp),
  satisfies_all cfsetospeed_compat_amd64 (cfsetospeed_invs m a n fs rsp) cfsetospeed_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply cfsetospeed_welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  destruct PRE as [MEM [A [SPD [FS RSP]]]].
  repeat x64_step.
  all: split; [assumption|].
  all: change 3005952 with baud_table_addr in *; rewrite ?(baud_load m _ n SPD) in *.
  all: try rewrite inc_wrap in BC0 by apply (getmem_bound 64 LittleE 4).
  all: rewrite mask_mod, SPD in BC; unfold code_ok.
  (* code in CBAUD but table entry -1 (BOTHER) *)
  - apply N.eqb_eq in BC0.
    split; [intros _ NE; contradiction|intros _].
    split; [reflexivity|unfold einval, errno_slot; try rewrite setmem_mod_l; reflexivity].
  (* valid *)
  - apply N.eqb_eq in BC. apply N.eqb_neq in BC0.
    split; [intros _ _|intros NOK; exfalso; apply NOK; split; assumption].
    split. reflexivity.
    rewrite (setmem_dword _ (8 + a)), cflag_mod, SPD. reflexivity.
  (* invalid code: bits outside CBAUD *)
  - apply N.eqb_neq in BC.
    split; [intros OK; contradiction|intros _].
    split; [reflexivity|unfold einval, errno_slot; try rewrite setmem_mod_l; reflexivity].
Time Qed.
