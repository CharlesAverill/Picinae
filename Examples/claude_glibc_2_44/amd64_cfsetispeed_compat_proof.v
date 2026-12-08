(* cfsetispeed -- set the input baud rate in a termios structure

   SEMANTICS
   ---------
   cfsetispeed(t, speed) (Ghidra symbol cfsetispeed_compat in 2.44)
   checks speed exactly as cfsetospeed does (no bits outside CBAUD, not
   BOTHER), stores the code's rate in bits/s from glibc's table in
   t->c_ispeed (offset 52) and the code in the CIBAUD bits 16..28 of
   t->c_cflag (offset 8): c_cflag = (c_cflag & ~CIBAUD) | speed << 16.
   An invalid speed sets errno = EINVAL and returns -1 without touching t.
   (glibc 2.35 stored the code in c_ispeed and kept "input speed 0" as the
   private IBAUD0 bit in c_iflag; 2.44 no longer touches c_iflag.)

   SPECIFICATION (man 3 termios, Linux man-pages 5.10, Ubuntu 22.04)
   -----------------------------------------------------------------

     int cfsetispeed(struct termios *termios_p, speed_t speed);

     cfsetispeed() sets the input baud rate stored in the termios structure
     to speed, which must be specified as one of the Bnnn constants listed
     above for cfsetospeed().  If the input baud rate is set to zero, the
     input baud rate will be equal to the output baud rate.

     cfsetispeed() and cfsetospeed() return 0 if successful and -1 on error.

   REPAIR NOTES (glibc 2.35 -> 2.44)
   ---------------------------------
   Ported from ../claude/amd64_cfsetispeed_proof.v (the glibc 2.35 proof of cfsetispeed_amd64)
   by repair/port_proof.py.  Unchanged instructions: 13 of 26.
   Mechanical change (addresses only): the code addresses in the invariant,
   exit and table matches and the entry point were moved to the 2.44 lift:
     0 -> 0x29b9c0, 66 -> 0x29b9ff, 86 -> 0x29ba13
   Moved data / external addresses (from aligned instructions):
     0x319e10 -> 0x317de8, 0xffffeff0 -> 0xeff0ffff
   Not mapped automatically (changed code): 47
   Hand changes: full rewrite of the spec and proof script; the 2.44 code
     is new apart from the error path.
     The 2.44 code: if speed & ~CBAUD (0xffffeff0) <> 0, EINVAL; else
     look the code up in a 32-entry int table at 0x2dde00, index
     (speed >> 12) << 4 | (speed & 15); entry -1 (BOTHER, 0x1000) -> EINVAL;
     else store the entry (the rate in bits/s) and update c_cflag.  The
     table bytes were read from the lifted binary (Ghidra project).
     * cfsetispeed_post: the n = 0 (IBAUD0) case is gone; success needs
       code_ok n and a table entry <> -1, stores the entry in c_ispeed and
       n << 16 in the CIBAUD bits of c_cflag; c_iflag is not written.
     * proof script rewritten (same shape as cfsetospeed), with the new
       lemma cflag_hi_mod in amd64_termios.v for the shifted dword store.
     * SEMANTICS and INPUT/OUTPUT text rewritten.

   PROVENANCE
   ----------
   Binary:  /usr/lib/x86_64-linux-gnu/libc.so.6, glibc 2.44-1ubuntu2 (Ubuntu 26.10)
            sha256 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
            symbol cfsetispeed at Ghidra address 0x29b9c0 (image base 0x100000)
   Lifter:  Ghidra 12.1 (headless, PyGhidra) with the x86 SLEIGH patch in
            lifter/sleigh, + the pcode2coq copy in lifter/pcode2coq (l35 IL style,
            which reproduces the IL of the 2.35 lifts), driven by lifter/lift.ps1;
            see cfsetispeed_compat_amd64.v (global addresses).
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = t, ESI = speed (n = RSI mod 2^32), FS_BASE = fs.
   Output:  If code_ok n (n & 0xffffeff0 = 0) and the table entry
            m Ⓓ[baud_slot n] <> -1 (amd64_termios.v): RAX = 0, and memory
            becomes m [Ⓓ t+52 := m Ⓓ[baud_slot n]]
                      [Ⓓ t+8 := (m Ⓓ[t+8] & 0xeff0ffff) | n << 16].
            Otherwise: RAX = 0xffffffff (-1) and errno = EINVAL (22).
            RSP is unchanged; no other memory changes.
   Table:   baud_slot_table (amd64_termios.v) gives the table entry as the
            rate of code n when memory holds glibc's table.
 *)

Require Import Picinae_amd64.
Require Import cfsetispeed_compat_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Require Import amd64_common.
Require Import amd64_termios.
Import ListNotations.
Open Scope N.

Theorem cfsetispeed_nwc: forall s2 s1, cfsetispeed_compat_amd64 s1 = cfsetispeed_compat_amd64 s2.
Proof. reflexivity. Qed.

Theorem cfsetispeed_welltyped: welltyped_prog x64typctx cfsetispeed_compat_amd64.
Proof. Picinae_typecheck. Qed.

Theorem cfsetispeed_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates cfsetispeed_compat_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition cfsetispeed_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with 47 | 0x29b9ff | 0x29ba13 => true | _ => false end | _ => false end.

Definition cfsetispeed_post (m:memory) (a n fs rsp:N) (s:store) :=
  s R_RSP = rsp /\
  (code_ok n -> m Ⓓ[baud_slot n] <> 0xffffffff -> s R_RAX = 0 /\
     s V_MEM64 = m [Ⓓ 52 + a := m Ⓓ[baud_slot n]] [Ⓓ 8 + a := m Ⓓ[8 + a] .& 0xeff0ffff .| n << 16]) /\
  (~ (code_ok n /\ m Ⓓ[baud_slot n] <> 0xffffffff) ->
     s R_RAX = 0xffffffff /\ s V_MEM64 = einval m fs).

Definition cfsetispeed_invs (m:memory) (a n fs rsp:N) (t:trace) :=
  match t with (Addr x,s)::_ => match x with
  | 0x29b9c0 => Some (s V_MEM64 = m /\ s R_RDI = a /\ s R_RSI mod 2^32 = n /\ s R_FS_BASE = fs /\ s R_RSP = rsp)
  | 47 | 0x29b9ff | 0x29ba13 => Some (cfsetispeed_post m a n fs rsp s)
  | _ => None
  end | _ => None end.

Theorem cfsetispeed_correct:
  forall s t s' x' m a n fs rsp
         (ENTRY: startof t (x',s') = (Addr 0x29b9c0,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (A: s R_RDI = a) (SPD: s R_RSI mod 2^32 = n)
         (FS: s R_FS_BASE = fs) (RSP: s R_RSP = rsp),
  satisfies_all cfsetispeed_compat_amd64 (cfsetispeed_invs m a n fs rsp) cfsetispeed_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply cfsetispeed_welltyped. intro MDL1.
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
    rewrite (setmem_dword _ (8 + a) (m Ⓓ[8 + a] .& 0xeff0ffff .| s1 R_RSI << 16)), cflag_hi_mod, SPD, <- setmem_dword. reflexivity.
  (* invalid code: bits outside CBAUD *)
  - apply N.eqb_neq in BC.
    split; [intros OK; contradiction|intros _].
    split; [reflexivity|unfold einval, errno_slot; try rewrite setmem_mod_l; reflexivity].
Time Qed.
