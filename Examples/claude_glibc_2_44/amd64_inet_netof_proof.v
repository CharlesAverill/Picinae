(* inet_netof -- network number part of an IPv4 address

   SEMANTICS
   ---------
   inet_netof returns the network number part of an IPv4 address,
   using the classful rules quoted below.
   Let a = ntohl(in.s_addr), the address in host byte order.  glibc
   classifies a as class A (top bit 0), class B (top bits 10), or anything
   else; it treats everything else like class C, which includes the class D/E
   ranges that the man page does not discuss.  The definitions ntohl32,
   is_classA, is_classB, inet_net and inet_lna in amd64_common.v state this.

   SPECIFICATION (man 3 inet_netof, Linux man-pages, Ubuntu 22.04)
   -------------------------------------------------------------

     SYNOPSIS
            #include <sys/socket.h>
            #include <netinet/in.h>
            #include <arpa/inet.h>
            in_addr_t inet_lnaof(struct in_addr in);
            in_addr_t inet_netof(struct in_addr in);

     DESCRIPTION
            The inet_lnaof() function returns the local network address part of the
            Internet address in.  The returned value is in host byte order.

            The inet_netof() function returns the network number part of the Inter-
            net address in.  The returned value is in host byte order.

     NOTES
            inet_lnaof(),  inet_netof(),  and  inet_makeaddr() are legacy functions
            that assume they are dealing with classful network addresses.  Classful
            networking  divides IPv4 network addresses into host and network compo-
            nents at byte boundaries, as follows:

            Class A   This address type is indicated by the value  0  in  the  most
                      significant  bit  of the (network byte ordered) address.  The
                      network address is contained in the  most  significant  byte,
                      and the host address occupies the remaining three bytes.

            Class B   This  address type is indicated by the binary value 10 in the
                      most significant two bits of the address.   The  network  ad-
                      dress is contained in the two most significant bytes, and the
                      host address occupies the remaining two bytes.

            Class C   This address type is indicated by the binary value 110 in the
                      most  significant three bits of the address.  The network ad-
                      dress is contained in the three most significant  bytes,  and
                      the host address occupies the remaining byte.

   REPAIR NOTES (glibc 2.35 -> 2.44)
   ---------------------------------
   Ported from ../claude/amd64_inet_netof_proof.v (the glibc 2.35 proof of inet_netof_amd64)
   by repair/port_proof.py.  Unchanged instructions: 4 of 15.
   Mechanical change (addresses only): the code addresses in the invariant,
   exit and table matches and the entry point were moved to the 2.44 lift:
     0 -> 0x24e4e0, 35 -> 0x24e505, 45 -> 0x24e514
   Not mapped automatically (changed code): 6, 10, 26, 32, 40
   Hand changes: 2.44 swaps a copy (MOV EAX,EDI; BSWAP EAX) and keeps
     h = ntohl32 x in EAX (2.35 swapped EDI in place); the candidates are
     h >> 8 in EAX and h >> 16 in EDX with CMOVZ (2.35: EDI, EAX, CMOVNZ); the
     class-A result is the low byte of x (MOVZX EAX,DIL) instead of h >> 24.
     * invariants at the old offsets 6, 10, 26, 32, 40 (not mapped) replaced
       by 0x24e4e8, 0x24e4ec, 0x24e510, 0x24e4fc, 0x24e502 with the 2.44
       registers (RAX/RDX/RCX instead of RDI/RAX/RDX).
     * new lemma low8_ntohl: x mod 2^8 = ntohl32 x >> 24 for x < 2^32, used
       in the class-A case; the BSWAP case takes three steps.

   PROVENANCE
   ----------
   Binary:  /usr/lib/x86_64-linux-gnu/libc.so.6, glibc 2.44-1ubuntu2 (Ubuntu 26.10)
            sha256 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
            symbol inet_netof at Ghidra address 0x24e4e0 (image base 0x100000)
   Lifter:  Ghidra 12.1 (headless, PyGhidra) with the x86 SLEIGH patch in
            lifter/sleigh, + the pcode2coq copy in lifter/pcode2coq (l35 IL style,
            which reproduces the IL of the 2.35 lifts), driven by lifter/lift.ps1;
            see inet_netof_amd64.v (global addresses).
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   EDI = in.s_addr (struct in_addr passed by value, network byte order).
   Output:  On return, RAX = inet_net (ntohl32 (EDI)), the in_addr_t result in host
            byte order (zero-extended).
   Frame:   RSP is unchanged at the RET, so control returns to the caller's
            return address.  Memory is not modified.  No callee-saved register
            (RBX, RBP, R12-R15) is modified.
 *)

Require Import Picinae_amd64.
Require Import inet_netof_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Require Import amd64_common.
Import ListNotations.
Open Scope N.

Theorem inet_netof_nwc: forall s2 s1, inet_netof_amd64 s1 = inet_netof_amd64 s2.
Proof. reflexivity. Qed.

Theorem inet_netof_welltyped: welltyped_prog x64typctx inet_netof_amd64.
Proof. Picinae_typecheck. Qed.

Theorem inet_netof_preserves_memory:
  forall_endstates inet_netof_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem inet_netof_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates inet_netof_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* The RET instructions are at offsets 35 and 45. *)
Definition inet_netof_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x24e505 | 0x24e514 => true
  | _ => false
  end | _ => false end.

Definition postcondition (h rsp:N) (s:store) :=
  s R_RAX = inet_net h /\ s R_RSP = rsp.

(* 2.44 takes the class-A network byte as the low byte of x (MOVZX EAX,DIL)
   instead of h >> 24. *)
Lemma low8_ntohl: forall x, x < 2^32 -> x mod 2^8 = ntohl32 x >> 24.
Proof.
  intros x LT. rewrite <- (N.mod_small x (2^32)) by exact LT.
  unfold ntohl32. bitblast_upto 32.
Qed.

Definition inet_netof_invs (x h rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0x24e4e0 => Some (s R_RDI mod 2^32 = x /\ s R_RSP = rsp)
  | 0x24e4e8 => Some (s R_RAX = h /\ s R_RDI mod 2^32 = x /\ s R_RSP = rsp)
  | 0x24e4ec => Some (s R_RAX = h /\ N.testbit h 31 = true /\ s R_RSP = rsp)
  | 0x24e510 => Some (s R_RDI mod 2^32 = x /\ N.testbit h 31 = false /\ s R_RSP = rsp)
  | 0x24e4fc => Some (N.testbit h 31 = true /\ s R_RAX = h >> 8 /\ s R_RDX = h >> 16 /\
                s R_RCX = h .& 0xc0000000 /\ s R_RSP = rsp)
  | 0x24e502 => Some (N.testbit h 31 = true /\ s R_RAX = h >> 8 /\ s R_RDX = h >> 16 /\
                s R_ZF = (if h .& 0xc0000000 =? 0x80000000 then 1 else 0) /\ s R_RSP = rsp)
  | 0x24e505 | 0x24e514 => Some (postcondition h rsp s)
  | _ => None
  end | _ => None end.

Theorem inet_netof_correct:
  forall s t s' x' x h rsp
         (ENTRY: startof t (x',s') = (Addr 0x24e4e0,s))
         (MDL: models x64typctx s)
         (X: s R_RDI mod 2^32 = x) (A: h = ntohl32 x) (RSP: s R_RSP = rsp),
  satisfies_all inet_netof_amd64 (inet_netof_invs x h rsp) inet_netof_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply inet_netof_welltyped. intro MDL1.
  assert (NL: h < 2^32) by (rewrite A; apply ntohl32_lt).
  clear - PRE MDL1 A NL. rename t1 into t.
  destruct_inv 64 PRE.

  - (* MOV EAX,EDI; BSWAP EAX *)
    destruct PRE as [X RSP]. x64_step. x64_step. x64_step.
    repeat split; try assumption.
    rewrite bswap_ntohl, X, A. reflexivity.
  - (* sign test *)
    destruct PRE as [RA [X RSP]].
    repeat x64_step.
    all: rewrite N.shiftr_0_r, N.mod_small, N.land_diag, slt32_0 in BC by exact NL.
    all: repeat split; assumption.
  - (* class B or C (or D/E): compute the candidates *)
    destruct PRE as [RA [B31 RSP]].
    repeat x64_step.
    all: repeat split; try assumption.
    all: rewrite ?N.shiftr_0_r, ?N.mod_small by exact NL.
    all: first [ sreflexivity | rewrite <- N.land_ones; f_equal; reflexivity |
                 rewrite <- (N.mod_small h (2^32)) by exact NL; bitblast_upto 32 ].
  - (* class B or C (or D/E): compare with 0x80000000 *)
    destruct PRE as [B31 [RAX [RDX [RCX RSP]]]].
    repeat x64_step.
    repeat split; try assumption.
  - (* class B or C (or D/E): select *)
    destruct PRE as [B31 [RAX [RDX [ZF RSP]]]].
    repeat x64_step.
    all: split; [|assumption].
    all: unfold inet_net, is_classA, is_classB; rewrite land_bit31, ifb31_eqb0, B31; cbn [negb].
    all: try (change (2^31) with 2147483648 in BC; rewrite BC).
    all: first [ sreflexivity | rewrite <- N.land_ones; f_equal; reflexivity ].
  - (* class A *)
    destruct PRE as [X [B31 RSP]].
    repeat x64_step.
    split; [|assumption].
    unfold inet_net, is_classA, is_classB; rewrite land_bit31, ifb31_eqb0, B31; cbn [negb].
    rewrite A, <- low8_ntohl, <- X by (rewrite <- X; apply mp2_mod_lt).
    rewrite mp2_mod_mod_min. reflexivity.
Qed.

(* The man page's class rules, read off the definition. *)
Theorem inet_net_classes:
  forall a,
  (is_classA a = true -> inet_net a = a >> 24) /\
  (is_classA a = false -> is_classB a = true -> inet_net a = a >> 16) /\
  (is_classA a = false -> is_classB a = false -> inet_net a = a >> 8).
Proof. intros. unfold inet_net. repeat split; intros; repeat match goal with H: _ = _ |- _ => rewrite H end; reflexivity. Qed.
