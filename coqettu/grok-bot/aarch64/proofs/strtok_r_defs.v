(* strtok_r definitions -- musl 1.2.6 (Alpine 1.2.6-r6), aarch64.
   Program tr_prog = strtok_r + strspn + cs_prog (strcspn + memset), frame,
   precondition (separator set strlen(sep) >= 2), postcondition, invariant family.
   Full header (SEMANTICS, SPECIFICATION, PROVENANCE, I/O) is in strtok_r_proof.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith ZArith Lia List.
Require Import Picinae_armv8.
From Grok.lifted Require strtok_r_armv8 strspn_armv8 strcspn_armv8 memset_armv8.
From Grok.lib Require Import GrokCommon GrokBits GrokStep GrokStr GrokFrame GrokFill GrokMem.
From Grok.lib Require Import GrokKeep.
From Grok.proofs Require strcspn_defs strspn_defs.
Import ARM8Notations.
Open Scope N.

Definition tr_prog : program :=
  updateall2 (updateall2 strtok_r_armv8.strtok_r_armv8 strspn_armv8.strspn_armv8) strcspn_defs.cs_prog.

(* strtok_r's frame after stp x29,x30,[sp,#-48]! / stp x19,x20,[sp,#16] / stp x21,x22,[sp,#32] *)
Definition tr_frame (sp mem raddr x19 x20 x21 x22 x29 : N) :=
  mem [Ⓠ sp ⊖ 48 := x29] [Ⓠ sp ⊖ 40 := raddr] [Ⓠ sp ⊖ 32 := x19] [Ⓠ sp ⊖ 24 := x20]
      [Ⓠ sp ⊖ 16 := x21] [Ⓠ sp ⊖ 8 := x22].

(* s0 = the s argument, sv = the saveptr argument (a pointer to a char pointer);
   p = the string actually scanned (s0, or *sv if s0 = NULL).
   The saveptr word lies outside strtok_r's and its callees' stack frames
   (below sp-128 or at/above sp, e.g. in the caller's frame); the strings lie
   below the frames (the callees' own restriction), and so do the two rodata
   words read by strspn. *)
Definition tr_pre (sp mem s0 sv p c Ks Lc : N) :=
  ((s0 <> 0 /\ p = s0) \/ (s0 = 0 /\ mem Ⓠ[sv] = p)) /\
  (sv + 8 + 128 <= sp \/ sp <= sv) /\ sv + 8 <= 2^64 /\ 0x19e6d0 + 128 <= sp /\ sp < 2^64 /\
  (p = 0 \/ (nilfree mem p Ks /\ mem Ⓑ[p + Ks] = 0 /\ nilfree mem c Lc /\ mem Ⓑ[c + Lc] = 0 /\ 2 <= Lc /\
             mem Ⓧ[0x19e6b0] = 0 /\ mem Ⓧ[0x19e6c0] = 0 /\
             p + Ks + 129 <= sp /\ c + Lc + 129 <= sp)).

Definition tr_out (sp:N) (s:store) (M:memory) :=
  ∀ a, a < 2^64 -> (a < sp - 128 \/ sp <= a) -> s V_MEM64 Ⓑ[a] = M Ⓑ[a].

Definition tr_post (sp mem raddr sv p c Ks Lc x19 x20 x21 x22 x29 : N) (s:store) :=
  s R_SP = sp /\ s R_X19 = x19 /\ s R_X20 = x20 /\ s R_X21 = x21 /\ s R_X22 = x22 /\ s R_X29 = x29 /\
  s R_X30 = raddr /\
  ((p = 0 /\ s R_X0 = 0 /\ tr_out sp s mem) \/
   (p <> 0 /\ ∃ K1, K1 <= Ks /\ (∀ i, i < K1 -> strcspn_defs.cs_in mem c Lc (mem Ⓑ[p + i])) /\
     ((K1 = Ks /\ s R_X0 = 0 /\ tr_out sp s (mem [Ⓠ sv := 0])) \/
      (K1 < Ks /\ ~ strcspn_defs.cs_in mem c Lc (mem Ⓑ[p + K1]) /\ s R_X0 = p + K1 /\
       ∃ K2, K1 + K2 <= Ks /\ (∀ i, i < K2 -> ~ strcspn_defs.cs_in mem c Lc (mem Ⓑ[p + K1 + i])) /\
         ((K1 + K2 = Ks /\ tr_out sp s (mem [Ⓠ sv := 0])) \/
          (K1 + K2 < Ks /\ strcspn_defs.cs_in mem c Lc (mem Ⓑ[p + K1 + K2]) /\
           tr_out sp s (mem [Ⓑ p + K1 + K2 := 0] [Ⓠ sv := p + K1 + K2 + 1]))))))).

Section Invariants.
  Variables (sp mem raddr s0 sv p c Ks Lc x19 x20 x21 x22 x29 M1 K1 : N).
  Definition tr_FR := tr_frame sp mem raddr x19 x20 x21 x22 x29.
  (* strcspn (family 1), entered with memory M1 at s = p + K1; X21 = sv, X22 = p + K1 carried *)
  Definition tr_LC := (R_X21, sv) :: (R_X22, p + K1) :: nil.
  Definition tr_Fcs T (Inv Post: inv_type T) (NoInv:T) (s:store) (a:addr) : T :=
    strcspn_defs.invs (sp ⊖ 48) M1 0x15f898 (p + K1) c p (sp ⊖ 48) (Ks - K1) Lc T
      (fun n P => Inv n (P /\ keepl_st tr_LC s))
      (fun n P => Post n (P /\ keepl_st tr_LC s)) NoInv s a.
  (* strspn (family 0); X19 = p, X20 = c, X21 = sv, X29 carried *)
  Definition tr_L := (R_X19, p) :: (R_X20, c) :: (R_X21, sv) :: (R_X29, sp ⊖ 48) :: nil.
  Definition tr_Fss T (Inv Post: inv_type T) (NoInv:T) (s:store) (a:addr) : T :=
    strspn_defs.ss_invs (sp ⊖ 48) tr_FR 0x15f880 p c Ks Lc T
      (fun n P => Inv n (P /\ keepl_st tr_L s)) (fun n P => Post n (P /\ keepl_st tr_L s)) NoInv s a.
  Definition tr_invs T (Inv Post: inv_type T) (NoInv:T) (s:store) (a:addr) : T :=
    if a =? 0x15f858 then
      Inv 2 (s R_X0 = s0 /\ s R_X1 = c /\ s R_X2 = sv /\ s V_MEM64 = mem /\ s R_SP = sp /\ s R_X30 = raddr /\
             s R_X19 = x19 /\ s R_X20 = x20 /\ s R_X21 = x21 /\ s R_X22 = x22 /\ s R_X29 = x29)
    else if a =? 0x15f874 then
      Inv 2 (p <> 0 /\ s R_X19 = p /\ s R_X1 = c /\ s R_X21 = sv /\ s R_SP = sp ⊖ 48 /\ s R_X29 = sp ⊖ 48 /\
             s V_MEM64 = tr_FR)
    else if a =? 0x15f8c0 then Post 2 (tr_post sp mem raddr sv p c Ks Lc x19 x20 x21 x22 x29 s)
    else if a =? 0x15f2e8 then tr_Fss T Inv Post NoInv s a
    else if a =? 0x15f380 then tr_Fss T Inv Post NoInv s a
    else if a =? 0x15f314 then tr_Fss T Inv Post NoInv s a
    else if a =? 0x15f340 then tr_Fss T Inv Post NoInv s a
    else if a =? 0x15f360 then tr_Fss T Inv Post NoInv s a
    else tr_Fcs T Inv Post NoInv s a.
  Definition tr_exits2 := make_exits 2 tr_prog tr_invs.
  Definition tr_invs2 := make_invs 2 tr_prog tr_invs.
  Definition tr_exits1 := make_exits 1 tr_prog tr_invs.
  Definition tr_invs1 := make_invs 1 tr_prog tr_invs.
  Definition tr_exits0 := make_exits 0 tr_prog tr_invs.
  Definition tr_invs0 := make_invs 0 tr_prog tr_invs.
End Invariants.
