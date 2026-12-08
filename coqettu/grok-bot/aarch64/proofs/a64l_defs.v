(* a64l: composed program (a64l + strchr + __strchrnul + strlen), digit-accumulation
   relation, memory-agreement predicate and the invariant family (a64l at level 3,
   strchr's three-level family from strchr_callees.v below it).
   Full header (SEMANTICS, man-page SPECIFICATION, PROVENANCE, I/O specification)
   is in a64l_proof.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith Lia List.
Require Import Picinae_armv8.
From Grok.lifted Require strchr_armv8 strchrnul_armv8 strlen_armv8.
From Grok.lifted Require a64l_armv8.
From Grok.lib Require Import GrokCommon GrokKeep.
From Grok.proofs Require strchr_callees.
Import ARM8Notations.
Open Scope N.

Definition a6_prog : program := updateall2 a64l_armv8.a64l_armv8 strchr_callees.strchr_prog.

(* rodata 0x19dab0: "./0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz" *)
Definition TBL : N := 0x19dab0.

(* digit value of byte b: the index k of its first occurrence in the table *)
Definition digit (m:memory) (b k:N) := strchr_callees.scan m TBL b k /\ m Ⓑ[TBL + k] = b.
(* b does not occur in the table (strchr hits the terminator first) *)
Definition nodigit (m:memory) (b:N) := ∃ k, strchr_callees.scan m TBL b k /\ m Ⓑ[TBL + k] = 0.

(* a64acc m p n acc: after n accepted characters the 32-bit accumulator is acc *)
Inductive a64acc (m:memory) (p:N) : N -> N -> Prop :=
| a64_0: a64acc m p 0 0
| a64_S: ∀ n acc k, a64acc m p n acc -> m Ⓑ[p + n] ≠ 0 -> digit m (m Ⓑ[p + n]) k ->
         a64acc m p (n + 1) (N.lor acc ((k << (6 * n)) mod 2^32)).

Definition a64stop (m:memory) (p n:N) := n = 6 \/ m Ⓑ[p + n] = 0 \/ nodigit m (m Ⓑ[p + n]).

Section Invariants.
  Variables (sp mem raddr x19 x20 x21 x22 x29 p : N).
  (* the call parameters of the current strchr invocation *)
  Variables (mc cc n acc : N).
  Definition a6_ag (m:memory) :=
    (∀ i, i <= 64 -> m Ⓑ[TBL + i] = mem Ⓑ[TBL + i]) /\ (∀ i, i < 6 -> m Ⓑ[p + i] = mem Ⓑ[p + i]) /\
    m Ⓠ[sp ⊖ 48] = x29 /\ m Ⓠ[sp ⊖ 40] = raddr /\ m Ⓠ[sp ⊖ 32] = x19 /\
    m Ⓠ[sp ⊖ 24] = x20 /\ m Ⓠ[sp ⊖ 16] = x21 /\ m Ⓠ[sp ⊖ 8] = x22.
  Definition a6_KS := (R_X19, 6 * n) :: (R_X20, p + n) :: (R_X21, acc) :: (R_X22, TBL) :: nil.
  Definition a6_post (s:store) :=
    s R_SP = sp /\ s R_X30 = raddr /\ s R_X29 = x29 /\ s R_X19 = x19 /\ s R_X20 = x20 /\
    s R_X21 = x21 /\ s R_X22 = x22 /\
    ∃ n' acc', a64acc mem p n' acc' /\ a64stop mem p n' /\ s R_X0 = scast 32 64 acc'.
  Definition a6_invs T (Inv Post: inv_type T) (NoInv:T) (s:store) (a:addr) : T :=
    match a with
    | 0x13b0e4 => Inv 3 (s R_X0 = p /\ s V_MEM64 = mem /\ s R_SP = sp /\ s R_X30 = raddr /\ s R_X19 = x19 /\
                         s R_X20 = x20 /\ s R_X21 = x21 /\ s R_X22 = x22 /\ s R_X29 = x29)
    | 0x13b108 => Inv 3 (∃ n' acc', n' < 6 /\ a64acc mem p n' acc' /\ acc' < 2^32 /\ s R_X19 = 6 * n' /\
                         s R_X20 = p + n' /\ s R_X21 = acc' /\ s R_X22 = TBL /\ a6_ag (s V_MEM64) /\
                         s R_SP = sp ⊖ 48 /\ s R_X29 = sp ⊖ 48)
    | 0x13b148 => Post 3 (a6_post s)
    | _ => NoInv
    end.
  Definition invs T (Inv Post: inv_type T) (NoInv:T) (s:store) (a:addr) : T :=
    if a <? 0x15ebcc then a6_invs T Inv Post NoInv s a
    else strchr_callees.invs (sp ⊖ 48) mc 0x13b118 TBL cc (sp ⊖ 48) T
           (fun l P => Inv l (P /\ keepl_st a6_KS s)) (fun l P => Post l (P /\ keepl_st a6_KS s)) NoInv s a.
  Definition exits3 := make_exits 3 a6_prog invs.
  Definition invs3 := make_invs 3 a6_prog invs.
  Definition exits2 := make_exits 2 a6_prog invs.
  Definition invs2 := make_invs 2 a6_prog invs.
End Invariants.
