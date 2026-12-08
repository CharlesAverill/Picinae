(* basename: composed program (basename + strlen), trailing-'/' zero-fill model and
   invariant family.  basename's 32-byte frame has the same layout as dirname's, so
   dn_frame / dn_M / dsl / DOT from dirname_defs.v are reused.
   Full header (SEMANTICS, man-page SPECIFICATION, PROVENANCE, I/O specification)
   is in basename_proof.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith Lia List.
Require Import Picinae_armv8.
From Grok.lifted Require strlen_armv8.
From Grok.lifted Require basename_armv8.
From Grok.lib Require Import GrokCommon.
From Grok.proofs Require Import strlen_proof.
From Grok.proofs Require Import dirname_defs.
Import ARM8Notations.
Open Scope N.

Definition bn_prog : program := updateall2 basename_armv8.basename_armv8 strlen_armv8.strlen_armv8.

(* zf m p top c: m with the c bytes p+top, p+top-1, ..., p+top-c+1 set to 0 (stored in that order). *)
Fixpoint zf (m p top : N) (c : nat) : N :=
  match c with
  | O => m
  | S c' => (zf m p top c') [Ⓑ p + (top - N.of_nat c') := 0]
  end.

Section Invariants.
  Variables (sp mem raddr x29 p k : N).
  Definition bn_Z (c:nat) := zf (dn_M sp mem raddr x29 p) p (k - 1) c.
  Definition bsl (j:N) := dsl sp mem raddr x29 p j.
  Definition bn_post (s:store) :=
    s R_SP = sp /\ s R_X30 = raddr /\ s R_X29 = x29 /\
    ((s R_X0 = DOT /\ s V_MEM64 = mem /\ (p = 0 \/ mem Ⓑ[p] = 0)) \/
     (∃ e r c, e < k /\ (∀ j, e < j < k -> bsl j) /\ (e = 0 \/ ¬ bsl e) /\
        r <= e /\ (∀ j, r <= j < e -> ¬ bsl j) /\ (r = 0 \/ bsl (r - 1)) /\
        N.of_nat c + e = k - 1 /\ s R_X0 = p + r /\ s V_MEM64 = bn_Z c)).
  Definition bn_invs T (Inv Post: inv_type T) (NoInv:T) (s:store) (a:addr) : T :=
    match a with
    | 0x13b180 => Inv 1 (s R_X0 = p /\ s V_MEM64 = mem /\ s R_SP = sp /\ s R_X30 = raddr /\ s R_X29 = x29)
    | 0x13b1b0 => Inv 1 (∃ i c, i < k /\ N.of_nat c + i = k - 1 /\ s R_X1 = i /\ (∀ j, i < j < k -> bsl j) /\
                         s R_X2 = p /\ s V_MEM64 = bn_Z c /\ s R_SP = sp ⊖ 32)
    | 0x13b1d0 => Inv 1 (∃ e c i, e < k /\ N.of_nat c + e = k - 1 /\ (∀ j, e < j < k -> bsl j) /\ ¬ bsl e /\
                         i <= e /\ s R_X1 = i /\ (∀ j, i <= j < e -> ¬ bsl j) /\
                         s R_X2 = p /\ s V_MEM64 = bn_Z c /\ s R_SP = sp ⊖ 32)
    | 0x13b194 | 0x13b1f0 => Post 1 (bn_post s)
    | _ => NoInv
    end.
  Definition invs T (Inv Post: inv_type T) (NoInv:T) (s:store) (a:addr) : T :=
    if a <? 0x15efa8 then bn_invs T Inv Post NoInv s a
    else strlen_proof.invs (sp ⊖ 32) (dn_M sp mem raddr x29 p) 0x13b1a8 p T Inv Post NoInv s a.
  Definition exits1 := make_exits 1 bn_prog invs.
  Definition invs1 := make_invs 1 bn_prog invs.
  Definition exits0 := make_exits 0 bn_prog invs.
  Definition invs0 := make_invs 0 bn_prog invs.
End Invariants.
