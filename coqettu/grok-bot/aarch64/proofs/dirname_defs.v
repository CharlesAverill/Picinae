(* dirname: composed program (dirname + strlen), frame and invariant family.
   Full header (SEMANTICS, man-page SPECIFICATION, PROVENANCE, I/O specification)
   is in dirname_proof.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith Lia List.
Require Import Picinae_armv8.
From Grok.lifted Require strlen_armv8.
From Grok.lifted Require dirname_armv8.
From Grok.lib Require Import GrokCommon.
From Grok.proofs Require Import strlen_proof.
Import ARM8Notations.
Open Scope N.

Definition dn_prog : program := updateall2 dirname_armv8.dirname_armv8 strlen_armv8.strlen_armv8.

(* rodata: 0x19fa68 = ".", 0x19fcb8 = "/" (Ghidra image base 0x100000) *)
Definition DOT : N := 0x19fa68.
Definition SLASH : N := 0x19fcb8.

(* dirname's 32-byte frame: X29, X30 at sp-32/-24, the argument s at sp-8 *)
Definition dn_frame (sp mem raddr x29 p : N) :=
  mem [Ⓠ sp ⊖ 32 := x29] [Ⓠ sp ⊖ 24 := raddr] [Ⓠ sp ⊖ 8 := p].

Section Invariants.
  Variables (sp mem raddr x29 p k : N).
  Definition dn_M := dn_frame sp mem raddr x29 p.
  Definition dsl (j:N) := dn_M Ⓑ[p + j] = 0x2f.
  (* e is the last non-'/' byte: the bytes after it (up to the terminator) are all '/'. *)
  Definition trail (e:N) := ¬ dsl e /\ ∀ j, e < j < k -> dsl j.
  Definition dn_post (s:store) :=
    s R_SP = sp /\ s R_X30 = raddr /\ s R_X29 = x29 /\
    ((s R_X0 = DOT /\ s V_MEM64 = mem /\ (p = 0 \/ mem Ⓑ[p] = 0)) \/
     (s R_X0 = DOT /\ s V_MEM64 = dn_M /\ ∃ e, e < k /\ trail e /\ ∀ j, j <= e -> ¬ dsl j) \/
     (s R_X0 = SLASH /\ s V_MEM64 = dn_M /\
        ((∀ j, j < k -> dsl j) \/
         ∃ e c, c < e < k /\ trail e /\ (∀ j, c < j <= e -> ¬ dsl j) /\ ∀ j, j <= c -> dsl j)) \/
     (s R_X0 = p /\ ∃ e c d, d < c < e /\ e < k /\ trail e /\ (∀ j, c < j <= e -> ¬ dsl j) /\
        (∀ j, d < j <= c -> dsl j) /\ ¬ dsl d /\ s V_MEM64 = dn_M [Ⓑ p + (d + 1) := 0])).
  Definition dn_invs T (Inv Post: inv_type T) (NoInv:T) (s:store) (a:addr) : T :=
    match a with
    | 0x13b1f4 => Inv 1 (s R_X0 = p /\ s V_MEM64 = mem /\ s R_SP = sp /\ s R_X30 = raddr /\ s R_X29 = x29)
    | 0x13b234 => Inv 1 (∃ i, i < k /\ s R_X1 = i /\ (∀ j, i < j < k -> dsl j) /\ s R_X2 = p /\ s V_MEM64 = dn_M /\ s R_SP = sp ⊖ 32)
    | 0x13b24c => Inv 1 (∃ e i, i <= e /\ e < k /\ s R_X1 = i /\ trail e /\ (∀ j, i <= j <= e -> ¬ dsl j) /\ s R_X2 = p /\ s V_MEM64 = dn_M /\ s R_SP = sp ⊖ 32)
    | 0x13b268 => Inv 1 (∃ e c i, i <= c /\ c < e /\ e < k /\ s R_X1 = i /\ trail e /\
                         (∀ j, c < j <= e -> ¬ dsl j) /\ dsl c /\ (∀ j, i < j <= c -> dsl j) /\ s R_X2 = p /\ s V_MEM64 = dn_M /\ s R_SP = sp ⊖ 32)
    | 0x13b208 | 0x13b218 => Post 1 (dn_post s)
    | _ => NoInv
    end.
  Definition invs T (Inv Post: inv_type T) (NoInv:T) (s:store) (a:addr) : T :=
    if a <? 0x15efa8 then dn_invs T Inv Post NoInv s a
    else strlen_proof.invs (sp ⊖ 32) dn_M 0x13b22c p T Inv Post NoInv s a.
  Definition exits1 := make_exits 1 dn_prog invs.
  Definition invs1 := make_invs 1 dn_prog invs.
  Definition exits0 := make_exits 0 dn_prog invs.
  Definition invs0 := make_invs 0 dn_prog invs.
End Invariants.
