(* strcasestr definitions: composed program, spec and invariants.
   Full header is in strcasestr_proof.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith Lia List.
Require Import Picinae_armv8.
From Grok.lifted Require strlen_armv8.
From Grok.lifted Require strcasestr_armv8.
From Grok.lib Require Import GrokCommon GrokKeep.
From Grok.proofs Require strlen_proof.
From Grok.proofs Require Import tolower_proof strcasecmp_proof strncasecmp_proof.
Import ARM8Notations.
Open Scope N.

Definition cs_prog : program :=
  updateall2 (updateall2 strcasestr_armv8.strcasestr_armv8 strncasecmp_prog) strlen_armv8.strlen_armv8.

(* result r of strncasecmp(p, q, n) for n > 0, as in strncasecmp_post *)
Definition ncres (m:memory) (p q n r:N) :=
  ∃ k, k < n /\ ceq m p q k /\ nstop m p q n k /\
       r = msub 32 (tolower_spec (m Ⓑ[p+k])) (tolower_spec (m Ⓑ[q+k])).
Definition ismatch (m:memory) (h nd L j:N) := ncres m (h + j) nd L 0.
Definition nomatch (m:memory) (h nd L j:N) := ∃ r, ncres m (h + j) nd L r /\ r ≠ 0.

Definition cs_rng (a:N) := (0x15eb24 <=? a) && (a <? 0x15eb98).
Definition sl_rng (a:N) := (0x15efa8 <=? a) && (a <? 0x15f004).

Section Invariants.
  Variables (sp mem raddr x19 x20 x21 x22 x23 x29 h nd Lh Ln : N).
  Variables (mc i : N).   (* per-call: memory and offset at the strncasecmp call *)

  Definition cs_M0 := mem [Ⓠ sp ⊖ 48 := x29] [Ⓠ sp ⊖ 40 := raddr] [Ⓠ sp ⊖ 32 := x19] [Ⓠ sp ⊖ 24 := x20].
  Definition cs_ag (m:memory) :=
    (∀ j, j <= Lh -> m Ⓑ[h + j] = mem Ⓑ[h + j]) /\ (∀ j, j <= Ln -> m Ⓑ[nd + j] = mem Ⓑ[nd + j]) /\
    m Ⓠ[sp ⊖ 48] = x29 /\ m Ⓠ[sp ⊖ 40] = raddr /\ m Ⓠ[sp ⊖ 32] = x19 /\
    m Ⓠ[sp ⊖ 24] = x20 /\ m Ⓠ[sp ⊖ 16] = x21.
  Definition cs_KS := (R_X19, h) :: (R_X20, nd) :: (R_X21, x21) :: (R_X22, x22) :: (R_X23, x23) :: (R_X29, sp ⊖ 48) :: nil.

  Definition cs_post (s:store) :=
    s R_SP = sp /\ s R_X30 = raddr /\ s R_X29 = x29 /\ s R_X19 = x19 /\ s R_X20 = x20 /\
    s R_X21 = x21 /\ s R_X22 = x22 /\ s R_X23 = x23 /\
    ((Ln = 0 /\ s R_X0 = h) \/
     (0 < Ln /\ ∃ i', i' <= Lh /\ (∀ j, j < i' -> nomatch mem h nd Ln j) /\
        ((i' < Lh /\ ismatch mem h nd Ln i' /\ s R_X0 = h + i') \/ (i' = Lh /\ s R_X0 = 0)))).

  Definition cs_invs T (Inv Post: inv_type T) (NoInv:T) (s:store) (a:addr) : T :=
    match a with
    | 0x15eb24 => Inv 2 (s R_X0 = h /\ s R_X1 = nd /\ s V_MEM64 = mem /\ s R_SP = sp /\ s R_X30 = raddr /\
                         s R_X19 = x19 /\ s R_X20 = x20 /\ s R_X21 = x21 /\ s R_X22 = x22 /\
                         s R_X23 = x23 /\ s R_X29 = x29)
    | 0x15eb4c => Inv 2 (∃ i', i' <= Lh /\ (∀ j, j < i' -> nomatch mem h nd Ln j) /\ 0 < Ln /\
                         s R_X19 = h + i' /\ s R_X20 = nd /\ s R_X21 = Ln /\ s R_X22 = x22 /\ s R_X23 = x23 /\
                         cs_ag (s V_MEM64) /\ s R_SP = sp ⊖ 48 /\ s R_X29 = sp ⊖ 48)
    | 0x15eb88 => Post 2 (cs_post s)
    | _ => NoInv
    end.

  Definition invs T (Inv Post: inv_type T) (NoInv:T) (s:store) (a:addr) : T :=
    if cs_rng a then cs_invs T Inv Post NoInv s a
    else if sl_rng a then
      strlen_proof.invs (sp ⊖ 48) cs_M0 0x15eb40 nd T
        (fun l P => Inv l (P /\ keepl_st cs_KS s)) (fun l P => Post l (P /\ keepl_st cs_KS s)) NoInv s a
    else ninvs (sp ⊖ 48) mc 0x15eb64 (h + i) nd Ln (h + i) nd Ln x22 x23 (sp ⊖ 48) T Inv Post NoInv s a.
  Definition exits2 := make_exits 2 cs_prog invs.
  Definition invs2 := make_invs 2 cs_prog invs.
  Definition exits1 := make_exits 1 cs_prog invs.
  Definition invs1 := make_invs 1 cs_prog invs.
  Definition exits0 := make_exits 0 cs_prog invs.
  Definition invs0 := make_invs 0 cs_prog invs.
End Invariants.
