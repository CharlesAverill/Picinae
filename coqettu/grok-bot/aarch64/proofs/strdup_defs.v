(* strdup: postconditions, the malloc contract (a theorem HYPOTHESIS, never an
   axiom) and the invariant families.  Full header (SEMANTICS, man-page
   SPECIFICATION, PROVENANCE, I/O specification) is in strdup_proof.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith Lia.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokCommon.
Import ARM8Notations.
Open Scope N.

(* What malloc must do when strdup calls it (bl 0x1135d0 at 0x15edc0, so it is
   entered with X30 = 0x15edc4, X0 = size, X19 = s): on return to 0x15edc4,
   SP and X19 are those it was entered with, memory at or above its entry SP
   (strdup's frame) is unchanged, the ql+1 bytes of the string at q are
   unchanged, and the result is 0 or a block of size bytes that fits in the
   address space and does not overlap the string. *)
Definition mal_ok (q ql : N) (s0 s : store) : Prop :=
  s R_SP = s0 R_SP /\ s R_X19 = s0 R_X19 /\
  (∀ a len, s0 R_SP <= a -> a + len <= 2^64 ->
     getmem 64 LittleE len (s V_MEM64) a = getmem 64 LittleE len (s0 V_MEM64) a) /\
  (∀ i, i <= ql -> s V_MEM64 Ⓑ[q + i] = s0 V_MEM64 Ⓑ[q + i]) /\
  (s R_X0 = 0 \/ (s R_X0 + s0 R_X0 <= 2^64 /\ (s R_X0 + s0 R_X0 <= q \/ q + ql + 1 <= s R_X0))).

(* malloc's invariant family (level 0): the return point is its exit with
   mal_ok; it never reaches strdup's or strlen's code points.  Same shape as
   dup_invs (same points, kinds and levels), as perform_call requires. *)
Definition mal_invs (q ql : N) (s0 : store) T (Inv Post: inv_type T) (NoInv:T) (s:store) (a:addr) : T :=
  match a with
  | 0x15eda0 => Inv 1 False
  | 0x15edc4 => Post 0 (mal_ok q ql s0 s)
  | 0x15edd8 => Post 1 False
  | 0x15ede4 => Post 1 False
  | 0x15efa8 => Inv 0 False
  | 0x15efb4 => Inv 0 False
  | 0x15efd8 => Inv 0 False
  | 0x15eff4 => Inv 0 False
  | 0x15f000 => Post 0 False
  | _ => NoInv
  end.

(* The contract, for this string (q, ql): every run of prog that starts at
   malloc (0x1135d0) with X30 = 0x15edc4 satisfies mal_invs. *)
Definition dup_malloc_contract (prog : program) (q ql : N) : Prop :=
  ∀ s0 t xs', startof t xs' = (Addr 0x1135d0, s0) -> s0 R_X30 = 0x15edc4 ->
    satisfies_all prog (make_invs 0 prog (mal_invs q ql s0)) (make_exits 0 prog (mal_invs q ql s0)) (xs'::t).

Section Invariants.
  Variables (sp mem raddr x19 x29 q ql : N).
  (* strlen's call parameters and the content of malloc's return point (only
     meaningful in the level-0 view of a call) *)
  Variables (lsp : N) (lmem : memory) (mk : store -> Prop).

  (* tail call `b memcpy` (0x15edd8): memcpy(p, q, ql + 1) with p fresh *)
  Definition dup_tail (s : store) : Prop :=
    s R_SP = sp /\ s R_X30 = raddr /\ s R_X29 = x29 /\ s R_X19 = x19 /\
    s R_X1 = q /\ s R_X2 = ql + 1 /\ s R_X0 <> 0 /\ s R_X0 + (ql + 1) <= 2^64 /\
    (s R_X0 + (ql + 1) <= q \/ q + ql + 1 <= s R_X0) /\
    (∀ i, i <= ql -> s V_MEM64 Ⓑ[q + i] = mem Ⓑ[q + i]).

  (* RET (0x15ede4): malloc failed *)
  Definition dup_null (s : store) : Prop :=
    s R_SP = sp /\ s R_X30 = raddr /\ s R_X29 = x29 /\ s R_X19 = x19 /\ s R_X0 = 0.

  Definition dup_invs T (Inv Post: inv_type T) (NoInv:T) (s:store) (a:addr) : T :=
    match a with
    | 0x15eda0 => Inv 1 (s R_X0 = q /\ s V_MEM64 = mem /\ s R_SP = sp /\ s R_X30 = raddr /\
                         s R_X29 = x29 /\ s R_X19 = x19)
    | 0x15edc4 => Post 0 (mk s)
    | 0x15edd8 => Post 1 (dup_tail s)
    | 0x15ede4 => Post 1 (dup_null s)
    (* strlen (s = q), called from 0x15edb0 *)
    | 0x15efa8 => Inv 0 (s R_X0 = q /\ q < 2^64 /\ s V_MEM64 = lmem /\ s R_SP = lsp /\ s R_X30 = 0x15edb4 /\ s R_X19 = q)
    | 0x15efb4 => Inv 0 (∃ k, k < 2^64 /\ s R_X0 = q /\ s R_X1 = q ⊕ k /\ nilfree lmem q k /\
                         s V_MEM64 = lmem /\ s R_SP = lsp /\ s R_X30 = 0x15edb4 /\ s R_X19 = q)
    | 0x15efd8 => Inv 0 (∃ k, k < 2^64 /\ s R_X0 = q /\ s R_X1 = q ⊕ k /\ nilfree lmem q k /\
                         s R_X4 = 0xfefefefefefefeff /\
                         s V_MEM64 = lmem /\ s R_SP = lsp /\ s R_X30 = 0x15edb4 /\ s R_X19 = q)
    | 0x15eff4 => Inv 0 (∃ k, k < 2^64 /\ s R_X0 = q /\ s R_X1 = q ⊕ k /\ nilfree lmem q k /\
                         s V_MEM64 = lmem /\ s R_SP = lsp /\ s R_X30 = 0x15edb4 /\ s R_X19 = q)
    | 0x15f000 => Post 0 (∃ k, k < 2^64 /\ s R_X0 = k /\ nilfree lmem q k /\ lmem Ⓑ[q + k] = 0 /\
                         s V_MEM64 = lmem /\ s R_SP = lsp /\ s R_X30 = 0x15edb4 /\ s R_X19 = q)
    | _ => NoInv
    end.
End Invariants.
