(* lsearch: element addresses, the comparator contract (a theorem HYPOTHESIS,
   never an axiom) and the invariant family.  Full header (SEMANTICS,
   man-page SPECIFICATION, PROVENANCE, I/O specification) is in lsearch_proof.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith Lia.
Require Import Picinae_armv8.
Import ARM8Notations.
Open Scope N.

Definition ls_elt (base size i : N) : N := (base + i * size) mod 2^64.

(* comparator contract at lsearch's call site (blr x24 at 0x15149c, return
   address 0x1514a0): SP and X19..X26 preserved, memory at or above its entry
   SP unchanged, low 32 bits of X0 = C key elt. *)
Definition ls_cmp_ok (C : N -> N -> N) (s0 s : store) : Prop :=
  s R_SP = s0 R_SP /\
  s R_X19 = s0 R_X19 /\ s R_X20 = s0 R_X20 /\ s R_X21 = s0 R_X21 /\ s R_X22 = s0 R_X22 /\
  s R_X23 = s0 R_X23 /\ s R_X24 = s0 R_X24 /\ s R_X25 = s0 R_X25 /\ s R_X26 = s0 R_X26 /\
  s R_X0 mod 2^32 = C (s0 R_X0) (s0 R_X1) /\
  (∀ a len, s0 R_SP <= a -> a + len <= 2^64 ->
     getmem 64 LittleE len (s V_MEM64) a = getmem 64 LittleE len (s0 V_MEM64) a).

(* level 0: return to 0x1514a0 with ls_cmp_ok; never reaches lsearch's entry,
   loop head, RET or tail call (no re-entry into lsearch) *)
Definition ls_cmp_invs (C : N -> N -> N) (s0 : store) T (Inv Post: inv_type T) (NoInv:T) (s:store) (a:addr) : T :=
  match a with
  | 0x1514a0 => Post 0 (ls_cmp_ok C s0 s)
  | 0x151448 | 0x15148c | 0x1514bc | 0x1514e8 => Inv 0 False
  | _ => NoInv
  end.

Definition ls_cmp_contract (prog : program) (cmp : N) (C : N -> N -> N) : Prop :=
  ∀ s0 t xs', startof t xs' = (Addr cmp, s0) -> s0 R_X30 = 0x1514a0 ->
    satisfies_all prog (make_invs 0 prog (ls_cmp_invs C s0)) (make_exits 0 prog (ls_cmp_invs C s0)) (xs'::t).

Section Invariants.
  Variables (C : N -> N -> N) (sp mem raddr key base nelp size cmp n x19 x20 x21 x22 x23 x24 x25 x26 x29 : N).

  Definition ls_frame (m : memory) : Prop :=
    m Ⓠ[sp - 80] = x29 /\ m Ⓠ[sp - 72] = raddr /\ m Ⓠ[sp - 64] = x19 /\ m Ⓠ[sp - 56] = x20 /\
    m Ⓠ[sp - 48] = x21 /\ m Ⓠ[sp - 40] = x22 /\ m Ⓠ[sp - 32] = x23 /\ m Ⓠ[sp - 24] = x24 /\
    m Ⓠ[sp - 16] = x25 /\ m Ⓠ[sp - 8] = x26.

  Definition ls_skip (i : N) : Prop := ∀ j, j < i -> C key (ls_elt base size j) ≠ 0.

  Definition ls_restored (s : store) : Prop :=
    s R_SP = sp /\ s R_X30 = raddr /\ s R_X29 = x29 /\
    s R_X19 = x19 /\ s R_X20 = x20 /\ s R_X21 = x21 /\ s R_X22 = x22 /\
    s R_X23 = x23 /\ s R_X24 = x24 /\ s R_X25 = x25 /\ s R_X26 = x26.

  (* RET at 0x1514bc: element i matched *)
  Definition ls_post_found (s : store) : Prop :=
    ls_restored s /\
    ∃ i, i < n /\ ls_skip i /\ C key (ls_elt base size i) = 0 /\ s R_X0 = ls_elt base size i.

  (* tail call `b memcpy` at 0x1514e8: no element matched; *nelp has been set
     to n+1 and memcpy(p[n], key, width) is about to run *)
  Definition ls_post_append (s : store) : Prop :=
    ls_restored s /\ ls_skip n /\
    s R_X0 = ls_elt base size n /\ s R_X1 = key /\ s R_X2 = size /\
    ∃ m0, s V_MEM64 = m0 [Ⓠ nelp := (n + 1) mod 2^64].

  Definition ls_bounds : Prop :=
    80 <= sp /\ sp < 2^64 /\ n < 2^64 /\ (nelp + 8 <= sp - 80 \/ sp <= nelp) /\ nelp + 8 <= 2^64.

  Definition ls_invs (s0 : store) T (Inv Post: inv_type T) (NoInv:T) (s:store) (a:addr) : T :=
    match a with
    | 0x151448 => Inv 1 (s R_X0 = key /\ s R_X1 = base /\ s R_X2 = nelp /\ s R_X3 = size /\ s R_X4 = cmp /\
                         s V_MEM64 = mem /\ s R_SP = sp /\ s R_X30 = raddr /\ s R_X29 = x29 /\
                         s R_X19 = x19 /\ s R_X20 = x20 /\ s R_X21 = x21 /\ s R_X22 = x22 /\
                         s R_X23 = x23 /\ s R_X24 = x24 /\ s R_X25 = x25 /\ s R_X26 = x26 /\
                         base < 2^64 /\ mem Ⓠ[nelp] = n /\ 80 <= sp /\ sp < 2^64 /\
                         (nelp + 8 <= sp - 80 \/ sp <= nelp) /\ nelp + 8 <= 2^64 /\
                         raddr < 2^64 /\ x29 < 2^64 /\ x19 < 2^64 /\ x20 < 2^64 /\ x21 < 2^64 /\
                         x22 < 2^64 /\ x23 < 2^64 /\ x24 < 2^64 /\ x25 < 2^64 /\ x26 < 2^64)
    | 0x15148c => Inv 1 (∃ i, i <= n /\ ls_skip i /\ ls_bounds /\
                         s R_X19 = i /\ s R_X20 = ls_elt base size i /\ s R_X21 = size /\ s R_X22 = key /\
                         s R_X23 = n /\ s R_X24 = cmp /\ s R_X25 = nelp /\ s R_X26 = base /\
                         s R_SP = sp - 80 /\ ls_frame (s V_MEM64))
    | 0x1514bc => Post 1 (ls_post_found s)
    | 0x1514e8 => Post 1 (ls_post_append s)
    | _ => ls_cmp_invs C s0 T Inv Post NoInv s a
    end.
End Invariants.
