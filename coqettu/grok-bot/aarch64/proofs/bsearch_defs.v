(* bsearch: element addresses, comparator sign classes, the comparator
   contract (a theorem HYPOTHESIS, never an axiom), sortedness and the
   invariant family.  Full header is in bsearch_proof.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith Lia.
Require Import Picinae_armv8.
Import ARM8Notations.
Open Scope N.

Definition bs_elt (base size i : N) : N := (base + i * size) mod 2^64.

(* sign classes of the comparator's 32-bit int result c *)
Definition cneg (c : N) : Prop := 2^31 <= c.
Definition cpos (c : N) : Prop := c ≠ 0 /\ c < 2^31.

(* comparator contract at bsearch's call site (blr x25 at 0x15d134, return
   address 0x15d138): SP and X19..X25 preserved, memory at or above its entry
   SP unchanged, low 32 bits of X0 = C key elt. *)
Definition bs_cmp_ok (C : N -> N -> N) (s0 s : store) : Prop :=
  s R_SP = s0 R_SP /\
  s R_X19 = s0 R_X19 /\ s R_X20 = s0 R_X20 /\ s R_X21 = s0 R_X21 /\ s R_X22 = s0 R_X22 /\
  s R_X23 = s0 R_X23 /\ s R_X24 = s0 R_X24 /\ s R_X25 = s0 R_X25 /\
  s R_X0 mod 2^32 = C (s0 R_X0) (s0 R_X1) /\
  (∀ a len, s0 R_SP <= a -> a + len <= 2^64 ->
     getmem 64 LittleE len (s V_MEM64) a = getmem 64 LittleE len (s0 V_MEM64) a).

(* level 0: the comparator returns to 0x15d138 with bs_cmp_ok and never
   reaches bsearch's entry, loop head or RET (no re-entry into bsearch) *)
Definition bs_cmp_invs (C : N -> N -> N) (s0 : store) T (Inv Post: inv_type T) (NoInv:T) (s:store) (a:addr) : T :=
  match a with
  | 0x15d138 => Post 0 (bs_cmp_ok C s0 s)
  | 0x15d0ec | 0x15d120 | 0x15d16c => Inv 0 False
  | _ => NoInv
  end.

Definition bs_cmp_contract (prog : program) (cmp : N) (C : N -> N -> N) : Prop :=
  ∀ s0 t xs', startof t xs' = (Addr cmp, s0) -> s0 R_X30 = 0x15d138 ->
    satisfies_all prog (make_invs 0 prog (bs_cmp_invs C s0)) (make_exits 0 prog (bs_cmp_invs C s0)) (xs'::t).

Section Invariants.
  Variables (C : N -> N -> N) (sp mem raddr key base nel size cmp x19 x20 x21 x22 x23 x24 x25 x29 : N).

  Definition bs_frame (m : memory) : Prop :=
    m Ⓠ[sp - 80] = x29 /\ m Ⓠ[sp - 72] = raddr /\ m Ⓠ[sp - 64] = x19 /\ m Ⓠ[sp - 56] = x20 /\
    m Ⓠ[sp - 48] = x21 /\ m Ⓠ[sp - 40] = x22 /\ m Ⓠ[sp - 32] = x23 /\ m Ⓠ[sp - 24] = x24 /\
    m Ⓠ[sp - 16] = x25.

  Definition cval (j : N) : N := C key (bs_elt base size j).

  (* the array is sorted with respect to key (man 3 bsearch: "elements that
     are less than ... key ... first, then equal, then greater") *)
  Definition bs_sorted : Prop :=
    ∀ j1 j2, j1 <= j2 -> j2 < nel ->
      (cpos (cval j2) -> cpos (cval j1)) /\ (cneg (cval j1) -> cneg (cval j2)).

  (* window [l, l+m): if sorted, everything before it compares positive
     (key > element) and everything after it negative *)
  Definition bs_part (l m : N) : Prop :=
    bs_sorted -> (∀ j, j < l -> cpos (cval j)) /\ (∀ j, l + m <= j -> j < nel -> cneg (cval j)).

  Definition bs_post (s : store) : Prop :=
    s R_SP = sp /\ s R_X30 = raddr /\ s R_X29 = x29 /\
    s R_X19 = x19 /\ s R_X20 = x20 /\ s R_X21 = x21 /\ s R_X22 = x22 /\
    s R_X23 = x23 /\ s R_X24 = x24 /\ s R_X25 = x25 /\
    ((∃ j, j < nel /\ cval j = 0 /\ s R_X0 = bs_elt base size j) \/
     (s R_X0 = 0 /\ (bs_sorted -> ∀ j, j < nel -> cval j ≠ 0))).

  Definition bs_invs (s0 : store) T (Inv Post: inv_type T) (NoInv:T) (s:store) (a:addr) : T :=
    match a with
    | 0x15d0ec => Inv 1 (s R_X0 = key /\ s R_X1 = base /\ s R_X2 = nel /\ s R_X3 = size /\ s R_X4 = cmp /\
                         s V_MEM64 = mem /\ s R_SP = sp /\ s R_X30 = raddr /\ s R_X29 = x29 /\
                         s R_X19 = x19 /\ s R_X20 = x20 /\ s R_X21 = x21 /\ s R_X22 = x22 /\
                         s R_X23 = x23 /\ s R_X24 = x24 /\ s R_X25 = x25 /\
                         base < 2^64 /\ nel < 2^64 /\ 80 <= sp /\ sp < 2^64 /\
                         raddr < 2^64 /\ x29 < 2^64 /\ x19 < 2^64 /\ x20 < 2^64 /\ x21 < 2^64 /\
                         x22 < 2^64 /\ x23 < 2^64 /\ x24 < 2^64 /\ x25 < 2^64)
    | 0x15d120 => Inv 1 (∃ l m, l + m <= nel /\ bs_part l m /\ 80 <= sp /\ sp < 2^64 /\ nel < 2^64 /\
                         s R_X19 = m /\ s R_X22 = bs_elt base size l /\ s R_X23 = size /\
                         s R_X24 = key /\ s R_X25 = cmp /\
                         s R_SP = sp - 80 /\ bs_frame (s V_MEM64))
    | 0x15d16c => Post 1 (bs_post s)
    | _ => bs_cmp_invs C s0 T Inv Post NoInv s a
    end.
End Invariants.
