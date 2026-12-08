(* strstr: composed program (strstr + strchr + __strchrnul + strlen), match
   predicates, memory agreement and the invariant family (strstr at level 3,
   strchr's three-level family from strchr_callees.v below it).
   Full header is in strstr_proof.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith Lia List.
Require Import Picinae_armv8.
From Grok.lifted Require strchr_armv8 strchrnul_armv8 strlen_armv8.
From Grok.lifted Require strstr_armv8.
From Grok.lib Require Import GrokCommon.
From Grok.proofs Require strchr_callees.
Import ARM8Notations.
Open Scope N.

Definition ss_prog : program := updateall2 strstr_armv8.strstr_armv8 strchr_callees.strchr_prog.

(* the needle (nl bytes at n) occurs in m at h + i *)
Definition matchat (m:memory) (h n nl i:N) := ∀ j, j < nl -> m Ⓑ[h + i + j] = m Ⓑ[n + j].

(* the string at p has length l *)
Definition slen (m:memory) (p l:N) := nilfree m p l /\ m Ⓑ[p + l] = 0.

Section Invariants.
  Variables (sp mem raddr x29 h n hl nl : N).
  (* the call parameters of the strchr invocation *)
  Variables (mc cc : N).

  (* memory agreement after strstr's own frame and strchr's frames *)
  Definition ss_ag (m:memory) :=
    (∀ i, i <= hl -> m Ⓑ[h + i] = mem Ⓑ[h + i]) /\ (∀ i, i <= nl -> m Ⓑ[n + i] = mem Ⓑ[n + i]) /\
    m Ⓠ[sp ⊖ 32] = x29 /\ m Ⓠ[sp ⊖ 24] = raddr /\ m Ⓠ[sp ⊖ 8] = n.

  Definition ss_strs (m:memory) :=
    (∀ i, i <= hl -> m Ⓑ[h + i] = mem Ⓑ[h + i]) /\ (∀ i, i <= nl -> m Ⓑ[n + i] = mem Ⓑ[n + i]).

  (* RET (0x15f68c, 0x15f7c0): needles of length <= 4, or any needle when the
     haystack ends within the first bytes after the strchr hit *)
  Definition ss_post (s:store) :=
    s R_SP = sp /\ s R_X30 = raddr /\ s R_X29 = x29 /\ ss_strs (s V_MEM64) /\
    ((∃ i, i + nl <= hl /\ matchat mem h n nl i /\ (∀ i', i' < i -> ¬ matchat mem h n nl i') /\ s R_X0 = h + i) \/
     (s R_X0 = 0 /\ ∀ i, i + nl <= hl -> ¬ matchat mem h n nl i)).

  (* tail call `b twoway_strstr` (0x15f6f4): needles of length >= 5; X0 = h + k is
     the first occurrence of the needle's first byte, X1 = n *)
  Definition ss_post_tw (s:store) :=
    s R_SP = sp /\ s R_X30 = raddr /\ s R_X29 = x29 /\ 5 <= nl /\ ss_strs (s V_MEM64) /\
    ∃ k, k + 4 <= hl /\ mem Ⓑ[h + k] = mem Ⓑ[n] /\ (∀ i, i < k -> mem Ⓑ[h + i] ≠ mem Ⓑ[n]) /\
         (∀ i, i < k -> ¬ matchat mem h n nl i) /\ s R_X0 = h + k /\ s R_X1 = n.

  (* common loop facts at window position i (i >= k, the strchr result) *)
  Definition ss_loop (m:memory) (i:N) :=
    i + nl <= hl + 1 /\ nilfree mem h (i + nl - 1) /\ (∀ i', i' < i -> ¬ matchat mem h n nl i') /\ ss_ag m.

  Definition ss_invs T (Inv Post: inv_type T) (NoInv:T) (s:store) (a:addr) : T :=
    match a with
    | 0x15f684 => Inv 3 (s R_X0 = h /\ s R_X1 = n /\ s V_MEM64 = mem /\ s R_SP = sp /\ s R_X30 = raddr /\ s R_X29 = x29)
    (* two-byte needle loop: ldrb w1,[x2] with x2 = h + i + 1 *)
    | 0x15f720 => Inv 3 (∃ i, nl = 2 /\ ss_loop (s V_MEM64) i /\ s R_X2 = h + i + 1 /\
                         s R_X0 = mem Ⓑ[h + i] * 2^8 + mem Ⓑ[h + i + 1] /\
                         s R_X3 = mem Ⓑ[n] * 2^8 + mem Ⓑ[n + 1] /\ s R_SP = sp ⊖ 32 /\ s R_X29 = sp ⊖ 32)
    (* three-byte needle loop: ldrb w1,[x2] with x2 = h + i + 2 *)
    | 0x15f768 => Inv 3 (∃ i, nl = 3 /\ ss_loop (s V_MEM64) i /\ s R_X2 = h + i + 2 /\
                         s R_X0 = mem Ⓑ[h + i] * 2^24 + mem Ⓑ[h + i + 1] * 2^16 + mem Ⓑ[h + i + 2] * 2^8 /\
                         s R_X5 = mem Ⓑ[n] * 2^24 + mem Ⓑ[n + 1] * 2^16 + mem Ⓑ[n + 2] * 2^8 /\
                         s R_SP = sp ⊖ 32 /\ s R_X29 = sp ⊖ 32)
    (* four-byte needle loop: ldrb w1,[x2] with x2 = h + i + 3 *)
    | 0x15f79c => Inv 3 (∃ i, nl = 4 /\ ss_loop (s V_MEM64) i /\ s R_X2 = h + i + 3 /\
                         s R_X0 = mem Ⓑ[h + i] * 2^24 + mem Ⓑ[h + i + 1] * 2^16 + mem Ⓑ[h + i + 2] * 2^8 + mem Ⓑ[h + i + 3] /\
                         s R_X3 = mem Ⓑ[n] * 2^24 + mem Ⓑ[n + 1] * 2^16 + mem Ⓑ[n + 2] * 2^8 + mem Ⓑ[n + 3] /\
                         s R_SP = sp ⊖ 32 /\ s R_X29 = sp ⊖ 32)
    | 0x15f68c | 0x15f7c0 => Post 3 (ss_post s)
    | 0x15f6f4 => Post 3 (ss_post_tw s)
    | _ => NoInv
    end.

  Definition invs T (Inv Post: inv_type T) (NoInv:T) (s:store) (a:addr) : T :=
    if a <? 0x15f684 then strchr_callees.invs (sp ⊖ 32) mc 0x15f6a8 h cc (sp ⊖ 32) T Inv Post NoInv s a
    else ss_invs T Inv Post NoInv s a.
  Definition exits3 := make_exits 3 ss_prog invs.
  Definition invs3 := make_invs 3 ss_prog invs.
  Definition exits2 := make_exits 2 ss_prog invs.
  Definition invs2 := make_invs 2 ss_prog invs.
End Invariants.
