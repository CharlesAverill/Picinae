(* memmove, all cases: one invariant family selected by the case (overlap / empty,
   disjoint n <= 128, disjoint n > 128).  Full header is in memmove_proof.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith Lia List.
Require Import Picinae_armv8.
From Grok.proofs Require Import memcpy_defs memcpy_large_defs memmove_defs.
Open Scope N.

(* true exactly when memmove does NOT tail-call memcpy: n = 0 or the areas overlap *)
Definition mv_overlapb (d src n : N) : bool := (n =? 0) || ((d <? src + n) && (src <? d + n)).

(* memmove's precondition (every case) *)
Definition memmove_pre (mem d src n sp raddr : N) (s:store) :=
  s R_X0 = d /\ s R_X1 = src /\ s R_X2 = n /\ s V_MEM64 = mem /\ s R_SP = sp /\ s R_X30 = raddr /\
  d + n < 2^64 /\ src + n < 2^64 /\ n < 2^62.

(* memmove's postcondition at every exit of every case (memcpy_post) *)
Definition memmove_post (mem d src n sp raddr : N) (s:store) := memcpy_post mem d src n sp raddr s.

Definition memmove_invs (mem d src n sp raddr : N) : trace -> option Prop :=
  if mv_overlapb d src n then mva_invs mem d src n sp raddr
  else if n <=? 128 then memcpy_invs mem d src n sp raddr
  else mcl_invs mem d src n sp raddr.

Definition memmove_exits (mem d src n sp raddr : N) : trace -> bool :=
  if mv_overlapb d src n then mva_exits mem d src n sp raddr
  else if n <=? 128 then memcpy_exits mem d src n sp raddr
  else mcl_exits mem d src n sp raddr.
