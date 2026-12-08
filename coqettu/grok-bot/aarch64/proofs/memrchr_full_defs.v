(* memrchr (both paths: NEON 16-byte blocks and scalar): precondition,
   postcondition and invariants for memrchr_full_proof.
   Model:   Written by Grok Bot (agent coqettu) and machine-checked by Rocq. *)
From Stdlib Require Import Utf8 NArith Lia List.
Require Import Picinae_armv8.
From Grok.lifted Require Import memrchr_armv8.
From Grok.lib Require Import GrokPilOpt GrokLaneW.
From Grok.proofs Require Import memrchr_defs.
Import ARM8Notations.
Open Scope N.

(* Read-only constants the NEON path loads (Ghidra addresses, .rodata of the binary), as
   far as the code uses them: the low 64-bit lane of 0x16ed20 (0), the tbl index vector at
   0x16ed30 (byte k = 15-k, reversing a block) and the low lane of 0x16ed40 (-16). *)
(* The program the proof steps: the lifted program after the certified ORR-fusion pass
   (GrokPilOpt.opt_prog orr_fuse); theorems are transferred back to memrchr_armv8. *)
Definition memrchr_opt := opt_prog orr_fuse memrchr_armv8.

Definition rodata_ok (m:memory) :=
  m Ⓠ[0x16ed20] = 0 /\ m Ⓧ[0x16ed30] = 0x000102030405060708090a0b0c0d0e0f /\
  m Ⓠ[0x16ed40] = 2^64 - 16.

(* After the four CMEQs of the NEON block (0x15e8cc): 32-bit lane i of v30/v29/v26/v31 is zero only
   if byte 15-i / 11-i / 7-i / 3-i of the block at b differs from the key cc (the block was
   byte-reversed by TBL and widened by ZIP1/ZIP2 before the compare). *)
Definition mf_lanes (m:memory) (b cc z30 z29 z26 z31:N) :=
  (lane 32 z30 0 = 0 -> m Ⓑ[b + 15] .& 255 ≠ cc) /\
  (lane 32 z30 1 = 0 -> m Ⓑ[b + 14] .& 255 ≠ cc) /\
  (lane 32 z30 2 = 0 -> m Ⓑ[b + 13] .& 255 ≠ cc) /\
  (lane 32 z30 3 = 0 -> m Ⓑ[b + 12] .& 255 ≠ cc) /\
  (lane 32 z29 0 = 0 -> m Ⓑ[b + 11] .& 255 ≠ cc) /\
  (lane 32 z29 1 = 0 -> m Ⓑ[b + 10] .& 255 ≠ cc) /\
  (lane 32 z29 2 = 0 -> m Ⓑ[b + 9] .& 255 ≠ cc) /\
  (lane 32 z29 3 = 0 -> m Ⓑ[b + 8] .& 255 ≠ cc) /\
  (lane 32 z26 0 = 0 -> m Ⓑ[b + 7] .& 255 ≠ cc) /\
  (lane 32 z26 1 = 0 -> m Ⓑ[b + 6] .& 255 ≠ cc) /\
  (lane 32 z26 2 = 0 -> m Ⓑ[b + 5] .& 255 ≠ cc) /\
  (lane 32 z26 3 = 0 -> m Ⓑ[b + 4] .& 255 ≠ cc) /\
  (lane 32 z31 0 = 0 -> m Ⓑ[b + 3] .& 255 ≠ cc) /\
  (lane 32 z31 1 = 0 -> m Ⓑ[b + 2] .& 255 ≠ cc) /\
  (lane 32 z31 2 = 0 -> m Ⓑ[b + 1] .& 255 ≠ cc) /\
  (lane 32 z31 3 = 0 -> m Ⓑ[b + 0] .& 255 ≠ cc).

(* After the load and TBL of the NEON block (0x15e8a4): byte k of v31 is byte 15-k of the block
   at b (TBL with the index vector 0x000102..0f reverses the 16 loaded bytes). *)
Definition mf_tbl (m:memory) (b z:N) :=
  lane 8 z 0 = m Ⓑ[b + 15] .& 255 /\
  lane 8 z 1 = m Ⓑ[b + 14] .& 255 /\
  lane 8 z 2 = m Ⓑ[b + 13] .& 255 /\
  lane 8 z 3 = m Ⓑ[b + 12] .& 255 /\
  lane 8 z 4 = m Ⓑ[b + 11] .& 255 /\
  lane 8 z 5 = m Ⓑ[b + 10] .& 255 /\
  lane 8 z 6 = m Ⓑ[b + 9] .& 255 /\
  lane 8 z 7 = m Ⓑ[b + 8] .& 255 /\
  lane 8 z 8 = m Ⓑ[b + 7] .& 255 /\
  lane 8 z 9 = m Ⓑ[b + 6] .& 255 /\
  lane 8 z 10 = m Ⓑ[b + 5] .& 255 /\
  lane 8 z 11 = m Ⓑ[b + 4] .& 255 /\
  lane 8 z 12 = m Ⓑ[b + 3] .& 255 /\
  lane 8 z 13 = m Ⓑ[b + 2] .& 255 /\
  lane 8 z 14 = m Ⓑ[b + 1] .& 255 /\
  lane 8 z 15 = m Ⓑ[b + 0] .& 255.

(* After the ZIPs of the NEON block (0x15e8bc, before the CMEQs): 32-bit lane i of v30/v29/v26/v31
   is byte 15-i / 11-i / 7-i / 3-i of the block at b, zero-extended (TBL reversed the block,
   ZIP1/ZIP2 with the zero vector v27 widened it). *)
Definition mf_zips (m:memory) (b z30 z29 z26 z31:N) :=
  lane 32 z30 0 = m Ⓑ[b + 15] .& 255 /\
  lane 32 z30 1 = m Ⓑ[b + 14] .& 255 /\
  lane 32 z30 2 = m Ⓑ[b + 13] .& 255 /\
  lane 32 z30 3 = m Ⓑ[b + 12] .& 255 /\
  lane 32 z29 0 = m Ⓑ[b + 11] .& 255 /\
  lane 32 z29 1 = m Ⓑ[b + 10] .& 255 /\
  lane 32 z29 2 = m Ⓑ[b + 9] .& 255 /\
  lane 32 z29 3 = m Ⓑ[b + 8] .& 255 /\
  lane 32 z26 0 = m Ⓑ[b + 7] .& 255 /\
  lane 32 z26 1 = m Ⓑ[b + 6] .& 255 /\
  lane 32 z26 2 = m Ⓑ[b + 5] .& 255 /\
  lane 32 z26 3 = m Ⓑ[b + 4] .& 255 /\
  lane 32 z31 0 = m Ⓑ[b + 3] .& 255 /\
  lane 32 z31 1 = m Ⓑ[b + 2] .& 255 /\
  lane 32 z31 2 = m Ⓑ[b + 1] .& 255 /\
  lane 32 z31 3 = m Ⓑ[b + 0] .& 255.

Section Invariants.
  Variables (lv sp mem raddr x19 x29 p c n : N).
  Definition mrf_pre (s:store) :=
    s R_X0 = p /\ s R_X1 = c /\ s R_X2 = n /\ s V_MEM64 = mem /\ s R_SP = sp /\ s R_X30 = raddr /\
    0 < p /\ p + n < 2^64 /\ (14 < n -> (p + n) mod 16 = 0 -> rodata_ok mem) /\
    s R_X19 = x19 /\ s R_X29 = x29.
  (* NEON loop head 0x15e890 (add x2,x2,#1): j blocks of 16 bytes below p+n have been
     searched without a match; X3 points at the next block. *)
  Definition mrf_vloop (s:store) :=
    ∃ j, 15 <= n /\ j <= (n - 15) / 16 /\ s R_X2 = j /\ s R_X4 = (n - 15) / 16 + 1 /\
         s R_X3 = p + n - 16 - 16 * j /\ s R_Z28 mod 2^64 = n - 16 * j /\
         s R_Z23 = 0x000102030405060708090a0b0c0d0e0f /\ s R_Z22 mod 2^64 = 2^64 - 16 /\
         s R_Z25 = c8 c << 96 .| (c8 c << 64 .| (c8 c << 32 .| c8 c)) /\ s R_Z27 = 0 /\
         s R_X0 = p /\ s R_X1 = c8 c /\
         0 < p /\ p + n < 2^64 /\ nomatch_above mem p (c8 c) (n - 16 * j) n /\
         s V_MEM64 = mem /\ s R_SP = sp /\ s R_X30 = raddr /\ s R_X19 = x19 /\ s R_X29 = x29.
  (* NEON block start 0x15e89c (ldr q31,[x3],#-16): as mrf_vloop after the loop test
     passed, so X2 = j+1 and block j lies inside the object. *)
  Definition mrf_vblock (s:store) :=
    ∃ j, 15 <= n /\ j < (n - 15) / 16 /\ s R_X2 = j + 1 /\ s R_X4 = (n - 15) / 16 + 1 /\
         s R_X3 = p + n - 16 - 16 * j /\ s R_Z28 mod 2^64 = n - 16 * j /\
         s R_Z23 = 0x000102030405060708090a0b0c0d0e0f /\ s R_Z22 mod 2^64 = 2^64 - 16 /\
         s R_Z25 = c8 c << 96 .| (c8 c << 64 .| (c8 c << 32 .| c8 c)) /\ s R_Z27 = 0 /\
         s R_X0 = p /\ s R_X1 = c8 c /\
         0 < p /\ p + n < 2^64 /\ nomatch_above mem p (c8 c) (n - 16 * j) n /\
         s V_MEM64 = mem /\ s R_SP = sp /\ s R_X30 = raddr /\ s R_X19 = x19 /\ s R_X29 = x29.
  (* NEON block after the load, 0x15e8a0 (tbl): the block (16 bytes at p+n-16-16j) is in v31,
     zero-extended; X3 has been decremented. *)
  Definition mrf_vld (s:store) :=
    ∃ j, 15 <= n /\ j < (n - 15) / 16 /\ s R_X2 = j + 1 /\ s R_X4 = (n - 15) / 16 + 1 /\
         s R_X3 = p + n - 32 - 16 * j /\ s R_Z28 mod 2^64 = n - 16 * j /\
         s R_Z23 = 0x000102030405060708090a0b0c0d0e0f /\ s R_Z22 mod 2^64 = 2^64 - 16 /\
         s R_Z25 = c8 c << 96 .| (c8 c << 64 .| (c8 c << 32 .| c8 c)) /\ s R_Z27 = 0 /\
         s R_X0 = p /\ s R_X1 = c8 c /\
         0 < p /\ p + n < 2^64 /\ nomatch_above mem p (c8 c) (n - 16 * j) n /\
         s R_Z31 = mem Ⓧ[p + n - 16 - 16 * j] /\
         s V_MEM64 = mem /\ s R_SP = sp /\ s R_X30 = raddr /\ s R_X19 = x19 /\ s R_X29 = x29.
  (* NEON block after the load and TBL, 0x15e8a4 (first zip): as mrf_vzip, with the reversed
     block in v31 (mf_tbl) in place of the widened lanes. *)
  Definition mrf_vtbl (s:store) :=
    ∃ j, 15 <= n /\ j < (n - 15) / 16 /\ s R_X2 = j + 1 /\ s R_X4 = (n - 15) / 16 + 1 /\
         s R_X3 = p + n - 32 - 16 * j /\ s R_Z28 mod 2^64 = n - 16 * j /\
         s R_Z23 = 0x000102030405060708090a0b0c0d0e0f /\ s R_Z22 mod 2^64 = 2^64 - 16 /\
         s R_Z25 = c8 c << 96 .| (c8 c << 64 .| (c8 c << 32 .| c8 c)) /\ s R_Z27 = 0 /\
         s R_X0 = p /\ s R_X1 = c8 c /\
         0 < p /\ p + n < 2^64 /\ nomatch_above mem p (c8 c) (n - 16 * j) n /\
         mf_tbl mem (p + n - 16 - 16 * j) (s R_Z31) /\
         s V_MEM64 = mem /\ s R_SP = sp /\ s R_X30 = raddr /\ s R_X19 = x19 /\ s R_X29 = x29.
  (* NEON block after the loads/TBL/ZIPs, 0x15e8bc (first cmeq): as mrf_vcmp, with the widened
     block bytes (mf_zips) in place of the compare results. *)
  Definition mrf_vzip (s:store) :=
    ∃ j, 15 <= n /\ j < (n - 15) / 16 /\ s R_X2 = j + 1 /\ s R_X4 = (n - 15) / 16 + 1 /\
         s R_X3 = p + n - 32 - 16 * j /\ s R_Z28 mod 2^64 = n - 16 * j /\
         s R_Z23 = 0x000102030405060708090a0b0c0d0e0f /\ s R_Z22 mod 2^64 = 2^64 - 16 /\
         s R_Z25 = c8 c << 96 .| (c8 c << 64 .| (c8 c << 32 .| c8 c)) /\ s R_Z27 = 0 /\
         s R_X0 = p /\ s R_X1 = c8 c /\
         0 < p /\ p + n < 2^64 /\ nomatch_above mem p (c8 c) (n - 16 * j) n /\
         mf_zips mem (p + n - 16 - 16 * j) (s R_Z30) (s R_Z29) (s R_Z26) (s R_Z31) /\
         s V_MEM64 = mem /\ s R_SP = sp /\ s R_X30 = raddr /\ s R_X19 = x19 /\ s R_X29 = x29.
  (* NEON block after the compares, 0x15e8cc (first orr): as mrf_vcheck without the X5 fact,
     plus the per-lane facts of the four compare results (mf_lanes). *)
  Definition mrf_vcmp (s:store) :=
    ∃ j, 15 <= n /\ j < (n - 15) / 16 /\ s R_X2 = j + 1 /\ s R_X4 = (n - 15) / 16 + 1 /\
         s R_X3 = p + n - 32 - 16 * j /\ s R_Z28 mod 2^64 = n - 16 * j /\
         s R_Z23 = 0x000102030405060708090a0b0c0d0e0f /\ s R_Z22 mod 2^64 = 2^64 - 16 /\
         s R_Z25 = c8 c << 96 .| (c8 c << 64 .| (c8 c << 32 .| c8 c)) /\ s R_Z27 = 0 /\
         s R_X0 = p /\ s R_X1 = c8 c /\
         0 < p /\ p + n < 2^64 /\ nomatch_above mem p (c8 c) (n - 16 * j) n /\
         mf_lanes mem (p + n - 16 - 16 * j) (c8 c) (s R_Z30) (s R_Z29) (s R_Z26) (s R_Z31) /\
         s V_MEM64 = mem /\ s R_SP = sp /\ s R_X30 = raddr /\ s R_X19 = x19 /\ s R_X29 = x29.
  (* NEON block test 0x15e8e0 (cbnz x5): block j (bytes [n-16j-16, n-16j)) has been
     loaded and X3 decremented; X5 = 0 iff no byte of the block matches (only the
     direction X5 = 0 -> no match is needed). *)
  Definition mrf_vcheck (s:store) :=
    ∃ j, 15 <= n /\ j < (n - 15) / 16 /\ s R_X2 = j + 1 /\ s R_X4 = (n - 15) / 16 + 1 /\
         s R_X3 = p + n - 32 - 16 * j /\ s R_Z28 mod 2^64 = n - 16 * j /\
         s R_Z23 = 0x000102030405060708090a0b0c0d0e0f /\ s R_Z22 mod 2^64 = 2^64 - 16 /\
         s R_Z25 = c8 c << 96 .| (c8 c << 64 .| (c8 c << 32 .| c8 c)) /\ s R_Z27 = 0 /\
         s R_X0 = p /\ s R_X1 = c8 c /\
         0 < p /\ p + n < 2^64 /\ nomatch_above mem p (c8 c) (n - 16 * j) n /\
         (s R_X5 = 0 -> nomatch_above mem p (c8 c) (n - 16 * j - 16) n) /\
         s V_MEM64 = mem /\ s R_SP = sp /\ s R_X30 = raddr /\ s R_X19 = x19 /\ s R_X29 = x29.
  (* scalar tail after the NEON loop, 0x15e8f8 (mov x0,x2): as mrc_loop with X3 = p-1. *)
  Definition mrf_tail (s:store) :=
    ∃ k, k <= n /\ s R_X2 = p + k - 1 /\ s R_X3 = p - 1 /\ s R_X1 = c8 c /\
         0 < p /\ p + n < 2^64 /\ nomatch_above mem p (c8 c) k n /\
         s V_MEM64 = mem /\ s R_SP = sp /\ s R_X30 = raddr /\ s R_X19 = x19 /\ s R_X29 = x29.
  Definition invs T (Inv Post: inv_type T) (NoInv:T) (s:store) (a:addr) : T :=
    match a with
    | 0x15e83c => Inv lv (mrf_pre s)
    | 0x15e890 => Inv lv (mrf_vloop s)
    | 0x15e89c => Inv lv (mrf_vblock s)
    | 0x15e8a0 => Inv lv (mrf_vld s)
    | 0x15e8a4 => Inv lv (mrf_vtbl s)
    | 0x15e8bc => Inv lv (mrf_vzip s)
    | 0x15e8cc => Inv lv (mrf_vcmp s)
    | 0x15e8e0 => Inv lv (mrf_vcheck s)
    | 0x15e8f8 => Inv lv (mrf_tail s)
    | 0x15e924 => Inv lv (mrc_loop sp mem raddr x19 x29 p c n s)
    | 0x15e948 => Post lv (mrc_post sp mem raddr x19 x29 p c n s)
    | _ => NoInv
    end.
  Definition memrchr_full_exits := make_exits lv memrchr_armv8 invs.
  Definition memrchr_full_invs := make_invs lv memrchr_armv8 invs.
End Invariants.
