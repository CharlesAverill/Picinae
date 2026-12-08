# Repairs: glibc 2.35 proofs (Examples/claude) → glibc 2.44 (Examples/claude_glibc_2_44)

Each 2.44 proof started as a copy of its 2.35 counterpart, made by
`repair/port_proof.py`. That script moves code addresses to the 2.44 lift and
records the move in the proof's REPAIR NOTES (logs: `repair/port_logs_*.txt`).
Every change made after that by hand is described in the proof's
`Hand changes:` paragraph. This file collects those paragraphs; the proof
files are authoritative.

Binary: Ubuntu 26.10 libc6 2.44-1ubuntu2, lifted with Ghidra 12.1 and the l35
pcode2coq patch. See each proof's PROVENANCE block.

## Status

* 81 proofs, all checked by Rocq (`repair/build.sh`) in a full rebuild
  without DEV. Most build at the 8 GB cap. lfind, strsep and
  pthread_mutex_lock need `CAP=13000000`. strcmp_avx2 takes about 65 minutes;
  most of that is its seven `prove_noassign` runs (memory and six
  callee-saved registers).
* Admitted, each with a note in the file:
  * div, rand_r, isinfl, memset_avx2, pthread_mutex_lock: QED-SLOW. The
    tactics finish, but the kernel check at Qed does not finish in the time or
    memory limit (mutex: over 13 GB).
  * memmove_avx_nt: the 2.35 file was already Admitted.
* Scope reduction: swab is proved for the scalar path only
  (precondition `swab_len n <= 6`). The 2.44 vector paths are cut with a
  `False` invariant. See its notes.
* Spec changes are compared in `repair/POSTCONDITIONS.md`.

## Proofs with no hand changes (38)

These needed only the mechanical address move done by repair/port_proof.py:

* `amd64___sigismember_proof.v`
* `amd64___strcspn_c1_proof.v`
* `amd64___strspn_c1_proof.v`
* `amd64_abs_proof.v`
* `amd64_cfgetospeed_compat_proof.v`
* `amd64_cfmakeraw_proof.v`
* `amd64_copysign_proof.v`
* `amd64_finitel_proof.v`
* `amd64_gnu_dev_major_proof.v`
* `amd64_gnu_dev_makedev_proof.v`
* `amd64_gnu_dev_minor_proof.v`
* `amd64_htonl_proof.v`
* `amd64_htons_proof.v`
* `amd64_insque_proof.v`
* `amd64_isinf_proof.v`
* `amd64_isinff_proof.v`
* `amd64_isnan_proof.v`
* `amd64_isnanf_proof.v`
* `amd64_labs_proof.v`
* `amd64_lcong48_r_proof.v`
* `amd64_ldiv_proof.v`
* `amd64_mbsinit_proof.v`
* `amd64_memcpy_proof.v`
* `amd64_memmove_avx_proof.v`
* `amd64_pthread_equal_proof.v`
* `amd64_rand_r_proof.v` (Admitted: QED-SLOW, see the note at the end of the proof)
* `amd64_remque_proof.v`
* `amd64_sigabbrev_np_proof.v`
* `amd64_sigaddset_proof.v`
* `amd64_sigandset_proof.v`
* `amd64_sigdelset_proof.v`
* `amd64_sigdescr_np_proof.v`
* `amd64_sigemptyset_proof.v`
* `amd64_sigfillset_proof.v`
* `amd64_sigismember_proof.v`
* `amd64_sigorset_proof.v`
* `amd64_srand48_r_proof.v`
* `amd64_toascii_proof.v`

## Proofs with hand changes (43)

### `amd64___strcspn_c2_proof.v`

full rewrite of the invariants and the proof script; the spec (postcondition, avoids) is unchanged. 2.44 compiles a different loop: it tests each byte against both rejects first (SETNZ, TEST) and against NUL second, keeps the index in RAX (2.35: R8) and the rejects in R8D/R9D, and has three RETs.
* exits: 0x1bbb57 (s[0] = 0), 0x1bbb80 (reject found), 0x1bbb88 (later NUL), all with the old postcondition.
* loop invariant at 0x1bbb64 (the old offset 33 is not mapped): R8 = c1, R9 = c2, c1, c2 < 2^32, and avoids m p c1 c2 (RAX + 1).
* new tactic disj closes a disjunction of (possibly flipped) equations.
* proof: case split on the comparisons in the branch conditions, then avoids_le / avoids_snoc as in 2.35.

### `amd64___strpbrk_c2_proof.v`

2.44 copies c2 to ECX at entry (MOV ECX,EDX) and loads the bytes into EDX (2.35: bytes in ECX, c2 kept in EDX).
* loop invariant: the old offset 32 (not mapped) becomes 0x1bbd38; it states s R_RCX mod 2^32 = c2 and s R_RDX = sx (m Ⓑ[p ⊕ k]) (2.35: RDX and RCX).
* entry case, loop-entry goal: the register facts are closed by `first [assumption | rewrite N.mod_mod by discriminate; assumption]` (RCX holds RDX mod 2^32).
* the rest of the script is unchanged.

### `amd64___strspn_c2_proof.v`

2.44 copies c2 to ECX at entry (MOV ECX,EDX) and loads each later byte into EDX (2.35: byte in ECX, c2 kept in EDX).
* invariant at 0x1bbc80: s R_RCX mod 2^32 = c2 replaces s R_RDX mod 2^32 = c2; the script is unchanged.

### `amd64_a64l_proof.v`

2.44 keeps the running value in ECX/EAX (2.35: ECX/EDX, with the copy in R8D now in EDX), selects the last digit with CMOVNZ instead of a branch, and returns 0 for a bad first digit as a plain 0 (XOR EDX,EDX).
* invariants: the old offsets 1381735 and 1381797 (not mapped) become 0x146df7 and 0x146e33; digit_inv for k = 2 and k = 4 uses R_RAX instead of R_RDX; the comment on digit_inv is updated.
* digit 0 stop case: `apply (eq_trans (y := 0 mod 2^32)); [reflexivity|]` replaces `rewrite <- (N.mod_0_l (2^32)) at 1`.
* the rest of the script, the table check and the spec are unchanged.

### `amd64_bsearch_proof.v`

full rewrite of the invariants and the proof script; the result spec (result_ok: a matching element, or NULL and no match) and the comparator contract are unchanged. 2.44 compiles a different loop: it builds a frame pointer, pushes all six callee-saved registers, spills key and compar to [RBP-0x38] / [RBP-0x40] (the call is CALL [RBP-0x40]), and keeps the window as a base element pointer R12 = elt lo and a count R14 = n (2.35: lo/hi indices), with mid = n >> 1 and the right window (n - 1) >> 1.
* RET_SITE: 1324761 -> 0x14731a (the return address of CALL [RBP-0x40]).
* outside: the frame is 80 bytes (2.35: 64); frame_ok holds the compar and key spills and the six saved registers.
* loop invariant at 0x147300 (the 2.35 cut 1324731 is not mapped): exists lo n, RSP = sp-72, RBP = sp-8, R12 = elt lo, R13 = size, R14 = n, 0 < n, lo + n <= nmemb, everything below lo compares positive and everything in [lo+n, nmemb) compares negative.
* the theorem drops the 2.35 bound on nmemb (NMB): the 2.44 loop never forms lo + hi, so no overflow bound is needed.
* new lemmas elt_add, half_lt, half_sum, elt_succ (window arithmetic).

### `amd64_cfgetispeed_compat_proof.v`

the 2.44 code is MOVZX EAX,word ptr [RDI+0xa]; AND EAX,0x100f (2.35 tested IBAUD0 in c_iflag, then masked c_cflag).
* cfispeed rewritten: m Ⓦ[p ⊕ 10] .& 0x100f.
* proof tail: `rewrite getmem_mod_l, N.add_comm` (no branch).
* SEMANTICS and INPUT/OUTPUT text rewritten.

### `amd64_cfsetispeed_compat_proof.v`

full rewrite of the spec and proof script; the 2.44 code is new apart from the error path. The 2.44 code: if speed & ~CBAUD (0xffffeff0) <> 0, EINVAL; else look the code up in a 32-entry int table at 0x2dde00, index (speed >> 12) << 4 | (speed & 15); entry -1 (BOTHER, 0x1000) -> EINVAL; else store the entry (the rate in bits/s) and update c_cflag. The table bytes were read from the lifted binary (Ghidra project).
* cfsetispeed_post: the n = 0 (IBAUD0) case is gone; success needs code_ok n and a table entry <> -1, stores the entry in c_ispeed and n << 16 in the CIBAUD bits of c_cflag; c_iflag is not written.
* proof script rewritten (same shape as cfsetospeed), with the new lemma cflag_hi_mod in amd64_termios.v for the shifted dword store.
* SEMANTICS and INPUT/OUTPUT text rewritten.

### `amd64_cfsetospeed_compat_proof.v`

full rewrite of the spec and proof script; the 2.44 code differs (13 of 17 old instructions survive only in the error path). The 2.44 code: if speed & ~CBAUD (0xffffeff0) <> 0, EINVAL; else look the code up in a 32-entry int table at 0x2dde00, index (speed >> 12) << 4 | (speed & 15); entry -1 (BOTHER, 0x1000) -> EINVAL; else store the entry (the rate in bits/s) and update c_cflag. The table bytes were read from the lifted binary (Ghidra project).
* cfsetospeed_post: speed_ok n is replaced by code_ok n plus "table entry <> -1", and c_ospeed gets the table entry instead of n.
* proof script rewritten for the three paths (BOTHER, valid, invalid), with new helper lemmas in amd64_termios.v (baud_load, inc_wrap, mod16_32) and the table lemma baud_slot_table.
* amd64_termios.v: errno_slot moved 0x319e10 -> 0x317de8 (2.44 GOT).
* SEMANTICS and INPUT/OUTPUT text rewritten.

### `amd64_copysignf_proof.v`

2.44 replaces MOVSS XMM3,[0x2cc880]; ANDPS; ANDNPS; ORPS by ANDPS XMM0,[0x2eac40]; ANDPS XMM1,[0x2eac50]; ORPS XMM0,XMM1.
* precondition MK (m Ⓓ[0x2cc880] = 0x7fffffff) replaced by MK1: m Ⓓ[0x2eac40] = 0x7fffffff and MK2: m Ⓓ[0x2eac50] = 0x80000000. The two 16-byte masks were read from the lifted binary in the Ghidra project: ff ff ff 7f 00.. and 00 00 00 80 00.. (12 zero bytes each).
* proof tail: rewrite MK1, MK2; y .& 0x80000000 is now literal, so the N.lnot/land_comm steps are gone.
* SEMANTICS, Input and Output text updated (the upper bits of the result are now zero, not y's).

### `amd64_div_proof.v` (Admitted)

2.44 packs quotient and remainder with SHL RDX,0x20; OR RAX,RDX (2.35: MOVD XMM0,EAX; MOVD XMM1,EDX; PUNPCKLDQ; MOVQ RAX,XMM0), so after stepping the high half is read from lo .| (hi << 32) mod 2^64 instead of ((hi << 32) .| lo) mod 2^64. Added lemma packed_hi_r (the mirrored form of amd64_common's packed_hi) and used it in place of packed_hi, with its side conditions tried as (apply mp2_mod_lt || reflexivity). Spec unchanged. STATUS: div_correct is Admitted (QED-SLOW, see the note at its end): the tactics succeed but the kernel check of the new instruction sequence does not finish in ~10 minutes.

### `amd64_ffs_proof.v`

in 2.44 BSF EAX,EDI comes before MOV EDX,0xffffffff (2.35: after it). The invariant at the BSF (2.35: offset 9) moved to 0x1b8704 and lost its conjunct s R_RDX = 4294967295, which no longer holds there (the MOV is now stepped after the BSF); its proof case destructs [X RSP] instead of [X [RSP RDX]], and the two `simpl (9 + 3)` (address after the BSF) became `simpl (0x1b8704 + 3)`. Spec, postcondition and the rest of the proof are unchanged.

### `amd64_ffsl_proof.v`

2.44 computes ffsl as BSF RDI,RDI; MOV RAX,-1; CMOVZ RDI,RAX; LEA EAX,[RDI+1] (2.35: MOV EDX,-1; BSF RAX,RDI; CMOVZ RAX,RDX; ADD EAX,1). The invariant at the BSF (2.35: offset 9) moved to 0x1b8724 and lost its conjunct s R_RDX = 4294967295 (the -1 is now loaded after the BSF and stepped); its proof case destructs [X RSP] instead of [X [RSP RDX]], and the two `simpl (9 + 4)` became `simpl (0x1b8724 + 4)`. Everything else, including the BSF loop argument, is unchanged and goes through as is.

### `amd64_finite_proof.v`

2.44 reads XMM0 with MOVQ RAX,XMM0; AND RAX,RDX (2.35: MOVQ [RSP-8],XMM0; MOV RAX,RDX; AND RAX,[RSP-8]), so the function no longer writes the red zone. The memory conjunct of the exit invariant (and the Output/SEMANTICS text) changed from m [Ⓠ rsp ⊖ 8 := x] to m. Proof script unchanged.

### `amd64_finitef_proof.v`

2.44 reads XMM0 with MOVD EAX,XMM0; AND EAX,0x7f800000 (2.35: MOVD [RSP-4],XMM0; MOV EAX,0x7f800000; AND EAX,[RSP-4]), so the function no longer writes below RSP. The memory conjunct of the exit invariant (and the Output/SEMANTICS text) changed from m [Ⓓ rsp ⊖ 4 := x] to m. Proof script unchanged.

### `amd64_inet_lnaof_proof.v`

2.44 swaps a copy (MOV EAX,EDI; BSWAP EAX) and keeps h = ntohl32 x in EAX, where 2.35 swapped EDI in place; the class-C byte is x >> 24 (SHR EDI,0x18) instead of the low byte of h (MOVZX EDI,DIL).
* invariants at the old offsets 6, 10, 40 (not mapped) replaced by 0x24e1e8 (RAX = h, RDI mod 2^32 = x), 0x24e1ec (same, bit 31 set) and 0x24e208 (RAX = h, bit 31 clear); the later ones are unchanged.
* new lemma shr24_ntohl: x >> 24 = ntohl32 x .& 255 for x < 2^32.
* proof: the BSWAP case takes three steps; the candidate case rewrites with shr24_ntohl; the other cases are as in 2.35.

### `amd64_inet_makeaddr_proof.v`

2.44 builds the result in EAX from a copy of EDI and selects the last two classes with CMOVA, computing net | host as OR ESI,EDI (2.35: OR EAX,ESI with EAX = net, and a branch).
* proof: before the bswap_bytes step, rewrite with N.lor_comm on RSI .| RDI (the last case's operand order); spec and the rest of the script are unchanged.

### `amd64_inet_netof_proof.v`

2.44 swaps a copy (MOV EAX,EDI; BSWAP EAX) and keeps h = ntohl32 x in EAX (2.35 swapped EDI in place); the candidates are h >> 8 in EAX and h >> 16 in EDX with CMOVZ (2.35: EDI, EAX, CMOVNZ); the class-A result is the low byte of x (MOVZX EAX,DIL) instead of h >> 24.
* invariants at the old offsets 6, 10, 26, 32, 40 (not mapped) replaced by 0x24e4e8, 0x24e4ec, 0x24e510, 0x24e4fc, 0x24e502 with the 2.44 registers (RAX/RDX/RCX instead of RDI/RAX/RDX).
* new lemma low8_ntohl: x mod 2^8 = ntohl32 x >> 24 for x < 2^32, used in the class-A case; the BSWAP case takes three steps.

### `amd64_isascii_proof.v`

2.44 tests EDI with CMP EDI,0x7f; SETBE AL (2.35: AND EDI,0xffffff80; SETZ AL). After stepping, the result is (EDI <? 127) .| (EDI =? 127) instead of (EDI .& 0xffffff80 =? 0). Added lemma setbe127 (that disjunction is EDI <? 128) and the final rewrite uses it in place of land_mask7 (kept, now unused). Spec and the rest unchanged.

### `amd64_isinfl_proof.v` (Admitted)

2.44 builds a frame (PUSH RBP; MOV RBP,RSP; MOV RSI,[RBP+0x10]; MOVSX EDX,word ptr [RBP+0x18]; POP RBP) where 2.35 read [RSP+8] and the qword [RSP+0x10] directly, and some ALU instructions are reordered.
* exit invariant: memory is now m [Ⓠ rsp ⊖ 8 := rbp] (the pushed RBP) and RBP = rbp is added; the entry invariant and the theorem take the new parameter rbp (hypothesis RBP: s R_RBP = rbp).
* new lemma frame_w16: the exponent word read at rsp ⊖ 8 ⊕ 24 through the pushed slot is m Ⓦ[16 + rsp]; the proof asserts rsp < 2^64 and rewrites with it after `repeat x64_step`.
* the isinfl_bits step is instantiated with the word m Ⓦ[16 + rsp] (the 2.35 code read the qword m Ⓠ[16 + rsp] and took its low 16 bits).
* isinfl_preserves_callee_saved: RBP dropped from the noassign list (POP RBP assigns it); RBP = rbp at the exit is in isinfl_correct.
* Admitted as in the 2.35 proof (QED-SLOW; the tactics finish in ~25 s).
* Output text below updated.

### `amd64_isnanl_proof.v`

2.44 builds a frame (PUSH RBP; MOV RBP,RSP; loads via [RBP+0x10], [RBP+0x18]; POP RBP) where 2.35 read [RSP+8] directly.
* exit invariant: memory is now m [Ⓠ rsp ⊖ 8 := rbp] (the pushed RBP in the red zone below the return address) and RBP = rbp is added; the entry invariant and the theorem take the new parameter rbp (hypothesis RBP: s R_RBP = rbp); the proof destructs [MEM [RSP RBP]] and ends with `repeat split` instead of `split; reflexivity || assumption`.
* isnanl_preserves_callee_saved: RBP dropped from the noassign list (POP RBP assigns it); RBP = rbp at the exit is now part of isnanl_correct instead.
* Output text below updated.

### `amd64_lfind_proof.v`

port to the 2.44 frame and register assignment; the result spec (result_ok, the comparator contract) is unchanged. 2.44 adds a frame pointer (RBP is pushed first), subtracts 0x18 (2.35: 8), spills size to [RBP-0x38] = sp-64, and keeps the element pointer in RBX, the index in R15, nmembp in R12, compar in R13 and key in R14.
* RET_SITE: 2231654 -> 0x2362e6.
* outside: the frame is 80 bytes (2.35: 64); frame_ok adds size at sp-64 and lists the six saved registers in the 2.44 push order.
* NOV (precondition): *nmembp lies outside the 80-byte frame (2.35: 64).
* loop invariant at 0x2362dd: RSP = sp-72, R14 = key, R13 = C, R12 = nmembp, RBP = sp-8, R15 = i, RBX = elt i.
* frame lemmas: outside_setmem8 and nmemb_frame take offsets up to 80; slot64_frame becomes slot80_frame (the CALL's slot is at sp-80).
* slot_nov is now slot_disj (two slots at different offsets below sp do not overlap, as in amd64_lsearch_proof.v), and frame_read only rewrites slot reads.
* loop case: the size spill is read through F0; the "i+1 < nmemb" step comes from the JNC condition via I1 (2.35 used an auto-named hypothesis).
* BUILD: this file needs about 14 GB (ulimit -v 14000000); with 7 GB it runs out of memory in the entry case.

### `amd64_lsearch_proof.v`

port to the 2.44 frame and register assignment; the spec (result_ok, the comparator and memcpy contracts, the preconditions) is unchanged. 2.44 adds a frame pointer (RBP is pushed first), keeps the element pointer in R15, the index in R14, key in R13, size in R12 and nmembp in RBX, spills base to [RBP-0x40] = sp-72 and compar to [RBP-0x38] = sp-64, and calls the comparator through CALL [RBP-0x38]. The frame stays 80 bytes.
* RET_CMP: 2231505 -> 0x236255; RET_MEMCPY: 2231551 -> 0x236286 (also the Post 1 key and the return address in M1).
* slots: the six saved registers in the 2.44 push order, plus compar = C at sp-64 and base at sp-72.
* loop invariant at 0x23624c: RSP = sp-72, R13 = key, R12 = size, RBX = nmembp, RBP = sp-8, R14 = i, R15 = elt i.
* invariant at 0x23627e: RBX = nmembp and RBP = sp-8 (2.35: RBP = nmembp).
* loop case: rewrite FC turns the CALL [RBP-0x38] target into C before the call; the found-but-past-the-end case is refuted from the JNC condition (N.ltb_ge); the append case gets RSP from rsp80.
* memcpy case: G1-G6 read the slots in the new order; the ++*nmembp goes through RBX.

### `amd64_memccpy_proof.v`

2.44 is built with frame pointers. The prologue is PUSH RBP; MOV RBP,RSP; PUSH R13; PUSH R12; PUSH RBX; SUB RSP,8, so the frame is 48 bytes (2.35: 32), and dest, n and src are kept in R12, R13 and RBX (2.35: R13, R12, RBP).
* spec: fr sp = sp - 48; DSTF requires dest outside the 56 bytes from sp-48 (2.35: 40 from sp-32); the header text says so.
* invariant at 0x1b8796 (the old 0x1a9bf6 is not mapped): RSP = sp-40, R12 = dest, R13 = n, RBX = src, RBP = sp-8, and the four saved slots sp-8 .. sp-32.
* RET_MEMCHR / RET_MEMCPY = 0x1b8767 / 0x1b879e.
* frame lemmas take 8 <= x <= 48 (slot_in40 renamed slot_in56, rsp_back is sp-48+8 = sp-40, slot_not_dst / getmem8_copied use 56); the script reads four saved slots (G1-G4) instead of three.

### `amd64_memcpy_loops_proof.v`

the dispatch case only; the spec is unchanged. 2.44 tests n against the quadword at 0x31f298 before the 4K-aliasing test, and its non-temporal entry at 0x1c22e0 re-reads that quadword and jumps back to the aliasing test (JC 0x1c21cc) when n is below it. Stepping the dispatch therefore gives seven goals instead of five:
* a refutation of the two paths through that JC (the JA to 0x1c22e0 was taken, so the bit arithmetic in BC0 is nonzero), as in amd64_memmove_avx_loops_proof.v;
* the non-temporal False goal is closed from BC1 (n <? T = false), BC0 (n <> T) and THR, where 2.35 used BC0 alone.

### `amd64_memmove_avx_loops_proof.v`

2.44 re-reads the non-temporal threshold after the JA at the dispatch (MOV R11,[0x31f298]; CMP RDX,R11; JC back to the 4K-alias test), so the dispatch case gets two more paths, through that JA.
* dispatch case: one added line refutes them: the JA is taken only when n > T, which contradicts THR2.
* the rest of the script is unchanged.

### `amd64_memmove_avx_nt_proof.v` (Admitted)

the 2.35 file ends memmove_avx_correct_nt with Admitted (and one lemma is Admitted); this port keeps that status and changes only:
* the Some False list: 731 -> 0x29c95b (the unmapped code address).
* new precondition THR4: m Ⓠ[0x31f298] <= n. 2.44 compares n with this quadword again at 0x29c9a0, just before the non-temporal loop, and jumps away (JC 0x29c7d1, a False cut) when n is below it. The header's PRECONDITIONS list says so.
* dispatch case: THR4 is kept, abstracted like THR1/THR3 (set (T4 := m Ⓠ[0x31f298])), and refute THR4 closes the new branch.

### `amd64_memmove_avx_rep_proof.v`

in 2.44 the stop-threshold JNC jumps to 0x29c9a0, where the non-temporal path re-reads its threshold (2.35: offset 800, a CMP against the REP MOVSB threshold). The flag test reads the byte at 0x31f280 (2.35: the dword at 0x321598).
* invariants: the unreachable cut point 800 (not mapped) becomes 0x29c9a0; without it the path runs on into the copy loops.
* header text: the flag byte address. The script is unchanged.

### `amd64_memset_avx2_proof.v` (Admitted)

the 2.44 code changes the small sizes and the loop alignment and adds a non-temporal path, so the proof script was repaired by hand:
* the small sizes (n < 32) are now a chain of signed compares of EDX with 16, 8, 4 and 1 that returns from five new RETs (0x29d17e, 0x29d18a, 0x29d19a, 0x29d1aa, 0x29d1bc); added these to the exits and invariants, and lemmas sge_iff/slt_iff (with Ltac sge_norm) for the lifted SF = OF branch conditions;
* the 4x32 loop now starts at d + 128 rounded down to a multiple of 32 (2.35: 64): land_align64 became land_align32 and the entry witness uses it; the loop invariant is unchanged;
* new non-temporal path (n at or above m Ⓠ[0x31f290]): new invariant at its loop head 0x29d1d0, with lemmas lor_ones_eq and lor31_eq for the (d OR 31) + 1 start, proved like the 4x32 loop with fil_chain/fil_equiv/fil_filled;
* new precondition NTT: 0x4040 <= m Ⓠ[0x31f290], so that the non-temporal path's head and tail stores stay in d..d+n-1; the postcondition is unchanged;
* two lia calls ran out of memory in large contexts; the unused models and NTT hypotheses are cleared before them. The tactic proof closes every goal, but Qed did not finish within 31 minutes, so the theorem is left Admitted (QED-SLOW, see the end of the file), as the 2.35 proof was.

### `amd64_pthread_mutex_lock_proof.v` (Admitted)

full rewrite of the invariants and the proof script for the 2.44 code; the specification changes only where the code does:
* lock_ok's first case is now "typ & 0x7f = 0, or error-check not owned by the caller" (2.35: "kind = typ & 0x17f = 0, ..."). 2.44 removed lock elision, so a kind-0x100 mutex takes the normal path; the 2.35 precondition on __pthread_force_elision (and the elision global's frame disjointness) is dropped. The other lock_ok cases and the postcondition at the RETs are unchanged;
* the frame: 2.44 pushes RBP and uses it as frame pointer, so the body invariants (frame) record RSP = sp - 24, RBP = sp - 8 and the saved RBP at sp - 8, and the theorem takes RBP's bound (RBPB) in place of RBX's; saved5 covers the other callee-saved registers;
* new cut points for the 2.44 control flow: the kind dispatch (0x1a73d0), the recursive-not-owner path (0x1a7410), one before each of the three __lll_lock_wait calls (0x1a73f8, 0x1a746d, 0x1a75ea), the adaptive spin heads (0x1a74e0, 0x1a751a, 0x1a7532, 0x1a753d, 0x1a75d9, and 0x1a759c, 0x1a75b9, 0x1a75c4 with R10 = 1), and the lock-taken points (0x1a738c, 0x1a7440, 0x1a755a, 0x1a7492); lock_wait_contract names the three 2.44 return sites;
* lemmas: the frame-slot lemmas take the slot width as a parameter (nov_*_slot, slot_disj); new msub8_add8, tid_norm, post_pre and tid_eqt; the closing steps for the lock-taken and dispatch cases follow the 2.35 scripts (fin_agree2, inc32_zero);
* the theorem holds 19 segments; Optimize Proof/Optimize Heap between segments keeps the build under the 13 GB cap.

### `amd64_pthread_mutex_unlock_proof.v`

full rewrite of the main theorem's invariants and proof for the 2.44 code; the callee contract shape and the non-vacuity theorem are kept.
* unlock_ok: every case tests typ & 0x7f (2.44 has no elision kind, so the 2.35 "typ & 0x17f = 0" case and the elision tail call are gone).
* P_WAKE = 0x1a0620, RET_WAKE = 0x1a8d7a, entry 0x1a8d20.
* 2.44 pushes RBP (MOV RBP,RSP; SUB RSP,0x10) before the release and returns with LEAVE. New preconditions NOVM and NOVT: the mutex and the TID word lie outside the 32 bytes below sp, so their reads see through the saved-RBP store (rd_push, with win_nov, slot_in_win, tid_nov).
* the cut before the wake call is at 0x1a8d71 (MOV [RBP-8],RDI): it carries the saved RBP at sp-8, RSP = sp-24 and RBP = sp-8, and the memory only agrees with the released one outside the frame.
* the Post at the RETs (0x1a8d61, 0x1a8dd2) states the memory up to agreement outside [sp-32, sp); unpush drops the frame stores and slot_rd reads the saved RBP through the mutex stores.
* entry: 26 paths (2.35: 27), closed by ret_tac / cut_tac; uok_close matches hypotheses syntactically (with assumption, the kind-3 wake path ran out of memory comparing memory reads).
* wake case: the spill and the return address are inside the frame (agree_setwin twice); RBP comes back from sp-8 by LEAVE.

### `amd64_seed48_proof.v`

* Lift: the 2.44 lift of seed48 alone did not contain the callee; seed48_r (0x14c040, identical code to 2.35) was lifted with lifter/lift.ps1 and merged in with lifter/merge_lifts.py, as the 2.35 lift had both. The port was then rerun against the merged lift.
* 2.44's seed48 saves RBP (PUSH RBP; MOV RBP,RSP; ... POP RBP) instead of SUB/ADD RSP,8. The seed48 invariants take a new parameter rbp (entry: RBP = rbp; exit: RBP = rbp), the exit memory is seed48r_mem (mem [Ⓠ sp ⊖ 8 := rbp] [Ⓠ sp ⊖ 16 := 0x14c034]) seed D (the pushed RBP and the 2.44 return address), and the precondition NO covers both stack slots: ~ overlap 64 D 24 (sp ⊖ 16) 16.
* new lemmas nov_split and slots_nov; the proof takes 5 steps to the CALL, instantiates the callee family with (rbp := rbp), and reads the saved RBP back through seed48_r's stores for the POP.
* seed48_preserves_callee_saved: RBP dropped (POP RBP assigns it); RBP is restored per seed48_correct.
* Precondition/Output/Frame text below updated.

### `amd64_sigisemptyset_proof.v`

the 2.35 code tested the dword at set (MOV EDX,[RDI]; TEST EDX,EDX); 2.44 tests the qword (CMP qword ptr [RDI],0).
* postcondition: RAX = (if m Ⓠ[set] =? 0 then 1 else 0) instead of m Ⓓ[set].
* proof tail: `rewrite setmem_mod_l` became `try rewrite setmem_mod_l` (the 2.44 errno address fs + m Ⓠ[errno_slot] carries no mod).
* the 2.35 bug theorems (low_word, sigisemptyset_ignores_rt_signals, sigisemptyset_rtmin_counterexample, sigisemptyset_sound_low) no longer describe the code; they are replaced by sigisemptyset_meets_spec (the result is 1 iff the set is empty, all 64 signals).
* SEMANTICS and Output/Spec text updated.

### `amd64_strchr_avx2_proof.v`

the 2.44 code differs from 2.35 after the first block, so the proof script was repaired by hand, keeping the 2.35 invariant and its lemmas:
* the four-block path: 2.44 reads the blocks at (s OR 31) + 1 + 32i and finds the hit index with BSF, not TZCNT; added the BSF stepping (bsf32 statement and its exec lemma) and the address facts (1 + p + o) mod 2^64 = (p + (o + 1)) mod 2^64 and the +33/+65/+97 variants;
* the loop entry: 2.44 computes the first loop address as (s OR 31) + 1 OR 127 (INC RDI; OR RDI,0x7f) and adds 128 after the loads (SUB RDI,-0x80); added lemma lor127 (d OR 127 = d - d mod 128 + 127) and the new existential witness for the loop invariant;
* the loop exit: 2.44 takes block 0's and block 1's masks from their own VPMINUB results (not the VPMINUB of the two) and gets blocks 2 and 3 from the combined mask, so the block 1/2/3 cases now use zb_none/pmin_none2 on the separate results and msk_hspec for block 1; the block offsets are shifted by one (o + 1, o + 33, ...). The specification, invariant set and postcondition are unchanged.

### `amd64_strcmp_avx2_proof.v`

the 2.44 first-block code differs from 2.35 (the continue mask above instead of the stop mask, and a new page test), so the proof script and its mask lemmas were rewritten; the specification, invariant set and postcondition are unchanged:
* the stop-mask lemmas (sspec, sspec_build, sspec_first) were replaced by cspec (the continue mask), cspec_build (VPCMPEQB, VPCMPEQB with zero, VPANDN, VPMOVMSKB), cspec_first and inc_tz (INC then TZCNT gives the index of the first clear bit); helpers byte_getmem_mod, bit7_if, testbit_byte7 and byte0;
* TZCNT ECX,ECX is stepped with tzcnt32_cc_stmt/tzcnt32_cc_exec, a copy of amd64_avx2.v's tzcnt32_exec with RCX in place of RAX;
* the page test: page_shl ((p | q) << 20 mod 2^32 <= 0xf8000000) and page_jump (so the JA is not taken) replace page_test0;
* the stepping dispatch (sc_simd) names the 2.44 SIMD addresses.

### `amd64_strcspn_generic_proof.v`

full rewrite. 2.44 replaces __strcspn_sse2 with the generic C strcspn, so only the specification (cspn) and the overall table design carry over.
* frame: PUSH RBP; MOV RBP,RSP; SUB RSP,0x120. The canary from FS:[0x28] is at sp-16, the table at sp-280, the spill of s at sp-288 and the strchrnul return address at sp-304. The window is 304 bytes (2.35: 256), so SFS/SFR take 304, and the new precondition NOVC puts the canary outside the frame.
* a short reject (reject[0] = 0 or reject[1] = 0) calls strchrnul. This adds subroutine 0 (Inv at 0x128580, Post at the return address 0x1cf987) and the hypothesis SCN: strchrnul_contract, in the style of amd64_memccpy_proof.v. Lemmas cspn_one and rd_prefix turn strchrnul's result into cspn.
* table entries are 0 or 1 (2.35: table[c] = c). tbl_ok is restated, and tbl_upd1, tbl_zero (the 16 MOVAPS stores) and tbl01 are new.
* invariants: 0x1cf978 (before the call), 0x1cf860 (entering reject[j]), 0x1cf900 (the aligned scan from s & -4, after s[0..3]).
* the stack-protector exit (JNZ to 0x1cf990) is refuted by canary_ok/can_ref: the frame does not overlap FS:0x28.
* the Post at the RET also states RBP = rbp and saved5 (RBX, R12-R15), because 2.44 pushes and restores RBP.
* BUILD: Qed takes about 300 s; the file needs about 10 GB.

### `amd64_strdup_proof.v`

port to the 2.44 frame and to _FORTIFY_SOURCE.
* 2.44 adds a frame pointer (PUSH RBP; MOV RBP,RSP), so three registers are saved: rbp at sp-8, r12 at sp-16, rbx at sp-24 (2.35: two).
* the tail call goes to __memcpy_chk at 0x1286e0 (P_MEMCPY renamed P_MEMCPY_CHK) with RCX = n+1, the destination size; the Post at 0x1286e0 adds s R_RCX = n ⊕ 1 and the header says why the size check passes.
* RET_STRLEN = 0x1bb663, RET_MALLOC = 0x1bb66f (the return addresses also appear in the post-call memories M).
* invariant at 0x1bb667: RSP = sp-24, RBX = n ⊕ 1, R12 = p, RBP = sp-8, the three saved slots and agree (fr sp) 32.
* after each call: G1-G3 read the three slots; SLm is built with slen_agree applied to explicit arguments.

### `amd64_strlen_avx2_proof.v`

none to this file. It uses amd64_avx2.v, which was changed for the 2.44 lift: the lifter names p-code temporaries by their unique offsets, so the SIMD statement shapes (VPCMPEQB, VPMINUB, VPMOVMSKB, TZCNT, VPBROADCASTB) now name 2.44's temporaries, the VPMOVMSKB lane temporaries are an explicit list (msk_temps), and the TZCNT loop lemma takes its two temporaries as parameters.

### `amd64_strndup_proof.v`

2.44 is built with frame pointers and _FORTIFY_SOURCE. The prologue is PUSH RBP; MOV RBP,RSP; PUSH R13; PUSH R12; PUSH RBX; SUB RSP,8, so the frame is 48 bytes (2.35: 32), n is kept in RBX and s in R12 (2.35: R12 and RBP), and the success path tail-calls __memcpy_chk(d, s, n, n+1) at 0x1286e0 (2.35: memcpy(d, s, n)).
* spec: fr sp = sp - 48; the frame/heap preconditions cover the 56 bytes from sp-48 (2.35: 40 from sp-32); the jump exit also states RCX = n + 1; the header text says so.
* invariant at 0x1bc44d (the old 0x1a85c7 is not mapped): RSP = sp-40, R12 = s, RBP = sp-8, and the four saved slots sp-8 .. sp-32.
* RET_STRNLEN / RET_MALLOC = 0x1bc449 / 0x1bc455; P_MEMCPY renamed P_MEMCPY_CHK.
* frame lemmas take 8 <= x <= 48 (slot_in40 renamed slot_in56, rsp_back is sp-48+8 = sp-40); the script reads four saved slots (G1-G4) instead of two and proves RCX = n + 1 from n < 2^64 - 1.

### `amd64_strsep_proof.v`

port to the 2.44 frame; the spec (strsep_ok, the strcspn contract) is unchanged. 2.44 adds a frame pointer (PUSH RBP; MOV RBP,RSP) and swaps the roles of RBX and R12 (RBX = *stringp, R12 = stringp).
* invariant at 0x1bc5f3: RSP = sp-24, RBX = *stringp, R12 = r12, RBP = sp-8, and three saved slots (rbp at sp-8, r12 at sp-16, rbx at sp-24; 2.35 had two).
* the CALL's return address is 0x1bc5fe (1820158).
* entry: the pushed-slot memory has three stores (RD, AG).
* after the call: G1-G3 read the three slots; the exits restore RBX, RBP, R12 from them.
* slot_nov clears the context before lia (clear - I J E), as in amd64_strndup_proof.v; without it lia ran out of memory on the new slot reads.

### `amd64_strspn_generic_proof.v`

full rewrite. 2.44 replaces __strspn_sse2 with the generic C strspn, so only the specification (spn) and the overall table design carry over. The proof follows amd64_strcspn_generic_proof.v.
* frame: PUSH RBP; MOV RBP,RSP; SUB RSP,0x110. The canary from FS:[0x28] is at sp-16 and the table at sp-280, which is also the bottom of the frame. The window is 280 bytes (2.35: 256), so SFS and SFR take 280, and the new precondition NOVC puts the canary outside the frame.
* empty accept: returns 0 (spn_empty). One-byte accept: an inline loop at 0x1cfbf0 counts the run of accept[0] (new invariant, and the lemma spn_one).
* table entries are 0 or 1 and the NUL is not entered (2.35: table[c] = c). tbl_ok is restated, tbl_iff excludes c = 0, and scan_byte returns accd (i+1) or spn i.
* invariants: 0x1cfae0 (entering accept[j], already in AL), 0x1cfb80 (the aligned scan from s & -4, after s[0..3]) and 0x1cfbf0. The aligned loop combines four table entries with AND; destructing each entry as 0 or 1 refutes the impossible branches.
* the stack-protector exit (JNZ to 0x1cfc00) is refuted by canary_ok/can_ref.
* the Post at the RET also states RBP = rbp and saved5 (RBX, R12-R15), because 2.44 pushes and restores RBP.
* BUILD: Qed takes about 430 s; the file needs about 10 GB.

### `amd64_strtok_r_proof.v`

2.44 is built with frame pointers. The prologue is PUSH RBP; MOV RBP,RSP; PUSH R13; PUSH R12; PUSH RBX; SUB RSP,0x18, so the frame is 64 bytes (2.35: 48) and the saved registers are rbp, r13, r12, rbx at sp-8 .. sp-32 (2.35: r13, r12, rbp, rbx). delim is no longer kept in RBP: it stays in RSI and is spilled to [RBP-0x28] = sp-48 across the strspn call, then reloaded for strcspn.
* spec: fr sp = sp - 64 (all frame windows 64 bytes); the header says so.
* frame_ok lists the 2.44 slot order.
* invariants: 0x1bd17c states RSI = delim and RBP = sp-8 (2.35: RBP = delim) and RSP = sp-56; the old 0x1a9371 and 0x1a9387 (not mapped) become 0x1bd181 and 0x1bd198, the latter also stating m[sp-48] = delim.
* RET_SPN / RET_CSPN = 0x1bd18d / 0x1bd1a4.
* frame lemmas take x <= 64 (slot_shift, frame_nov, byte_frame_nov, agree_frame8); rsp_back is sp-64+8 = sp-56.
* script: one more register goal in the entry and first-byte cases; the strspn case writes the spill (G5 reads it back, delim < 2^64 from the model); the strcspn case rewrites the reload with m[sp-48] = delim before the call.

### `amd64_swab_proof.v`

rewrite of the invariants and loop script, scoped to the scalar path; swab_done and swab_len are unchanged. 2.44 adds a vectorized path (0x1c149a-0x1c168e) and moves the scalar loop to 0x1c16a0-0x1c16bc, with the index in RAX and RDX (2.35: RDX only).
* new scope precondition SMALL: swab_len n <= 6. The entry case refutes the JBE fall-through (Some False at 0x1c1483) from it: n2 - 2 <= 4 < 5. That is the skill's False-invariant scoping; the vector path is not verified.
* loop invariant at 0x1c16a4 (old offset 16 not mapped): adds RAX = j - 2 and callee_saved s = cs.
* swab_preserves_callee_saved removed (the vector path pushes and pops RBX, RBP, R12-R15, so noassign does not hold). callee_saved s = cs is carried in every invariant and the postcondition instead.
* swab_step replaced by swab_step2, which takes the store and load addresses (to + (j-2), 1 + to + (j-2), from ⊖ 1 + j, from + (j-2)) as hypotheses on their values mod 2^64. It clears those hypotheses before any lia, and decides the address comparisons with add_mod_inj (addr_neq / addr_eq) instead of mlia; both mlia and lia ran out of time with the mod 2^64 hypotheses in context. New lemma msub1_add.
* entry case: x64_step is followed by set x := n & ~1; the JLE conditions go through cmp1_jle and toZ64_le1 as in 2.35.

### `amd64_wcschrnul_proof.v`

2.44 returns with its own RET at 0x1d1f7d when the first element already equals wc (2.35: JMP to the final RET at offset 31). That RET is added as a second exit (wcschrnul_exit) with the same postcondition in wcschrnul_invs. Proof script unchanged.
