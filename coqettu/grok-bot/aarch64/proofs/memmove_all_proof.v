(* memmove -- musl 1.2.6 (Alpine 1.2.6-r6), aarch64, compiled C (src/string/memmove.c), all cases in one theorem

   SEMANTICS
   ---------
   void *memmove(void *dest, const void *src, size_t n): copies n bytes from
   src to dest, correctly for overlapping areas, and returns dest.  musl's C:
     if (d == s) return d;
     if ((uintptr_t)s-(uintptr_t)d-n <= -2*n) return memcpy(d, s, n);
     if (d < s) { forward: byte loop to 8-byte alignment of d when
                  (s^d)%8 == 0, then 8-byte word loop, then byte tail }
     else       { backward: byte loop down to 8-byte alignment of d+n when
                  (s^d)%8 == 0, then word loop, then byte loop }
   The unsigned test s-d-n <= -2n holds exactly when n > 0 and the areas are
   disjoint; the binary then tail-calls memcpy (b 0x118270).

   SPECIFICATION (man 3 memmove, Linux man-pages 6.9.1)
   -----------------------------------------------------
     The memmove() function copies n bytes from memory area src to memory
     area dest.  The memory areas may overlap: copying takes place as though
     the bytes in src are first copied into a temporary array that does not
     overlap src or dest, and the bytes are then copied from the temporary
     array to dest.  The memmove() function returns a pointer to dest.

   THEOREMS AND PRECONDITIONS
   --------------------------
   memmove_partial_correctness (this file, proofs/memmove_all_proof.v) is
   the single statement for every case: precondition memmove_pre (X0 = d,
   X1 = s, X2 = n, n < 2^62, d + n < 2^64, s + n < 2^64), invariant family
   memmove_invs / memmove_exits (proofs/memmove_all_defs.v), which selects,
   from the arguments, the family of the case that runs (mv_overlapb d s n:
   n = 0 or overlap -> mva_invs; else n <= 128 -> memcpy_invs; else
   mcl_invs).  Every exit of every family has postcondition memcpy_post
   (= memmove_post).  It is proved by case analysis from the three theorems
   of proofs/memmove_proof.v:
   The three theorems together cover every n < 2^62 with d + n < 2^64 and
   s + n < 2^64:
   - memmove_overlap_partial_correctness: n = 0, or the areas overlap
     (d < s + n and s < d + n; includes d = s).  The loops are proved with
     overlap-aware invariants (GrokMove.fwd / bwd): the finished dest prefix
     (forward) or suffix (backward) equals the ORIGINAL source bytes, and the
     source bytes not yet read are still original (a store at d+k only hits
     source bytes already read, since d < s, resp. s < d going down).
     The disjoint branch (0x15e750) is proved unreachable (GrokMove.mva_branch).
   - memmove_disjoint_small_partial_correctness (0 < n <= 128) and
     memmove_disjoint_large_partial_correctness (128 < n): disjoint areas.
     The straight-line prefix is stepped instruction by instruction
     (GrokTail.step_satisfies_all) to the tail call, after which the memcpy
     theorems apply (memcpy_proof / memcpy_large_proof); their invariant
     sets, exits and postcondition (memcpy_post) are the conclusion.
   - n < 2^62: the binary computes -2n (neg x7, x2, lsl #1) modulo 2^64, so
     the test is only meaningful while 2n does not wrap; objects that large
     cannot exist (aarch64 Linux user space is below 2^48).
   - d + n < 2^64, s + n < 2^64: an object cannot end at the very top of the
     address space.

   PROVENANCE
   ----------
   Binary:  alpine_musl/aarch64/lib/libc.musl-aarch64.so.1 (symlink to
            ld-musl-aarch64.so.1), from musl-1.2.6-r6.apk (Alpine aarch64,
            apk sha256 180b2e52dbd452919c3271ed9dddf06826cee9a387650c81c00c7ac393031c5b)
            sha256 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
            memmove at 0x5e708 (ELF vaddr); 0x15e708 in Ghidra (image base 0x100000)
   Lifter:  Ghidra 12.0 PUBLIC (headless, pyghidraRun) + pcode2coq_headless.py,
            our copy in ../lifter (picinae-llm tools/ghidra-lifter at a4bae9c +
            local fixes, see ../lifter/README_GROK.md), options
            --globalAddressing --typeCheck; see ../lifted/memmove_armv8.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS64)
   ------------------------------------
   Input:   X0 = dest = d, X1 = src = s, X2 = n; X30 = return address raddr;
            SP = sp; mem = memory on entry.
   Output:  If execution reaches a RET (0x15e7b8, or memcpy's RETs after the
            tail call): X0 = d, SP = sp, X30 = raddr, byte d+i equals the
            entry byte mem[s+i] for every i < n, and every byte outside
            [d, d+n) is unchanged (memcpy_post / copied).  The AAPCS64
            callee-saved registers are unchanged (memmove_preserves_callee_saved;
            memcpy_preserves_callee_saved for the tail call).
 *)

From Stdlib Require Import Utf8 NArith Lia List.
Require Import Picinae_armv8.
From Grok.lifted Require Import memmove_armv8 memcpy_armv8.
From Grok.proofs Require Import memcpy_defs memcpy_large_defs memmove_defs memmove_all_defs memmove_proof.
Import ARM8Notations.
Open Scope N.

(* All cases in one statement: the invariant family is chosen by the case
   (memmove_all_defs.memmove_invs); every exit of every family is memcpy_post
   (= memmove_post: X0 = d, SP = sp, X30 = raddr, dest = original source bytes,
   rest of memory unchanged). *)
Theorem memmove_partial_correctness:
  ∀ prog s mem d src n sp raddr t xs'
    (P1: prog_subset memmove_armv8 prog) (P0: prog_subset memcpy_armv8 prog)
    (ENTRY: startof t xs' = (Addr 0x15e708, s)) (MDL: models arm8typctx s)
    (PRE: memmove_pre mem d src n sp raddr s),
  satisfies_all prog (memmove_invs mem d src n sp raddr) (memmove_exits mem d src n sp raddr) (xs'::t).
Proof.
  intros. destruct PRE as (X0 & X1 & X2 & MEM & SP & X30 & ND & NS & NB).
  unfold memmove_invs, memmove_exits.
  destruct (mv_overlapb d src n) eqn:OV.
  - apply (memmove_overlap_partial_correctness prog s); try assumption.
    unfold mva_pre. repeat (split; [assumption|]).
    unfold mv_overlapb in OV. apply Bool.orb_true_iff in OV. destruct OV as [Z|O].
    + left. apply N.eqb_eq, Z.
    + right. apply Bool.andb_true_iff in O. destruct O as [A B].
      apply N.ltb_lt in A. apply N.ltb_lt in B. split; assumption.
  - unfold mv_overlapb in OV. apply Bool.orb_false_iff in OV. destruct OV as [Z O].
    apply N.eqb_neq in Z.
    assert (DISJ: src + n <= d \/ d + n <= src).
    { apply Bool.andb_false_iff in O. destruct O as [A|A]; apply N.ltb_ge in A; lia. }
    destruct (N.leb_spec n 128) as [SM|LG].
    + apply (memmove_disjoint_small_partial_correctness prog s); try assumption. lia.
    + apply (memmove_disjoint_large_partial_correctness prog s); assumption.
Qed.
