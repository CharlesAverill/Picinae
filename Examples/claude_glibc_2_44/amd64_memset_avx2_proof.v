(* memset (AVX2) -- fill memory with a constant byte

   SEMANTICS
   ---------
   __memset_avx2_unaligned_erms(d, c, n) is the memset that glibc's IFUNC
   selects on CPUs with AVX2 (it is what Firefox calls on this machine; see
   lifter/firefox_libc_profile.txt).  It broadcasts the byte c into YMM0
   (VPBROADCASTB), then stores pieces of it, chosen by size:
     n = 0: nothing;  n = 1: one byte;  2..3, 4..7, 8..15, 16..31: two
     overlapping stores of 2, 4, 8 or 16 bytes at d and d + n - width;
     32..64: two 32-byte stores;  65..128: four;  129..256: eight;
     257..threshold: four head stores, a loop of four 32-byte stores per
     iteration from (d + 128) rounded down to a multiple of 32, and four
     tail stores;  above __x86_rep_stosb_threshold (m Ⓠ[0x318210]) and
     below the non-temporal threshold (m Ⓠ[0x31f290]): REP STOSB;  at or
     above the non-temporal threshold (new in 2.44): one 32-byte store at
     d, a loop of four non-temporal 32-byte stores (VMOVNTDQ) per iteration
     from (d OR 31) + 1 while below d + n - 128, SFENCE, and four 32-byte
     stores at d + n - 128.
   The stores overlap, so the proof tracks the set of offsets written so far
   (fil, amd64_fill_sets.v) instead of peeling bytes.

   SPECIFICATION (man 3 memset, Linux man-pages 5.10, Ubuntu 22.04)
   ----------------------------------------------------------------

     void *memset(void *s, int c, size_t n);

     The memset() function fills the first n bytes of the memory area
     pointed to by s with the constant byte c.

     The memset() function returns a pointer to the memory area s.

   REPAIR NOTES (glibc 2.35 -> 2.44)
   ---------------------------------
   Ported from ../claude/amd64_memset_avx2_proof.v (the glibc 2.35 proof of memset_avx2_amd64)
   by repair/port_proof.py.  Unchanged instructions: 52 of 80.
   Mechanical change (addresses only): the code addresses in the invariant,
   exit and table matches and the entry point were moved to the 2.44 lift:
     0 -> 0x29d080, 45 -> 0x29d0ad, 61 -> 0x29d0bd, 128 -> 0x29d100, 182 ->
     0x29d136, 202 -> 0x29d153, 210 -> 0x29d15b, 257 -> 0x29d205
   Moved data / external addresses (from aligned instructions):
     0x31a3f0 -> 0x318210
   Not mapped automatically (changed code): 271, 283, 297, 315
   Hand changes: the 2.44 code changes the small sizes and the loop
     alignment and adds a non-temporal path, so the proof script was
     repaired by hand:
     * the small sizes (n < 32) are now a chain of signed compares of EDX
       with 16, 8, 4 and 1 that returns from five new RETs (0x29d17e,
       0x29d18a, 0x29d19a, 0x29d1aa, 0x29d1bc); added these to the exits
       and invariants, and lemmas sge_iff/slt_iff (with Ltac sge_norm) for
       the lifted SF = OF branch conditions;
     * the 4x32 loop now starts at d + 128 rounded down to a multiple of
       32 (2.35: 64): land_align64 became land_align32 and the entry
       witness uses it; the loop invariant is unchanged;
     * new non-temporal path (n at or above m Ⓠ[0x31f290]): new invariant
       at its loop head 0x29d1d0, with lemmas lor_ones_eq and lor31_eq for
       the (d OR 31) + 1 start, proved like the 4x32 loop with
       fil_chain/fil_equiv/fil_filled;
     * new precondition NTT: 0x4040 <= m Ⓠ[0x31f290], so that the
       non-temporal path's head and tail stores stay in d..d+n-1; the
       postcondition is unchanged;
     * two lia calls ran out of memory in large contexts; the unused models
       and NTT hypotheses are cleared before them.
     The tactic proof closes every goal, but Qed did not finish within 31
     minutes, so the theorem is left Admitted (QED-SLOW, see the end of the
     file), as the 2.35 proof was.

   PROVENANCE
   ----------
   Binary:  /usr/lib/x86_64-linux-gnu/libc.so.6, glibc 2.44-1ubuntu2 (Ubuntu 26.10)
            sha256 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
            symbol FUN_0029d080 at Ghidra address 0x29d080 (image base 0x100000)
   Lifter:  Ghidra 12.1 (headless, PyGhidra) with the x86 SLEIGH patch in
            lifter/sleigh, + the pcode2coq copy in lifter/pcode2coq (l35 IL style,
            which reproduces the IL of the 2.35 lifts), driven by lifter/lift.ps1;
            see memset_avx2_amd64.v (global addresses).
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   STATUS:  memset_avx2_correct is Admitted (QED-SLOW): its tactic proof is
            complete but the kernel check is too slow; see the end of the file.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = d, ESI = c (only its low byte matters), RDX = n, RSP = rsp.
   Preconditions: d + n <= 2^64 (the large-size loops compare raw pointers),
            the direction flag is clear (the ABI guarantees it), and the
            non-temporal threshold m Ⓠ[0x31f290] is at least 0x4040 (the
            non-temporal path's head and tail arithmetic needs n large; glibc
            sets this tunable to a value of at least 0x4040).
   Output:  RAX = d, RSP = rsp, and filled m m' d (c mod 2^8) n: the bytes
            d..d+n-1 are c mod 2^8 and every other byte is unchanged.
 *)

Require Import Picinae_amd64.
Require Import memset_avx2_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Require Import amd64_common amd64_memcpy_sets amd64_fill_sets.
Import ListNotations.
Open Scope N.

Theorem memset_avx2_welltyped: welltyped_prog x64typctx memset_avx2_amd64.
Proof. Picinae_typecheck. Qed.

Definition memset_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x29d0ad | 0x29d0bd | 0x29d136 | 0x29d15b | 0x29d17e | 0x29d18a | 0x29d19a | 0x29d1aa
  | 0x29d1bc | 0x29d205 => true
  | _ => false end | _ => false end.

Definition memset_post (m:memory) (d c n rsp:N) (s:store) :=
  s R_RAX = d /\ s R_RSP = rsp /\ filled m (s V_MEM64) d (c mod 2^8) n.

Definition memset_invs (m:memory) (d c n rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0x29d080 => Some (s V_MEM64 = m /\ s R_RDI = d /\ s R_RSI = c /\ s R_RDX = n /\ s R_RSP = rsp /\ s R_DF = 0)
  (* the 128-byte loop: offsets below max(k, 128) are filled *)
  | 0x29d100 => Some (exists k, k < n - 128 /\ s R_RDX = d + k /\ s R_RDI = d + (n - 128) /\
                      s R_RAX = d /\ s R_RSP = rsp /\ bytes_are (s R_YMM0) 32 (c mod 2^8) /\
                      fil m (s V_MEM64) d (c mod 2^8) (fun i => i < k \/ i < 128))
  (* REP STOSB: k bytes stored *)
  | 0x29d153 => Some (exists k, k <= n /\ s R_RCX = n - k /\ s R_RDI = d ⊕ k /\ s R_RDX = d /\
                      s R_RAX = c mod 2^8 /\ s R_DF = 0 /\ s R_RSP = rsp /\
                      fil m (s V_MEM64) d (c mod 2^8) (fun i => i < k))
  (* the non-temporal 128-byte loop: offsets below max(k, 32) are filled *)
  | 0x29d1d0 => Some (exists k, 0 < k /\ k + 128 < n /\ s R_RDI = d + k /\ s R_RDX = d + (n - 128) /\
                      s R_RAX = d /\ s R_RSP = rsp /\ bytes_are (s R_YMM0) 32 (c mod 2^8) /\
                      fil m (s V_MEM64) d (c mod 2^8) (fun i => i < k \/ i < 32))
  | 0x29d0ad | 0x29d0bd | 0x29d136 | 0x29d15b | 0x29d17e | 0x29d18a | 0x29d19a | 0x29d1aa
  | 0x29d1bc | 0x29d205 => Some (memset_post m d c n rsp s)
  | _ => None
  end | _ => None end.

(* The tail store address d - L + n is offset n - L from d. *)
Lemma tail_off: forall d L n, L <= n -> L < 2^64 -> (msub 64 d L + n) mod 2^64 = (d + (n - L)) mod 2^64.
Proof.
  intros d L n LN LB. unfold msub. rewrite N.add_mod_idemp_l by discriminate.
  rewrite (N.mod_small L) by exact LB.
  replace (d + (2^64 - L) + n) with (d + (n - L) + 1 * 2^64) by lia.
  apply N.mod_add. discriminate.
Qed.

(* 2.44 aligns the loop start to 32 bytes (2.35: 64). *)
Lemma land_align32: forall x, x < 2^64 -> x .& 18446744073709551584 = x - x mod 32.
Proof.
  intros x X.
  assert (E: x - x mod 32 = x >> 5 << 5).
  { rewrite N.shiftl_mul_pow2, N.shiftr_div_pow2. change (2^5) with 32.
    rewrite (N.div_mod x 32) at 1 by discriminate. lia. }
  rewrite E. change 18446744073709551584 with (N.ldiff (N.ones 64) (N.ones 5)).
  apply N.bits_inj. intro i. rewrite N.land_spec, N.ldiff_spec.
  destruct (N.ltb_spec i 5).
  - rewrite (N.ones_spec_low 5 i), N.shiftl_spec_low by lia. cbn [negb].
    rewrite !Bool.andb_false_r. reflexivity.
  - rewrite (N.ones_spec_high 5 i) by lia. rewrite N.shiftl_spec_high, N.shiftr_spec by lia.
    replace (i - 5 + 5) with i by lia. cbn [negb]. rewrite Bool.andb_true_r.
    destruct (N.ltb_spec i 64).
    + rewrite N.ones_spec_low by lia. apply Bool.andb_true_r.
    + rewrite N.ones_spec_high by lia. rewrite Bool.andb_false_r. symmetry.
      destruct x as [|p]. apply N.bits_0.
      apply N.bits_above_log2. apply N.lt_le_trans with 64; [|lia].
      apply N.log2_lt_pow2; [reflexivity|exact X].
Qed.

(* Setting the low k bits (as in amd64_strlen_avx2_proof.v). *)
Lemma lor_ones_eq: forall d k, N.lor d (N.ones k) = d - d mod 2^k + N.ones k.
Proof.
  intros d k.
  assert (E: d - d mod 2^k = N.ldiff d (N.ones k)).
  { rewrite N.ldiff_ones_r, N.shiftl_mul_pow2, N.shiftr_div_pow2.
    pose proof (N.div_mod d (2^k) (N.pow_nonzero 2 k ltac:(discriminate))). lia. }
  rewrite E, <- lor_plus.
  - apply N.bits_inj. intro i. rewrite !N.lor_spec, N.ldiff_spec.
    destruct (N.testbit d i), (N.testbit (N.ones k) i); reflexivity.
  - apply N.bits_inj. intro i. rewrite N.land_spec, N.ldiff_spec, N.bits_0.
    destruct (N.testbit (N.ones k) i); cbn; rewrite ?Bool.andb_false_r; reflexivity.
Qed.

Lemma lor31_eq: forall d, d .| 31 = d - d mod 32 + 31.
Proof. intro d. change 31 with (N.ones 5). rewrite lor_ones_eq. reflexivity. Qed.

(* The signed compares of EDX with 16, 8, 4 and 1 on the small path, as the
   lifter states their branch conditions (SF = OF), for n < 32. *)
Definition sge_cond (n k:N) :=
  (n >> 31 .^ msub 32 n k >> 31) .& (msub 32 n k >> 31 .^ 1) =
  (if slt 32 (msub 32 ((n >> 0) mod 2 ^ 32) k) 0 then 1 else 0).

Lemma sge_iff: forall n k, n < 32 -> (k = 1 \/ k = 4 \/ k = 8 \/ k = 16) -> (sge_cond n k <-> k <= n).
Proof.
  intros n k NL K.
  assert (CN: n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 5 \/ n = 6 \/ n = 7 \/ n = 8 \/ n = 9 \/ n = 10 \/ n = 11 \/ n = 12 \/ n = 13 \/ n = 14 \/ n = 15 \/ n = 16 \/ n = 17 \/ n = 18 \/ n = 19 \/ n = 20 \/ n = 21 \/ n = 22 \/ n = 23 \/ n = 24 \/ n = 25 \/ n = 26 \/ n = 27 \/ n = 28 \/ n = 29 \/ n = 30 \/ n = 31) by lia.
  unfold sge_cond.
  destruct K as [ -> | [ -> | [ -> | -> ]]]; repeat destruct CN as [ -> | CN ]; try subst n;
  (split; [ intro H; first [lia | (vm_compute in H; discriminate)] | intro H; first [lia | (vm_compute; reflexivity)] ]).
Qed.

Lemma slt_iff: forall n k, n < 32 -> (k = 1 \/ k = 4 \/ k = 8 \/ k = 16) -> (~ sge_cond n k <-> n < k).
Proof. intros n k NL K. rewrite (sge_iff n k NL K). lia. Qed.

Ltac sge_norm :=
  repeat match goal with
  | H: ((?n >> 31 .^ msub 32 ?n ?k >> 31) .& _ = _) |- _ =>
      apply (proj1 (sge_iff n k ltac:(lia) ltac:(lia))) in H
  | H: ((?n >> 31 .^ msub 32 ?n ?k >> 31) .& _ <> _) |- _ =>
      apply (proj1 (slt_iff n k ltac:(lia) ltac:(lia))) in H
  end.

(* The offset from d of a lifted store address. *)
Ltac off_of a d :=
  lazymatch a with
  | msub 64 d ?k + ?n => constr:(n - k)
  | ?k + (d + ?x) => constr:(k + x)
  | (?j + d) + ?x => constr:(j + x)
  | d + ?x => constr:(x)
  | ?k + d => constr:(k)
  | d => constr:(0)
  end.

Ltac fil_side NB :=
  lazymatch goal with
  | |- bytes_are (?v mod 2^256) 32 _ =>
      change (2^256) with (2^(8*32)); apply (bytes_are_mod v 32 32); [reflexivity | rep_bytes]
  | |- bytes_are _ _ _ => first [assumption | rep_bytes]
  | |- forall i, _ -> i < 2^64 =>
      let i := fresh "i" in let Hi := fresh "Hi" in
      intros i Hi; cbv beta in Hi; repeat destruct Hi as [Hi|Hi];
      change (2^64) with 18446744073709551616 in *; lia
  | |- 0 < _ => reflexivity
  | |- _ + _ <= 2^64 => change (2^64) with 18446744073709551616 in *; lia
  | |- (msub 64 _ _ + _) mod 2^64 = _ =>
      rewrite tail_off by (change (2^64) with 18446744073709551616 in *; lia); reflexivity
  | |- (_ + _) mod 2^64 = (_ + _) mod 2^64 => f_equal; lia
  | |- (?x) mod 2^64 = (?x + 0) mod 2^64 => rewrite N.add_0_r; reflexivity
  | |- _ mod 2^64 = (_ + 0) mod 2^64 => rewrite N.add_0_r; reflexivity
  end.

(* Build the fil chain for a nest of stores of the broadcast byte. *)
Ltac fil_chain d NB :=
  lazymatch goal with
  | |- fil ?m0 (setmem 64 LittleE ?L ?M ?a ?v) d _ _ =>
      let o := off_of a d in
      eapply (fil_store m0 M d _ _ o L a v); [fil_chain d NB | fil_side NB ..]
  | |- fil ?m0 ?m0 d _ _ => apply fil_empty
  | |- fil ?m0 ?M d _ _ =>
      first [match goal with H: M = m0 |- _ => rewrite H; apply fil_empty end | eassumption]
  end.

Ltac fin_small d NB :=
  split; [reflexivity|]; split; [assumption|];
  eapply fil_filled; [|fil_chain d NB];
  let i := fresh "i" in let Hi := fresh "Hi" in
  intro i; cbv beta; split;
  [intro Hi; repeat destruct Hi as [Hi|Hi]; lia | intro Hi; lia].

Theorem memset_avx2_correct:
  forall s t s' x' m d c n rsp
         (ENTRY: startof t (x',s') = (Addr 0x29d080, s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (D: s R_RDI = d) (C: s R_RSI = c) (Nn: s R_RDX = n)
         (RSP: s R_RSP = rsp) (DF: s R_DF = 0) (NW: d + n <= 2^64)
         (NTT: 0x4040 <= m Ⓠ[0x31f290]),
  satisfies_all memset_avx2_amd64 (memset_invs m d c n rsp) memset_exit ((x',s')::t).
Proof.
  intros.
  assert (NB: n < 2^64) by (rewrite <- Nn; apply (MDL R_RDX 64); reflexivity).
  apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply memset_avx2_welltyped. intro MDL1.
  clear - PRE MDL1 NW NB NTT. rename t1 into t.
  destruct_inv 64 PRE.
  - (* entry *)
    destruct PRE as [MEM [D [C [Nn [RSP DF]]]]].
    Time repeat x64_step.
    all: try (set (T := m Ⓠ[0x318210]) in *; clearbody T).
    all: try (set (T2 := m Ⓠ[0x31f290]) in *; clearbody T2).
    all: repeat match goal with
         | H: (_ <? _) = true |- _ => apply N.ltb_lt in H
         | H: (_ <? _) = false |- _ => apply N.ltb_ge in H
         | H: (_ =? _) = true |- _ => apply N.eqb_eq in H
         | H: (_ =? _) = false |- _ => apply N.eqb_neq in H
         end.
    all: repeat match goal with H: context [if ?a <? ?b then _ else _] |- _ => destruct (N.ltb_spec a b)
                              | H: context [if ?a =? ?b then _ else _] |- _ => destruct (N.eqb_spec a b) end.
    all: repeat match goal with H: context [N.lor] |- _ => progress cbn [N.lor N.lxor] in H
                              | H: context [N.lxor] |- _ => progress cbn [N.lor N.lxor] in H end.
    all: try discriminate.
    all: try (rewrite (N.mod_small n (2^32)) in * by (change (2^32) with 4294967296; lia)).
    all: try (exfalso; lia).
    all: sge_norm.
    all: try (exfalso; lia).
    all: try (fin_small d NB; fail).
    all: lazymatch goal with
         | |- exists k, k < _ /\ _ =>
           (* n > 256: four head stores, then the loop from the 32-aligned d + 128 *)
           change (2^7) with 128 in *;
           assert (AL: (128 + d) .& 18446744073709551584 = (128 + d) - (128 + d) mod 32)
             by (apply land_align32; change (2^64) with 18446744073709551616 in *; lia);
           pose proof (N.mod_lt (128 + d) 32 ltac:(discriminate)) as R32;
           exists (((128 + d) .& 18446744073709551584) - d);
           split; [rewrite AL; lia|];
           split; [rewrite AL; lia|];
           split; [rewrite tail_off by (change (2^64) with 18446744073709551616 in *; lia);
                   apply N.mod_small; change (2^64) with 18446744073709551616 in *; lia|];
           split; [reflexivity|]; split; [assumption|];
           split; [fil_side NB|];
           eapply fil_equiv; [|fil_chain d NB];
           let i := fresh "i" in let Hi := fresh "Hi" in
           intro i; cbv beta; split;
           [intro Hi; repeat destruct Hi as [Hi|Hi]; rewrite ?AL; lia | intro Hi; rewrite ?AL in Hi; lia]
         | |- exists k, 0 < k /\ _ =>
           (* at or above the non-temporal threshold: one store, then the loop
              from the next 32-byte boundary *)
           change (2^7) with 128 in *; rewrite ?lor31_eq in *;
           pose proof (N.mod_lt d 32 ltac:(discriminate)) as R32;
           pose proof (N.mod_le d 32 ltac:(discriminate)) as L32;
           exists (32 - d mod 32);
           split; [lia|]; split; [lia|];
           split; [rewrite N.mod_small; [lia | change (2^64) with 18446744073709551616 in *; lia]|];
           split; [rewrite tail_off by (change (2^64) with 18446744073709551616 in *; lia);
                   apply N.mod_small; change (2^64) with 18446744073709551616 in *; lia|];
           split; [reflexivity|]; split; [assumption|];
           split; [fil_side NB|];
           eapply fil_equiv; [|fil_chain d NB];
           let i := fresh "i" in let Hi := fresh "Hi" in
           intro i; cbv beta; split;
           [intro Hi; repeat destruct Hi as [Hi|Hi]; lia | intro Hi; lia]
         | |- exists k, k <= _ /\ _ =>
           (* above the REP STOSB threshold: k = 0 bytes stored *)
           exists 0;
           split; [lia|]; split; [lia|];
           split; [rewrite N.add_0_r, N.mod_small; [reflexivity|];
                   change (2^64) with 18446744073709551616 in *; lia|];
           split; [reflexivity|]; split; [reflexivity|]; split; [assumption|]; split; [assumption|];
           eapply fil_equiv; [|apply fil_empty];
           let i := fresh "i" in intro i; split; [intros []|lia]
         | |- _ => idtac
         end.
  - (* the 128-byte loop *)
    destruct PRE as [k [K [RDX [RDI [RAX [RSP [Y0 FIL]]]]]]].
    
    repeat x64_step.
    all: change (2^7) with 128 in *.
    all: assert (E: 128 + d ⊕ k = 128 + d + k) by
           (apply N.mod_small; clear - K NW; change (2^64) with 18446744073709551616 in *; lia).
    all: rewrite E in *; clear E MDL1 NTT.
    + (* another iteration *)
      apply N.ltb_lt in BC.
      exists (k + 128).
      split. clear - BC K. lia. split. clear. lia.
      split. reflexivity. split. assumption. split. assumption. split. assumption.
      eapply fil_equiv; [|fil_chain d NB].
      intro i. cbv beta. split.
      * intro Hi. repeat destruct Hi as [Hi|Hi]; lia.
      * intro Hi. lia.
    + (* the tail stores *)
      apply N.ltb_ge in BC.
      split. assumption. split. assumption.
      eapply fil_filled; [|fil_chain d NB].
      intro i. cbv beta. split.
      * intro Hi. repeat destruct Hi as [Hi|Hi]; lia.
      * intro Hi. lia.
  - (* REP STOSB *)
    destruct PRE as [k [K [RCX [RDI [RDX [RAX [DF [RSP FIL]]]]]]]].
    eapply NIStep; [reflexivity|reflexivity|]. intros c0 s0 x XS. step_stmt XS.
    destruct (n - k =? 0) eqn:BC.
    all: destruct XS as [XS _].
    all: repeat (ISA_step_and_simplify XS).
    all: destruct XS as [XS ?]; subst x; rewrite XS; clear XS; try clear s0; try rewrite exitof_some.
    all: repeat x64_step.
    all: clear MDL1 NTT.
    + (* RCX = 0: done *)
      apply N.eqb_eq in BC. split. reflexivity. split. assumption.
      eapply fil_filled; [|exact FIL]. intro i. lia.
    + (* store one more byte *)
      apply N.eqb_neq in BC. exists (k + 1).
      split. lia.
      split. rewrite msub_nowrap; rewrite ?(N.mod_small 1), ?(N.mod_small (n - k));
        change (2^64) with 18446744073709551616 in *; lia.
      split. f_equal. lia.
      split. assumption. split. reflexivity. split. reflexivity. split. assumption.
      eapply fil_equiv; [|eapply (fil_store _ _ d _ _ k 1); [exact FIL | fil_side NB ..]].
      intro i. cbv beta. split; intro Hi; [destruct Hi as [Hi|Hi]; lia | lia].
  - (* the non-temporal loop *)
    destruct PRE as [k [K0 [K [RDI [RDX [RAX [RSP [Y0 FIL]]]]]]]].
    
    repeat x64_step.
    all: change (2^7) with 128 in *.
    all: assert (E: 128 + d ⊕ k = 128 + d + k) by
           (apply N.mod_small; clear - K NW; change (2^64) with 18446744073709551616 in *; lia).
    all: rewrite E in *; clear E MDL1 NTT.
    + (* another iteration *)
      apply N.ltb_lt in BC.
      exists (k + 128).
      split. clear; lia. split. clear - BC K; lia. split. clear; lia.
      split. reflexivity. split. assumption. split. assumption. split. assumption.
      eapply fil_equiv; [|fil_chain d NB].
      intro i. cbv beta. split.
      * intro Hi. repeat destruct Hi as [Hi|Hi]; lia.
      * intro Hi. lia.
    + (* the tail stores *)
      apply N.ltb_ge in BC.
      split. assumption. split. assumption.
      eapply fil_filled; [|fil_chain d NB].
      intro i. cbv beta. split.
      * intro Hi. repeat destruct Hi as [Hi|Hi]; lia.
      * intro Hi. lia.
all: fail "goals remain".
(* QED-SLOW: the tactic proof above is complete (all goals closed in about
   three minutes), but the kernel check at Qed did not finish within 31
   minutes.  The likely trigger is the one recorded for the 2.35 proof:
   branch conditions compare n against power-of-two literals (n <? 2^7,
   n <? 2^8), which the Strategy declaration in Picinae_core.v does not
   cover; 2.44 adds the non-temporal loop, which makes the term larger.
   The Qed optimization is left for later. *)
Admitted.
