(* twoway_strstr -- two-way string matching (musl x86_64, static function called by strstr)

   SEMANTICS
   ---------
   musl src/string/strstr.c, static char *twoway_strstr(h, n), used by strstr
   for needles of five or more bytes:
     1. l = strlen(n) while filling a byte set and a shift table
        (shift[c] = 1 + last index of c in n); NULL if h is shorter than n.
     2. Two maximal-suffix computations (letter order < and >); ms + 1 is the
        later start, p the period of that suffix.
     3. memcmp(n, n + p, ms + 1) == 0: periodic needle (shift p, remember
        l - p matched bytes); otherwise shift max(ms, l - ms - 1) + 1.
     4. Search loop: z tracks the end of the haystack via memchr(z, 0, l|63);
        the window's last byte selects a shift from the table (at least the
        remembered prefix); then compare the right half from ms + 1 up
        (mismatch at k: shift k - ms) and the left half from ms down (match:
        return h; mismatch: shift p).
   The machine invariants are in twoway_inv.v; the cases are proved in
   twoway_loops.v (needle scan, < maximal suffix), twoway_loop2.v (> maximal
   suffix, critical position), twoway_calls.v (memcmp, memchr),
   twoway_search.v (loop head, bad character) and twoway_scan.v (the two
   halves).  Why every shift skips no occurrence (critical factorization,
   maximal suffixes) is proved in lib/twoway_words.v.

   SPECIFICATION (man 3 strstr, Linux man-pages 6.9.1; twoway_strstr is the
   part of strstr for needles of 5+ bytes)
   ------------------------------------------------------------------------
     The strstr() function finds the first occurrence of the substring
     needle in the string haystack.  The terminating null bytes ('\0') are
     not compared.
     RETURN VALUE: These functions return a pointer to the beginning of the
     located substring, or NULL if the substring is not found.

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            twoway_strstr at 0x245c0 (no symbol; Ghidra FUN_001245c0), memcmp at
            0x34480, memchr at 0x23940 (Ghidra image base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq with Claude's private overlay
            tools/lifter/pcode2coq_private.py; programs/twoway_strstr_amd64.v
            (191 instructions including three executed NOPs; check against
            objdump: every instruction of 0x245c0..0x248c7 is lifted).
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = h, RSI = n; RSP = rsp; m = memory.  Precondition (tw_ok and
            h + Lh <> 0 mod 2^64, i.e. the haystack's NUL is not at address 0):
            h is a string of length Lh and n one of length Ln >= 1;
            Lh + (Ln | 63) < 2^62; the bytes h[0 .. Lh + (Ln|63)] (memchr may
            look up to Ln|63 bytes past z) and n[0 .. Ln] lie outside the 0x888
            bytes below rsp (six pushes, 0x848 bytes of locals incl. the
            2 KB shift table, the CALL return address, memchr's saved RBX).
   Output:  At the RET (0x124645): RAX = h + a for the least a with
            a + Ln <= Lh and h[a .. a+Ln) = n[0 .. Ln), or NULL if there is no
            such a (tw_result); no byte outside the 0x888 bytes below rsp has
            changed; RSP = rsp; RBX, RBP, R12-R15 are unchanged.
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.twoway_strstr_amd64 CoqEtTu.programs.memcmp_amd64 CoqEtTu.programs.memchr_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_compose CoqEtTu.lib.x64_tail
               CoqEtTu.lib.x64_callback CoqEtTu.lib.twoway_words.
Require Import CoqEtTu.proofs.strlen_proof CoqEtTu.proofs.memcmp_proof CoqEtTu.proofs.memchr_proof
               CoqEtTu.proofs.twoway_inv CoqEtTu.proofs.twoway_loops CoqEtTu.proofs.twoway_loop2
               CoqEtTu.proofs.twoway_search CoqEtTu.proofs.twoway_scan CoqEtTu.proofs.twoway_calls
               CoqEtTu.proofs.twoway_memchr.
Open Scope N.


Lemma tw_precond: forall s0 m h n Lh Ln a st t,
  get_precondition twoway_code (tw_invs s0 m h n Lh Ln) tw_exit a st t =
  get_precondition twoway_strstr_amd64 (tw_invs s0 m h n Lh Ln) tw_exit a st t.
Proof.
  intros. unfold get_precondition. destruct (tw_exit _) eqn:XT; [reflexivity|].
  unfold twoway_code, updateall2, updateall.
  destruct (memchr_amd64 st a) eqn:MC; [|destruct (memcmp_amd64 st a) eqn:MP; [|reflexivity]].
  all: destruct (twoway_strstr_amd64 st a) eqn:TW; [reflexivity|].
  all: unfold tw_invs.
  all: repeat first
  [ reflexivity | discriminate XT | (vm_compute in TW; discriminate TW)
  | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
Qed.

Theorem twoway_correct:
  forall prog s0 t s' x' m h n Lh Ln
         (TW: prog_subset twoway_strstr_amd64 prog) (MEMCMP: prog_subset memcmp_amd64 prog)
         (MEMCHR: prog_subset memchr_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x1245c0, s0))
         (MDL: models x64typctx s0)
         (MEM: s0 V_MEM64 = m) (H: s0 R_RDI = h) (N: s0 R_RSI = n) (OK: tw_ok m h n Lh Ln (s0 R_RSP))
         (HZ: h ⊕ Lh <> 0),
  satisfies_all prog (tw_invs s0 m h n Lh Ln) tw_exit ((x',s')::t).
Proof.
  intros prog s0 t s' x' m h n Lh Ln TW MEMCMP MEMCHR ENTRY MDL MEM H N OK HZ.
  assert (RB: s0 R_RSP < 2^64) by (apply (MDL R_RSP 64); reflexivity).
  set (p := twoway_code).
  eapply satisfies_all_pmono with (p1:=p).
  { apply updateall2_lub. exact TW. apply updateall2_lub; assumption. }
  { intros a s1 t1 EXIT NOCODE. unfold tw_invs.
    repeat first
    [ reflexivity | discriminate EXIT | (vm_compute in NOCODE; discriminate NOCODE)
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ]. }
  intros [x1 s1] t1 START.
  assert (START2: startof t1 (x1,s1) = (Addr 0x1245c0, s0)) by (etransitivity; [exact START | exact ENTRY]).
  clear START. rename START2 into START.
  apply prove_invs.
  simpl. rewrite START. x64_step.
  do 4 (split; [first [assumption | reflexivity]|]). split. apply callee_saved_eq_refl. exact OK.
  intros.
  erewrite startof_prefix in START; try eassumption.
  eapply models_at_invariant; try eassumption. apply tw_code_welltyped. intro MDL1.
  clear - PRE MDL MDL1 RB START HZ.
  unfold p in PRE. rewrite tw_precond in PRE.
  destruct_inv 64 PRE.
  all: try (first [ apply tw_loop1 | apply tw_loop2 | apply tw_memcmp | apply tw_head | apply tw_bad
                  | apply tw_memchr | apply tw_right | apply tw_left ]; assumption).
  - (* entry *)
    destruct PRE as (MEM & RDI & RSI & RSP & CS & OK).
    pose proof CS as (B0 & B1 & B2 & B3 & B4 & B5).
    repeat x64_step.
    exists 0. split. lia. split. lia. split. reflexivity. split. exact RSI. split. reflexivity.
    split; [|apply tbl0, RB].
    assert (PF: stack_frame m (m [Ⓠs0 R_RSP ⊖ 8 := s2 R_R15] [Ⓠs0 R_RSP ⊖ 16 := s2 R_R14]
                                 [Ⓠs0 R_RSP ⊖ 24 := s2 R_R13] [Ⓠs0 R_RSP ⊖ 32 := s2 R_R12]
                                 [Ⓠs0 R_RSP ⊖ 40 := s2 R_RBP] [Ⓠs0 R_RSP ⊖ 48 := s2 R_RBX]) (s0 R_RSP) FR)
      by (unfold FR; cb_fr).
    assert (PS: slots s0 (m [Ⓠs0 R_RSP ⊖ 8 := s2 R_R15] [Ⓠs0 R_RSP ⊖ 16 := s2 R_R14]
                            [Ⓠs0 R_RSP ⊖ 24 := s2 R_R13] [Ⓠs0 R_RSP ⊖ 32 := s2 R_R12]
                            [Ⓠs0 R_RSP ⊖ 40 := s2 R_RBP] [Ⓠs0 R_RSP ⊖ 48 := s2 R_RBX])).
    { unfold slots. rewrite B0, B1, B2, B3, B4, B5.
      repeat split; (rewrite ?getmem_noverlap by (intros [i0 [j0 [I0 [J0 E0]]]]; mlia));
        rewrite getmem_setmem by lia; apply N.mod_small; apply (MDL _ 64); reflexivity. }
    destruct (frame_local_store s0 m _ (s0 R_RSP ⊖ 2136) 16 0 RB ltac:(lia) ltac:(lia) ltac:(unfold BASE; mlia) PF PS) as [PF2 PS2].
    destruct (frame_local_store s0 m _ (s0 R_RSP ⊖ 2120) 16 0 RB ltac:(lia) ltac:(lia) ltac:(unfold BASE; mlia) PF2 PS2) as [PF3 PS3].
    rewrite B0, B1, B2, B3, B4, B5 in PF3, PS3.
    unfold twf. cb_reg. split. exact PF3. split. exact PS3. split. reflexivity. exact OK.
  - (* needle scan *)
    destruct PRE as (L & LN & LH & R15 & RSI & R12 & (SF & SL & RSP & OK) & TB).
    pose proof OK as (NH & ZH & NN & ZN & LN0 & LB & LnB & OVh & OVn).
    assert (XL: s2 V_MEM64 Ⓑ[n + L] = X m n L) by exact (frame_byte m _ _ n (Ln + 1) L SF RB OVn ltac:(lia)).
    assert (YL: s2 V_MEM64 Ⓑ[h + L] = Y m h L)
      by exact (frame_byte m _ _ h (Lh + 1 + (Ln .| 63)) L SF RB OVh ltac:(lia)).
    repeat x64_step.
    all: rewrite ?XL, ?YL in *.
    all: assert (CB: X m n L < 256) by apply getmem_bound.
    + apply N.eqb_eq in BC.
      assert (LE: L = Ln) by (destruct (N.lt_ge_cases L Ln) as [H|H]; [exfalso; exact (NN L H BC) | lia]).
      exists 0, 0, 1, 1. split. apply ms_init. lia.
      split. reflexivity. split. reflexivity. split. reflexivity. split. reflexivity. split. exact LE.
      split. reflexivity. split. exact R12.
      destruct (frame_local_store s0 m (s2 V_MEM64) (BASE (s0 R_RSP)) 8 (2^64 - 1) RB ltac:(lia) ltac:(lia)
                  ltac:(unfold BASE; mlia) SF SL) as [F1 S1].
      destruct (frame_local_store s0 m _ (16 + BASE (s0 R_RSP)) 8 1 RB ltac:(lia) ltac:(lia)
                  ltac:(unfold BASE; mlia) F1 S1) as [F2 S2].
      split. unfold twf. cb_reg. split. exact F2. split. exact S2. split. reflexivity. exact OK.
      split; [|lia].
      apply tbl_store. intros o O1 O2. novl. apply tbl_store. intros o O1 O2. novl. rewrite <- LE. exact TB.
    + apply N.eqb_neq in BC. apply N.eqb_eq in BC0.
      assert (LL: L = Lh) by (destruct (N.lt_ge_cases L Lh) as [H|H]; [exfalso; exact (NH L H BC0) | lia]).
      assert (LN': L < Ln)
        by (destruct (N.lt_ge_cases L Ln) as [H|H]; [exact H | exfalso; apply BC; replace L with Ln by lia; exact ZN]).
      split. right. split. reflexivity. intros a A. lia.
      split. exact SF. split. apply epi_rsp, RB.
      epi_cs RB SL.
    + apply N.eqb_neq in BC. apply N.eqb_neq in BC0.
      assert (LN': L < Ln)
        by (destruct (N.lt_ge_cases L Ln) as [H|H]; [exact H | exfalso; apply BC; replace L with Ln by lia; exact ZN]).
      assert (LH': L < Lh)
        by (destruct (N.lt_ge_cases L Lh) as [H|H]; [exact H | exfalso; apply BC0; replace L with Lh by lia; exact ZH]).
      assert (C6: X m n L >> 6 < 4) by (rewrite N.shiftr_div_pow2; apply N.div_lt_upper_bound; cbn; lia).
      exists (L + 1). split. lia. split. lia. split. mlia. split. reflexivity. split. reflexivity.
      destruct (frame_local_store s0 m (s2 V_MEM64) (64 + BASE (s0 R_RSP) + X m n L * 8) 8 (1 + L) RB
                  ltac:(lia) ltac:(lia) ltac:(unfold BASE; mlia) SF SL) as [F1 S1].
      destruct (frame_local_store s0 m _ (32 + BASE (s0 R_RSP) + (X m n L >> 6) * 8) 8
                  (s2 V_MEM64 Ⓠ[32 + BASE (s0 R_RSP) + (X m n L >> 6) * 8] .| 1 << X m n L mod 64) RB
                  ltac:(lia) ltac:(lia) ltac:(unfold BASE; mlia) F1 S1) as [F2 S2].
      split. unfold twf. cb_reg. split. exact F2. split. exact S2. split. reflexivity. exact OK.
      apply tbl_step. unfold BASE; apply N.mod_lt; discriminate. lia. exact TB.
Qed.
Print Assumptions twoway_correct.
