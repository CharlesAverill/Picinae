(* strcmp -- AVX2 implementation (__strcmp_avx2), short-string case

   SEMANTICS
   ---------
   strcmp(p, q) compares the C strings at p and q and returns the signed
   difference of the first bytes that differ (or 0 at a common terminator).
   On AVX2 machines glibc's IFUNC resolver selects __strcmp_avx2.  It compares
   32 bytes at a time.  In 2.44 it builds the complement of the stop mask:
   VPCMPEQB(p, q) marks equal bytes, VPCMPEQB(0, p) marks the terminator, and
   VPANDN keeps the lanes that are equal and not the terminator; VPMOVMSKB
   gives a 32-bit "continue" mask.  INC of that mask is zero exactly when all
   32 lanes continue; otherwise its lowest set bit is the first stop -- a
   byte that differs or is the terminator -- which TZCNT finds, and the two
   bytes there are subtracted.  The page test is SHL EAX,20 of (p | q) and
   CMP with 0xf8000000.

   This file proves the common short-string case: the first stop is within the
   first 32 bytes (K < 32) and both pointers are at least 128 bytes from a
   page end, so the first 32-byte block decides the result.  The four-block
   path, the 128-byte loop and the page-straddling path are unreachable under
   these preconditions (refuted by False invariants) and a full proof of them
   is left for later.

   SPECIFICATION (man 3 strcmp, Linux man-pages, Ubuntu 22.04)
   -------------------------------------------------------------
     int strcmp(const char *s1, const char *s2);
     RETURN VALUE: an integer less than, equal to, or greater than zero if s1
     is found, respectively, to be less than, to match, or be greater than s2.

   REPAIR NOTES (glibc 2.35 -> 2.44)
   ---------------------------------
   Ported from ../claude/amd64_strcmp_avx2_proof.v (the glibc 2.35 proof of strcmp_avx2_amd64)
   by repair/port_proof.py.  Unchanged instructions: 38 of 266.
   Mechanical change (addresses only): the code addresses in the invariant,
   exit and table matches and the entry point were moved to the 2.44 lift:
     0 -> 0x29ec50, 71 -> 0x29ec94
   Not mapped automatically (changed code): 34, 38, 42, 46, 54, 176, 880
   Hand changes: the 2.44 first-block code differs from 2.35 (the continue
     mask above instead of the stop mask, and a new page test), so the
     proof script and its mask lemmas were rewritten; the specification,
     invariant set and postcondition are unchanged:
     * the stop-mask lemmas (sspec, sspec_build, sspec_first) were replaced
       by cspec (the continue mask), cspec_build (VPCMPEQB, VPCMPEQB with
       zero, VPANDN, VPMOVMSKB), cspec_first and inc_tz (INC then TZCNT
       gives the index of the first clear bit); helpers byte_getmem_mod,
       bit7_if, testbit_byte7 and byte0;
     * TZCNT ECX,ECX is stepped with tzcnt32_cc_stmt/tzcnt32_cc_exec, a copy
       of amd64_avx2.v's tzcnt32_exec with RCX in place of RAX;
     * the page test: page_shl ((p | q) << 20 mod 2^32 <= 0xf8000000) and
       page_jump (so the JA is not taken) replace page_test0;
     * the stepping dispatch (sc_simd) names the 2.44 SIMD addresses.

   PROVENANCE
   ----------
   Binary:  /usr/lib/x86_64-linux-gnu/libc.so.6, glibc 2.44-1ubuntu2 (Ubuntu 26.10)
            sha256 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
            symbol FUN_0029ec50 at Ghidra address 0x29ec50 (image base 0x100000)
   Lifter:  Ghidra 12.1 (headless, PyGhidra) with the x86 SLEIGH patch in
            lifter/sleigh, + the pcode2coq copy in lifter/pcode2coq (l35 IL style,
            which reproduces the IL of the 2.35 lifts), driven by lifter/lift.ps1;
            see strcmp_avx2_amd64.v (global addresses).
   Model:   This specification and proof were written by Claude Opus 4.8
            (claude-opus-4-8), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = p, RSI = q; m = memory on entry.  K is the index of the
            first stop: the bytes p+0..p+K-1 equal q+0..q+K-1 and are nonzero,
            and the byte at p+K either differs from q+K or is 0 (scmp m p q K).
            K < 32, and (p | q) mod 4096 <= 0xf80 (both at least 128 bytes from
            a page end).
   Output:  On return, EAX = (m[p+K] - m[q+K]) mod 2^32 (zero-extended bytes
            subtracted as 32-bit); RSP is unchanged.  strcmp writes no memory.
 *)

Require Import Picinae_amd64.
Require Import strcmp_avx2_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Require Import amd64_common amd64_simd amd64_avx2.
Import ListNotations.
Open Scope N.

Theorem strcmp_avx2_nwc: forall s2 s1, strcmp_avx2_amd64 s1 = strcmp_avx2_amd64 s2.
Proof. reflexivity. Qed.

Theorem strcmp_avx2_welltyped: welltyped_prog x64typctx strcmp_avx2_amd64.
Proof. Picinae_typecheck. Qed.

Theorem strcmp_avx2_preserves_memory:
  forall_endstates strcmp_avx2_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem strcmp_avx2_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates strcmp_avx2_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(** * The stop condition and its mask *)

(* First stop index: p and q agree and are nonzero up to K, and at K they
   differ or p terminates. *)
Definition scmp (m:memory) p q K :=
  (forall k, k < K -> m Ⓑ[p ⊕ k] = m Ⓑ[q ⊕ k] /\ m Ⓑ[p ⊕ k] <> 0) /\
  (m Ⓑ[p ⊕ K] <> m Ⓑ[q ⊕ K] \/ m Ⓑ[p ⊕ K] = 0).

Definition stopb (a b:N) := negb (a =? b) || (a =? 0).

(* 2.44 builds the complement of the stop mask: bit j of r is set when the
   bytes at p+j and q+j agree and are not the terminator. *)
Definition cspec (r:N) (m:memory) p q :=
  r < 2^32 /\ forall j, j < 32 -> N.testbit r j = negb (stopb (m Ⓑ[p ⊕ j]) (m Ⓑ[q ⊕ j])).

Lemma byte_getmem_mod: forall (m:memory) a i, i < 32 -> byte (getmem 64 LittleE 32 m a) i = m Ⓑ[a ⊕ i].
Proof.
  intros m a i I. unfold byte. apply byte_of_getmem. exact I.
Qed.

Lemma bit7_if: forall b:bool, N.testbit (if b then 255 else 0) 7 = b.
Proof. intros [|]; reflexivity. Qed.

Lemma testbit_byte7: forall y j, N.testbit y (8*j+7) = N.testbit (byte y j) 7.
Proof. intros y j. rewrite byte_testbit. change (7 <? 8) with true. cbn [andb]. f_equal. lia. Qed.

(* The first stop is the first clear bit of the continue mask. *)
Lemma cspec_first: forall r m p q K, cspec r m p q -> scmp m p q K -> K < 32 ->
  (forall j, j < K -> N.testbit r j = true) /\ N.testbit r K = false.
Proof.
  intros r m p q K [RB M] [NH ST] K32. split.
  - intros j J. rewrite (M j ltac:(lia)). destruct (NH j J) as [EQ NZ]. unfold stopb.
    rewrite EQ in *. rewrite N.eqb_refl. cbn [negb orb].
    destruct (N.eqb_spec (m Ⓑ[q ⊕ j]) 0); [contradiction | reflexivity].
  - rewrite (M K K32). unfold stopb. destruct ST as [D|Z].
    + rewrite (proj2 (N.eqb_neq _ _) D). reflexivity.
    + rewrite Z, N.eqb_refl, Bool.orb_true_r. reflexivity.
Qed.

(* INC then TZCNT on the continue mask: the result is the index of its first
   clear bit. *)
Lemma inc_tz: forall r K, K < 32 ->
  (forall j, j < K -> N.testbit r j = true) -> N.testbit r K = false ->
  (r + 1) mod 2^32 <> 0 /\ fst (N.iter 33 (tz_step 32) (0, (r + 1) mod 2^32)) = K.
Proof.
  intros r K K32 LO HK.
  assert (LOW: r mod 2^(K+1) = N.ones K).
  { apply N.bits_inj; intro j. destruct (N.ltb_spec j (K+1)).
    - rewrite N.mod_pow2_bits_low by lia. destruct (N.ltb_spec j K).
      + rewrite N.ones_spec_low by lia. apply LO; lia.
      + rewrite N.ones_spec_high by lia. replace j with K by lia. exact HK.
    - rewrite N.mod_pow2_bits_high by lia. rewrite N.ones_spec_high by lia. reflexivity. }
  set (h := r / 2^(K+1)).
  assert (E: r + 1 = (2 * h + 1) * 2^K).
  { pose proof (N.div_mod r (2^(K+1)) (N.pow_nonzero 2 _ ltac:(discriminate))) as D.
    rewrite LOW, N.ones_equiv in D. fold h in D.
    pose proof (N.pow_nonzero 2 K ltac:(discriminate)) as A.
    rewrite N.pow_add_r in D. change (2^1) with 2 in D.
    rewrite D, <- N.add_assoc, N.add_1_r, N.succ_pred by exact A. ring. }
  set (X := (r+1) mod 2^32).
  assert (XB: forall j, j < 32 -> N.testbit X j = N.testbit (r+1) j)
    by (intros j J; unfold X; apply N.mod_pow2_bits_low; exact J).
  assert (BL: forall j, j < K -> N.testbit X j = false).
  { intros j J. rewrite XB by lia. rewrite E. apply N.mul_pow2_bits_low. exact J. }
  assert (BK: N.testbit X K = true).
  { rewrite XB by exact K32. rewrite E, N.mul_pow2_bits_high, N.sub_diag by lia. apply N.testbit_odd_0. }
  assert (NZ: X <> 0) by (intro Z; rewrite Z, N.bits_0 in BK; discriminate).
  split. exact NZ.
  assert (XLT: X < 2^32) by (apply N.mod_lt; discriminate).
  destruct (tz_result 32 X ltac:(lia) XLT) as [_ T]. destruct (T NZ) as [T32 [TB TL]].
  change (N.succ 32) with 33 in T32, TB, TL. set (t := fst (N.iter 33 (tz_step 32) (0, X))) in *.
  destruct (N.lt_trichotomy t K) as [H|[H|H]].
  - rewrite (BL t H) in TB. discriminate.
  - exact H.
  - rewrite (TL K H) in BK. discriminate.
Qed.

(** * TZCNT ECX, ECX *)

Definition tzcnt32_cc_stmt : stmt :=
  Move (V_TEMP 0x480200) (Word 0x0 32) $;
  Move (V_TEMP 0x480300) (Extract 31 0 (Var R_RCX)) $;
  Rep (Word 33 32) (tz_body 32 0x480200 0x480300) $;
  Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x480200)) (Word 0x0 32)))) $;
  Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
  Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Var (V_TEMP 0x480200))) $;
  Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX))).

(* The proof of tzcnt32_exec in amd64_avx2.v, with RCX for RAX. *)
Lemma tzcnt32_cc_exec: forall s c' s' x,
  exec_stmt archtyps s tzcnt32_cc_stmt c' s' x ->
  let X := xbits (s R_RCX) 0 32 in
  let r := fst (N.iter 33 (tz_step 32) (0, X)) in
  x = None /\ reset_temps s s' = update (update (update s R_ZF (N.b2n (r =? 0))) R_CF (N.b2n (X =? 0))) R_RCX r.
Proof.
  intros s c' s' x XS X r. unfold tzcnt32_cc_stmt in XS.
  do 2 (apply seq_move_inv in XS; destruct XS as [?n [?w [?E XS]]]).
  inv_exp E. inv_exp E0. ev_in XS.
  inversion XS; subst; [ match goal with H: exec_stmt _ _ (Rep _ _) _ _ (Some _) |- _ =>
    apply (tz_rep_exec 32 0x480200 0x480300) in H; [destruct H as [H _]; discriminate|lia|discriminate|upd regs_not_temp; reflexivity|upd regs_not_temp; reflexivity] end |].
  match goal with H: exec_stmt _ _ (Rep _ _) _ _ None, H2: exec_stmt _ _ _ _ _ _ |- _ =>
    apply (tz_rep_exec 32 0x480200 0x480300) in H; [destruct H as [_ [-> [R0 RO]]]|lia|discriminate|upd regs_not_temp; reflexivity|upd regs_not_temp; reflexivity];
    rename H2 into XT end.
  do 3 (apply seq_move_inv in XT; destruct XT as [?n [?w [?E XT]]]).
  apply move_inv in XT. destruct XT as [?n [?w [?E [-> [-> ->]]]]].
  repeat match goal with H: eval_exp _ _ _ _ _ |- _ => inv_exp H end. typs regs_not_temp. ev.
  split. reflexivity.
  assert (RX: s2 R_RCX = s R_RCX)
    by (rewrite RO by (apply regs_not_temp; discriminate); upd regs_not_temp; reflexivity).
  upd regs_not_temp. rewrite RX, R0. upd regs_not_temp. change (N.succ 31) with 32. change (N.succ 63) with 64.
  change (N.succ 32) with 33. fold X. fold r.
  assert (RB: r < 2^32).
  { destruct (tz_result 32 X ltac:(lia) (xbits_bound (s R_RCX) 0 32)) as [Z NZ]. change (N.succ 32) with 33 in Z, NZ. fold r in Z, NZ.
    destruct (N.eq_dec X 0) as [X0|X0]. rewrite (Z X0). reflexivity.
    destruct (NZ X0) as [R _]. eapply N.lt_trans. exact R. reflexivity. }
  replace (xbits (cbits (xbits (s R_RCX) 32 64) 32 r) 0 32) with r.
  2:{ symmetry. apply N.bits_inj. intro j. rewrite xbits_spec, cbits_testbit by exact RB. rewrite N.add_0_r.
      destruct (N.ltb_spec j 32). apply Bool.andb_true_r.
      rewrite Bool.andb_false_r. symmetry; exact (bound_hibits_zero 32 r j RB H). }
  replace (N.b2n (r =? 0) mod 2^1) with (N.b2n (r =? 0)) by (destruct (r =? 0); reflexivity).
  replace (N.b2n (X =? 0) mod 2^1) with (N.b2n (X =? 0)) by (destruct (X =? 0); reflexivity).
  apply reset_eq.
  - intros v V. unfold update.
    destruct (v == R_RCX); [reflexivity|]. destruct (v == R_CF); [reflexivity|]. destruct (v == R_ZF); [reflexivity|].
    rewrite RO by (apply regs_not_temp; exact V). unfold update.
    destruct (v == V_TEMP 0x480300) as [->|]; [exfalso; apply V; reflexivity|].
    destruct (v == V_TEMP 0x480200) as [->|]; [exfalso; apply V; reflexivity|]. reflexivity.
  - intros v V. unfold update.
    destruct (v == R_RCX) as [->|]; [discriminate|]. destruct (v == R_CF) as [->|]; [discriminate|].
    destruct (v == R_ZF) as [->|]; [discriminate|]. reflexivity.
Qed.

(* The page test: ((p | q) << 20) mod 2^32 is at most 0xf8000000 when
   neither string is within 128 bytes of a page end. *)
Lemma page_shl: forall p q, (p .| q) mod 4096 <= 3968 ->
  ((p .| q) << 20) mod 2^32 <= 4160749568.
Proof.
  intros p q H. rewrite N.shiftl_mul_pow2.
  assert (M: forall x, (x * 2^20) mod 2^32 = (x mod 2^12) * 2^20)
    by (intro x; change (2^32) with (2^12 * 2^20); apply N.mul_mod_distr_r; discriminate).
  rewrite M. change (2^12) with 4096. change (2^20) with 1048576. lia.
Qed.

(* So JA (CF = 0 and ZF = 0 after CMP EAX,0xf8000000) is not taken. *)
Lemma page_jump: forall p q z, (p .| q) mod 4096 <= 3968 ->
  ((if ((p .| q) << 20) mod 2^32 <? 4160749568 then 1 else 0)
   .| (if (2^27 + ((p .| q) << 20)) mod 2^32 =? 0 then 1 else 0)) .^ 1 = N.pos z -> False.
Proof.
  intros p q z PS. pose proof (page_shl p q PS) as PG.
  destruct (N.ltb_spec (((p .| q) << 20) mod 2^32) 4160749568) as [L|L].
  - destruct (_ =? 0); intro H; vm_compute in H; discriminate.
  - assert (E: ((p .| q) << 20) mod 2^32 = 4160749568) by lia.
    rewrite <- N.add_mod_idemp_r, E by discriminate. intro H; vm_compute in H; discriminate.
Qed.

Lemma byte0: forall j, byte 0 j = 0.
Proof.
  intro j. apply N.bits_inj; intro i. unfold byte. rewrite xbits_spec, N.bits_0.
  first [reflexivity | apply Bool.andb_false_r].
Qed.

(* VPCMPEQB with q, VPCMPEQB with zero, VPANDN, VPMOVMSKB: the continue mask. *)
Lemma cspec_build: forall r y y0 (m:memory) p q,
  movmsk_spec 32 r ((N.lnot y0 (2^8) .& y) mod 2^256) ->
  cmpeq_spec 32 y0 0 (m Ⓨ[p]) -> cmpeq_spec 32 y (m Ⓨ[p]) (m Ⓨ[q]) -> cspec r m p q.
Proof.
  intros r y y0 m p q [RB MK] C0 C. split. exact RB. intros j J.
  rewrite MK by exact J. rewrite N.mod_pow2_bits_low by lia.
  rewrite N.land_spec, N.lnot_spec_low by (change (2^8) with 256; lia).
  rewrite !testbit_byte7, (C0 j J), (C j J), !bit7_if, byte0, !byte_getmem_mod by exact J.
  unfold stopb. rewrite (N.eqb_sym 0).
  destruct (_ =? 0), (_ =? _); reflexivity.
Qed.

(** * Specification *)

Definition sc_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with 0x29ec94 => true | _ => false end | _ => false end.

Definition sc_post (m p q K rsp:N) (s':store) :=
  s' R_RAX mod 2^32 = msub 32 (m Ⓑ[p ⊕ K]) (m Ⓑ[q ⊕ K]) /\ s' R_RSP = rsp /\ s' V_MEM64 = m.

Definition sc_invs (m p q K rsp:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0x29ec50 => Some (st V_MEM64 = m /\ st R_RDI = p /\ st R_RSI = q /\ st R_RSP = rsp)
  | 0x29ec94 => Some (sc_post m p q K rsp st)
  (* four-block path, page-straddle path: unreachable when K < 32 and page-safe *)
  | 0x29ece0 | 0x29ef90 => Some False
  | _ => None
  end | _ => None end.

(** * Per-instruction SIMD stepping *)

Ltac simd_step L :=
  eapply NIStep; [reflexivity|reflexivity|];
  let c1 := fresh "c" in let s1 := fresh "s" in let x1 := fresh "x" in let XS := fresh "XS" in
  intros c1 s1 x1 XS; L XS; try rewrite exitof_none;
  try lazymatch goal with |- context [ exitof (N.add ?a ?b) ] => simpl (N.add a b) end;
  try lazymatch goal with |- context [ Addr (N.add ?a ?b) ] => simpl (N.add a b) end.

Ltac nt := let k := fresh in let H := fresh in intros k H; discriminate.

Ltac cmpeq_rld := simd_step ltac:(fun XS =>
  apply vpcmpeqb_rld_exec in XS; [| reflexivity | reflexivity | nt | nt | discriminate];
  let CE := fresh "CE" in let y := fresh "y" in destruct XS as [-> [y [CE ->]]]).
Ltac cmpeq_rr := simd_step ltac:(fun XS =>
  apply vpcmpeqb_rr_exec in XS; [| reflexivity];
  let CE := fresh "CE" in let y := fresh "y" in destruct XS as [-> [y [CE ->]]]).
Ltac movmsk := simd_step ltac:(fun XS =>
  apply vpmovmskb_rst_exec in XS; [| nt | reflexivity];
  let MK := fresh "MK" in let r := fresh "r" in destruct XS as [-> [r [MK ->]]]).
Ltac tz32cc := simd_step ltac:(fun XS =>
  apply tzcnt32_cc_exec in XS; cbv zeta in XS; destruct XS as [-> ->]).

Ltac sc_simd :=
  lazymatch goal with |- nextinv _ _ _ _ ((Addr ?a0, _) :: _) =>
  let a := eval vm_compute in a0 in
  lazymatch a with
  | 0x29ec6f => cmpeq_rld | 0x29ec73 => cmpeq_rr | 0x29ec7b => movmsk | 0x29ec83 => tz32cc
  end end.
Ltac sc_run := repeat (first [sc_simd | x64_step]).

Ltac ignore_vars v ::= constr:(match v with R_AF | R_PF => true | _ => false end).

Theorem strcmp_avx2_correct:
  forall st t s' x' m p q K rsp
         (ENTRY: startof t (x',s') = (Addr 0x29ec50, st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (P: st R_RDI = p) (Q: st R_RSI = q) (RSP: st R_RSP = rsp)
         (SC: scmp m p q K) (K32: K < 32) (PS: (p .| q) mod 4096 <= 3968),
  satisfies_all strcmp_avx2_amd64 (sc_invs m p q K rsp) sc_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply strcmp_avx2_welltyped. intro MDL1.
  clear - PRE MDL1 SC K32 PS. rename t1 into t.
  destruct_inv 64 PRE.
  - (* entry through the page test and the first block *)
    destruct PRE as [MEM [P [Q RSP]]].
    sc_run.
    all: repeat match goal with H: movmsk_spec _ _ _ |- _ => progress upd_in regs_not_temp H end.
    all: repeat match goal with H: cmpeq_spec _ _ _ _ |- _ => progress upd_in regs_not_temp H end.
    all: try match goal with
         | CE: cmpeq_spec 32 ?y (getmem _ _ 32 ?mm ?pp) (getmem _ _ 32 ?mm ?qq),
           CE0: cmpeq_spec 32 ?y0 0 _,
           MK: movmsk_spec 32 ?r _ |- _ =>
             pose proof (cspec_build _ _ _ mm pp qq MK CE0 CE) as CS;
             destruct (cspec_first _ _ _ _ _ CS SC K32) as [LO HK];
             destruct (inc_tz _ _ K32 LO HK) as [NZ TZ]
         end.
    (* three goals: four-block (False), the result, page-straddle (False) *)
    + (* four-block entry unreachable: the continue mask is not all ones *)
      exfalso. apply N.eqb_eq in BC0. rewrite N.add_comm in BC0. exact (NZ BC0).
    + (* the result at the first stop *)
      upd regs_not_temp.
      replace (xbits ((1 + r) mod 2^32) 0 32) with ((r + 1) mod 2^32)
        by (unfold xbits; rewrite N.shiftr_0_r, N.add_comm, N.mod_mod by discriminate; reflexivity).
      rewrite TZ.
      split; [|split; [exact RSP | reflexivity]].
      reflexivity.
    + (* page-straddle entry unreachable: both pointers are page-safe *)
      exfalso. exact (page_jump p q _ PS BC).
Qed.
