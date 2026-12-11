(* _find_next_bit -- find the next set bit in a bitmap  (Linux 6.18.67, lib/find_bit.c, x86_64)

   SEMANTICS
   ---------
   _find_next_bit(addr, size, start) returns the index of the first set bit at or after
   start and below size, or size if there is none (or if start >= size).  It masks the
   first word below start, then scans whole words, and finishes with TZCNT and a
   min with size (CMOVA).

   SPECIFICATION (see ../POSTCONDITIONS.md, "_find_next_bit")
   ------------------------------------------------------
   The find_next_bit kernel-doc in include/linux/find.h: "Returns the bit number for the
   next set bit.  If no bits are set, returns @size."  The start >= size case is from
   the source (FIND_NEXT_BIT in lib/find_bit.c).  Bit i is bit i mod 64 of the
   little-endian word at addr ⊕ 8*(i/64).  Postcondition fnb_post: if size <= start
   then RAX = size; otherwise start <= RAX <= size, bit RAX is set when RAX < size,
   and every bit in [start, RAX) is clear.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol _find_next_bit at 0xffffffff81620c10 (98 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk__find_next_bit_amd64.v.
            TZCNT is lifted as a bounded two-variable Rep loop; tzcnt64_rdx_exec (here)
            and tz_result (../../../claude_glibc_2_44/amd64_simd.v) give its value.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = addr, RSI = size, RDX = start.  Precondition: size + 64 <= 2^64, so
            the word-index arithmetic (k+1)*64 cannot wrap.
   Output:  At either RET, fnb_post m addr size start RAX.
   Frame:   RSP is unchanged at the RET.  Memory and callee-saved registers are not
            modified.
   Invariants: word loop 0xffffffff81620c54 (R8 = k, bits [start, 64k) clear);
     before TZCNT 0xffffffff81620c61 (RDX = the nonzero masked word k).
   fnb_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk__find_next_bit_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List FunctionalExtensionality.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common amd64_simd amd64_avx2.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset.
Open Scope N.

Theorem fnb_nwc: forall s2 s1, lk__find_next_bit_amd64 s1 = lk__find_next_bit_amd64 s2.
Proof. reflexivity. Qed.

Theorem fnb_welltyped: welltyped_prog x64typctx lk__find_next_bit_amd64.
Proof. exact welltyped. Qed.

Theorem fnb_preserves_memory:
  forall_endstates lk__find_next_bit_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem fnb_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk__find_next_bit_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* TZCNT RDX,RDX as lifted (amd64_avx2.v has the RAX form). *)
Definition tzcnt64_rdx_stmt : stmt :=
  Move (V_TEMP 0x480900) (Word 0x0 64) $;
  Move (V_TEMP 0x480a00) (Var R_RDX) $;
  Rep (Word 65 64) (tz_body 64 0x480900 0x480a00) $;
  Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x480900)) (Word 0x0 64)))) $;
  Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
  Move R_RDX (Var (V_TEMP 0x480900)).

Lemma tzcnt64_rdx_exec: forall s c' s' x,
  exec_stmt archtyps s tzcnt64_rdx_stmt c' s' x ->
  let X := s R_RDX in
  let r := fst (N.iter 65 (tz_step 64) (0, X)) in
  x = None /\ reset_temps s s' = update (update (update s R_ZF (N.b2n (r =? 0))) R_CF (N.b2n (X =? 0))) R_RDX r.
Proof.
  intros s c' s' x XS X r. unfold tzcnt64_rdx_stmt in XS.
  do 2 (apply seq_move_inv in XS; destruct XS as [?n [?w [?E XS]]]).
  inv_exp E. inv_exp E0. ev_in XS.
  match goal with T: _ R_RDX = Some _ |- _ => vm_compute in T; injection T; clear T; intro T; subst_eq T end.
  inversion XS; subst; [ match goal with H: exec_stmt _ _ (Rep _ _) _ _ (Some _) |- _ =>
    apply (tz_rep_exec 64 0x480900 0x480a00) in H; [destruct H as [H _]; discriminate|lia|discriminate|upd regs_not_temp; reflexivity|upd regs_not_temp; reflexivity] end |].
  match goal with H: exec_stmt _ _ (Rep _ _) _ _ None, H2: exec_stmt _ _ _ _ _ _ |- _ =>
    apply (tz_rep_exec 64 0x480900 0x480a00) in H; [destruct H as [_ [-> [R0 RO]]]|lia|discriminate|upd regs_not_temp; reflexivity|upd regs_not_temp; reflexivity];
    rename H2 into XT end.
  do 2 (apply seq_move_inv in XT; destruct XT as [?n [?w [?E XT]]]).
  apply move_inv in XT. destruct XT as [?n [?w [?E [-> [-> ->]]]]].
  repeat match goal with H: eval_exp _ _ _ _ _ |- _ => inv_exp H end. typs regs_not_temp. ev.
  split. reflexivity.
  assert (RXd: s2 R_RDX = s R_RDX)
    by (rewrite RO by (apply regs_not_temp; discriminate); upd regs_not_temp; reflexivity).
  upd regs_not_temp. rewrite RXd, R0. upd regs_not_temp.
  change (N.succ 64) with 65. fold X. fold r.
  replace (N.b2n (r =? 0) mod 2^1) with (N.b2n (r =? 0)) by (destruct (r =? 0); reflexivity).
  replace (N.b2n (X =? 0) mod 2^1) with (N.b2n (X =? 0)) by (destruct (X =? 0); reflexivity).
  apply reset_eq.
  - intros v V. unfold update.
    destruct (v == R_RDX); [reflexivity|]. destruct (v == R_CF); [reflexivity|]. destruct (v == R_ZF); [reflexivity|].
    rewrite RO by (apply regs_not_temp; exact V). unfold update.
    destruct (v == V_TEMP 0x480a00) as [->|]; [exfalso; apply V; reflexivity|].
    destruct (v == V_TEMP 0x480900) as [->|]; [exfalso; apply V; reflexivity|]. reflexivity.
  - intros v V. unfold update.
    destruct (v == R_RDX) as [->|]; [discriminate|]. destruct (v == R_CF) as [->|]; [discriminate|].
    destruct (v == R_ZF) as [->|]; [discriminate|]. reflexivity.
Qed.

(* Bit i of the bitmap at addr: bit i mod 64 of word i/64. *)
Definition bit (m:memory) (addr i:N) := N.testbit (m Ⓠ[addr ⊕ 8*(i/64)]) (i mod 64).

(* find_next_bit(addr, size, start) = r *)
Definition fnb_post (m:memory) (addr size start r:N) :=
  (size <= start -> r = size) /\
  (start < size -> start <= r <= size /\ (r < size -> bit m addr r = true) /\
                   forall i, start <= i < r -> bit m addr i = false).

Lemma bit_word: forall m addr k j, j < 64 ->
  bit m addr (64*k + j) = N.testbit (m Ⓠ[addr + k*8]) j.
Proof.
  intros. unfold bit.
  replace ((64*k + j) / 64) with k by (apply N.div_unique with j; lia).
  replace ((64*k + j) mod 64) with j by (apply N.mod_unique with k; lia).
  rewrite <- (getmem_mod_l _ _ _ m (addr + k*8)). do 3 f_equal. lia.
Qed.

Lemma bit_split: forall m addr i,
  bit m addr i = N.testbit (m Ⓠ[addr + (i/64)*8]) (i mod 64).
Proof.
  intros. rewrite (N.div_mod i 64) at 1 by discriminate. apply bit_word, N.mod_lt. discriminate.
Qed.

Lemma mask_bit: forall s w j, s < 64 -> j < 64 ->
  N.testbit ((18446744073709551615 << s) mod 2^64 .& w) j = (s <=? j) && N.testbit w j.
Proof.
  intros s w j S J. rewrite N.land_spec, N.mod_pow2_bits_low by assumption.
  change 18446744073709551615 with (N.ones 64).
  destruct (N.leb_spec s j).
    rewrite N.shiftl_spec_high', N.ones_spec_low by lia. reflexivity.
    rewrite N.shiftl_spec_low by assumption. reflexivity.
Qed.

Lemma land_mod_lt: forall a b, (a mod 2^64) .& b < 2^64.
Proof.
  intros. eapply N.le_lt_trans. apply N.land_le_l. apply N.mod_lt. discriminate.
Qed.

Definition fnb_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81620c70 | 0xffffffff81620c71 => true
  | _ => false
  end | _ => false end.

Definition fnb_invs (m addr size start rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81620c10 => Some (s V_MEM64 = m /\ s R_RDI = addr /\ s R_RSI = size /\
                            s R_RDX = start /\ s R_RSP = rsp)
  (* scanning whole words: word k is next, bits start..64k-1 are clear *)
  | 0xffffffff81620c54 => Some (s V_MEM64 = m /\ s R_RDI = addr /\ s R_RAX = size /\ s R_RSP = rsp /\
                            start < size /\ exists k, s R_R8 = k /\ start < 64*k /\ 64*k < size /\
                            forall i, start <= i < 64*k -> bit m addr i = false)
  (* found a nonzero (masked) word k: RDX's set bits are exactly the set bits >= start of word k *)
  | 0xffffffff81620c61 => Some (s V_MEM64 = m /\ s R_RAX = size /\ s R_RSP = rsp /\
                            start < size /\ exists k, s R_R8 = 64*k /\ 64*k < size /\
                            s R_RDX <> 0 /\ s R_RDX < 2^64 /\
                            (forall j, j < 64 -> N.testbit (s R_RDX) j = true ->
                               start <= 64*k + j /\ bit m addr (64*k + j) = true) /\
                            (forall j, j < 64 -> N.testbit (s R_RDX) j = false -> start <= 64*k + j ->
                               bit m addr (64*k + j) = false) /\
                            forall i, start <= i < 64*k -> bit m addr i = false)
  | 0xffffffff81620c70 | 0xffffffff81620c71 => Some (fnb_post m addr size start (s R_RAX) /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem fnb_correct_lift:
  forall s t s' x' m addr size start rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81620c10,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (ADDR: s R_RDI = addr) (SIZE: s R_RSI = size)
         (START: s R_RDX = start) (RSP: s R_RSP = rsp)
         (SZ: size + 64 <= 2^64),
  satisfies_all lk__find_next_bit_amd64 (fnb_invs m addr size start rsp) fnb_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 SZ. rename t1 into t.
  destruct_inv 64 PRE.

  (* entry *)
  destruct PRE as [MEM [ADDR [SIZE [START RSP]]]].
  assert (Q6: start >> 6 = start / 64) by (rewrite N.shiftr_div_pow2; reflexivity).
  assert (DM: start = 64 * (start/64) + start mod 64) by (apply N.div_mod; discriminate).
  assert (RM: start mod 64 < 64) by (apply N.mod_lt; discriminate).
  (* every bit of word start/64 at or above start is clear when the masked word is 0 *)
  assert (Z0: (18446744073709551615 << start mod 64) mod 2^64 .& m Ⓠ[addr + (start/64)*8] = 0 ->
              forall i, start <= i < 64 * (start/64 + 1) -> bit m addr i = false).
    intros Z i I. rewrite bit_split.
    replace (i/64) with (start/64) by (apply N.div_unique with (i - 64*(start/64)); lia).
    assert (B := mask_bit (start mod 64) (m Ⓠ[addr + (start/64)*8]) (i mod 64) RM (N.mod_lt i 64 ltac:(discriminate))).
    rewrite Z, N.bits_0 in B. replace (i mod 64) with (i - 64*(start/64)) in * by
      (apply N.mod_unique with (start/64); lia).
    rewrite (proj2 (N.leb_le _ _)) in B by lia. symmetry. exact B.
  repeat x64_step; rewrite ?Q6 in *; eqb_to_prop_lk;
    try assert (SS: start < size) by
      (destruct (N.ltb_spec size start), (N.eqb_spec size start); simpl in BC; try discriminate; lia).
    (* first word clear, more words: loop *)
    rewrite N.shiftl_mul_pow2, N.mod_small in BC1 by (change (2^6) with 64; lia).
    change (2^6) with 64 in BC1.
    repeat (split; [reflexivity || assumption|]).
    exists (1 + start/64). split. reflexivity. split. lia. split. lia.
    intros i I. apply Z0. assumption. lia.
    (* first word clear, no more words: size *)
    rewrite N.shiftl_mul_pow2, N.mod_small in BC1 by (change (2^6) with 64; lia).
    change (2^6) with 64 in BC1.
    split; [|assumption]. split. reflexivity. intro. split. lia. split. lia.
    intros i I. apply Z0. assumption. lia.
    (* first word has a bit at or above start *)
    repeat (split; [reflexivity || assumption|]).
    exists (start/64). split. rewrite N.shiftl_mul_pow2. change (2^6) with 64. lia.
    split. lia. split. assumption. split. apply land_mod_lt.
    split. intros j J T. rewrite mask_bit in T by assumption. apply andb_prop in T. destruct T as [T1 T2].
      apply N.leb_le in T1. split. lia. rewrite bit_word by assumption. exact T2.
    split. intros j J T S. rewrite mask_bit in T by assumption.
      rewrite (proj2 (N.leb_le _ _)) in T by lia. rewrite bit_word by assumption. exact T.
    intros i I. lia.
    (* start >= size *)
    split; [|assumption]. split. reflexivity. intro.
    destruct (N.ltb_spec size start), (N.eqb_spec size start); simpl in BC; try discriminate; lia.

  (* whole-word loop *)
  destruct PRE as [MEM [ADDR [RAX [RSP [SS [k [R8 [SK [KS ZK]]]]]]]]].
  assert (ZW: m Ⓠ[addr + k*8] = 0 -> forall i, 64*k <= i < 64*k + 64 -> bit m addr i = false).
    intros Z i I. replace i with (64*k + (i - 64*k)) by lia. rewrite bit_word by lia.
    rewrite Z. apply N.bits_0.
  assert (K1: (1 + k) * 64 < 2^64) by lia.
  repeat x64_step; eqb_to_prop_lk;
    try rewrite N.shiftl_mul_pow2, N.mod_small in BC0 by (change (2^6) with 64; lia);
    change (2^6) with 64 in *.
    (* word k clear, more words *)
    repeat (split; [reflexivity || assumption|]).
    exists (k+1). split. rewrite N.mod_small by lia. apply N.add_comm. split. lia. split. lia.
    intros i I. destruct (N.lt_ge_cases i (64*k)). apply ZK; lia. apply ZW; [assumption|lia].
    (* word k clear, last word: size *)
    split; [|assumption]. split. intro; reflexivity. intro. split. lia. split. lia.
    intros i I. destruct (N.lt_ge_cases i (64*k)). apply ZK; lia. apply ZW; [assumption|lia].
    (* word k has a set bit *)
    repeat (split; [reflexivity || assumption|]).
    exists k. split. rewrite N.shiftl_mul_pow2, N.mod_small; change (2^6) with 64; lia.
    split. assumption. split. assumption. split. apply getmem_bound.
    split. intros j J T. split. lia. rewrite bit_word by assumption. exact T.
    split. intros j J T S. rewrite bit_word by assumption. exact T.
    exact ZK.

  (* tzcnt on the nonzero word, then min with size *)
  destruct PRE as [MEM [RAX [RSP [SS [k [R8 [KS [NZ [RB [TB [FB ZK]]]]]]]]]]].
  destruct (tz_result 64 (s1 R_RDX) ltac:(lia) RB) as [_ TR]. destruct (TR NZ) as [R64 [RT RL]].
  set (r := fst (N.iter (N.succ 64) (tz_step 64) (0, s1 R_RDX))) in *.
  change (N.succ 64) with 65 in r.
  eapply NIStep; [reflexivity|reflexivity|].
  intros c1 s2 x1 XS.
  apply tzcnt64_rdx_exec in XS. cbv zeta in XS. destruct XS as [-> RST].
  rewrite RST, exitof_none. simpl (0xffffffff81620c61 + 5). fold r.
  assert (ADD: 64*k ⊕ r = 64*k + r) by (apply N.mod_small; lia).
  assert (SUB: msub 64 size (64*k) = size - 64*k) by mlia.
  (* bits from start up to 64k+r are clear *)
  assert (Z: forall i, start <= i < 64*k + r -> bit m addr i = false).
    intros i I. destruct (N.lt_ge_cases i (64*k)). apply ZK; lia.
    replace i with (64*k + (i - 64*k)) by lia. apply FB. lia. apply RL. lia. lia.
  destruct (TB r R64 RT) as [SR BR].
  repeat x64_step; rewrite ?ADD, ?SUB in *.
    (* 64k+r < size *)
    destruct (N.ltb_spec size (64*k + r)), (N.eqb_spec (size - 64*k) r); simpl in BC; try discriminate.
    split; [|assumption]. split. intro; lia. intro. split. lia. split. intro; exact BR. exact Z.
    (* size <= 64k+r *)
    assert (size <= 64*k + r) by
      (destruct (N.ltb_spec size (64*k + r)), (N.eqb_spec (size - 64*k) r); simpl in BC; try lia;
       contradiction BC; reflexivity).
    split; [|assumption]. split. intro; reflexivity. intro. split. lia. split. intro; lia.
    intros i I. apply Z. lia.
Qed.

Theorem fnb_correct:
  forall prog (SUB: lk__find_next_bit_amd64 ⊆2 prog)
         s t s' x' m addr size start rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81620c10,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (ADDR: s R_RDI = addr) (SIZE: s R_RSI = size)
         (START: s R_RDX = start) (RSP: s R_RSP = rsp)
         (SZ: size + 64 <= 2^64),
  satisfies_all prog (fnb_invs m addr size start rsp) fnb_exit ((x',s')::t).
Proof. intros. lift_to_prog lk__find_next_bit_amd64 fnb_invs fnb_correct_lift. Qed.
