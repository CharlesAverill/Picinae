(* __bitmap_andnot -- dst = b1 & ~b2 over the first bits bits  (Linux 6.18.67, lib/bitmap.c, x86_64)

   SEMANTICS
   ---------
   __bitmap_andnot(dst, b1, b2, bits) writes dst[k] = b1[k] & ~b2[k] for each full 64-bit
   word, then, if bits is not a multiple of 64, the last word masked to its low
   bits mod 64 bits (BITMAP_LAST_WORD_MASK).  It returns true iff some written word
   is nonzero.

   SPECIFICATION (see ../POSTCONDITIONS.md, "__bitmap_andnot")
   ----------------------------------------------------
   The source (lib/bitmap.c) and the bitmap_andnot kernel-doc in include/linux/bitmap.h
   ("Returns true if the result is non-zero").  With n = bits (the 32-bit argument):
     - result word k is wval m b1 b2 n k: b1[k] & ~b2[k], and for the last partial word
       also & N.ones (n mod 64);
     - memory is written m dst b1 b2 n (nwords n): the nwords n result words at dst,
       every other byte unchanged;
     - AL = 1 iff orw (the OR of the result words) is nonzero.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol __bitmap_andnot at 0xffffffff81618580 (101 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk___bitmap_andnot_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = dst, RSI = b1, RDX = b2, ECX = bits.  Precondition src_ok: each of b1
            and b2 is either dst itself (the in-place form bitmap_andnot(a, a, b)) or does
            not overlap dst over the nwords n words.
   Output:  At the RET, AL as above and memory = written m dst b1 b2 n (nwords n).
   Frame:   RSP is unchanged at the RET.  Callee-saved registers are not modified.
   Loop invariant (0xffffffff81618596): RDX = k < n/64, RSI = orw of words 0..k-1,
     memory = written ... k.  Reads of word k see the original value because only
     words below k have been written (read_word).
   bitmap_andnot_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk___bitmap_andnot_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset.
Open Scope N.

Theorem bitmap_andnot_nwc: forall s2 s1, lk___bitmap_andnot_amd64 s1 = lk___bitmap_andnot_amd64 s2.
Proof. reflexivity. Qed.

Theorem bitmap_andnot_welltyped: welltyped_prog x64typctx lk___bitmap_andnot_amd64.
Proof. exact welltyped. Qed.

Theorem bitmap_andnot_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk___bitmap_andnot_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* bits = n (the 32-bit argument).  Word k of a bitmap at b. *)
Definition word (m:memory) (b k:N) := m Ⓠ[b ⊕ 8*k].

(* Word k of the result: b1[k] & ~b2[k], with the last partial word masked to n mod 64 bits. *)
Definition wval (m:memory) (b1 b2 n k:N) :=
  if k <? n / 64 then word m b1 k .& N.lnot (word m b2 k) 64
  else word m b1 k .& N.lnot (word m b2 k) 64 .& (N.ones (n mod 64)).

(* Number of words written. *)
Definition nwords (n:N) := n / 64 + (if n mod 64 =? 0 then 0 else 1).

(* OR of the first k result words. *)
Fixpoint orw (m:memory) (b1 b2 n:N) (k:nat) : N :=
  match k with O => 0 | S k' => N.lor (orw m b1 b2 n k') (wval m b1 b2 n (N.of_nat k')) end.

(* Memory after writing the first cw result words. *)
Definition written (m:memory) (dst b1 b2 n cw a:N) :=
  let o := msub 64 a dst in
  if o <? 8*cw then xbits (wval m b1 b2 n (o/8)) (8*(o mod 8)) (8*(o mod 8)+8) else m Ⓑ[a].

(* A source bitmap is either the destination itself or disjoint from it. *)
Definition src_ok (dst b W:N) := b = dst \/ ~ overlap 64 dst (8*W) b (8*W).

Lemma noverlap_msub: forall a la b lb k, ~ overlap 64 a la b lb -> k < lb -> la <= msub 64 (b ⊕ k) a.
Proof.
  intros a la b lb k NO K. destruct (N.le_gt_cases la (msub 64 (b ⊕ k) a)) as [|LT]. assumption.
  exfalso. apply NO. exists (msub 64 (b ⊕ k) a), k. split. assumption. split. assumption.
  unfold msub. change (2^64) with 18446744073709551616. rewrite N.add_mod_idemp_l by discriminate.
  pose proof (N.mod_lt a 18446744073709551616 ltac:(discriminate)). lia.
Qed.

Lemma orw_succ: forall m b1 b2 n k,
  orw m b1 b2 n (N.to_nat (k+1)) = N.lor (orw m b1 b2 n (N.to_nat k)) (wval m b1 b2 n k).
Proof.
  intros. rewrite N2Nat.inj_add, Nat.add_1_r. simpl. rewrite N2Nat.id. reflexivity.
Qed.

(* A source word not yet overwritten still holds its original value. *)
Lemma read_word: forall (mem m:memory) dst b1 b2 n b cw k W,
  (forall a, mem Ⓑ[a] = written m dst b1 b2 n cw a) ->
  src_ok dst b W -> cw <= k -> k < W -> 8*W <= 2^64 ->
  mem Ⓠ[b + k*8] = word m b k.
Proof.
  intros mem m dst b1 b2 n b cw k W MEMI SOK CK KW WL. unfold word.
  rewrite <- (getmem_mod_l _ _ _ mem).
  replace ((b + k*8) mod 2^64) with (b ⊕ 8*k) by (f_equal; lia).
  apply getmem_frame_mem. intros a' A. rewrite <- !(getmem_1 _ LittleE), MEMI. unfold written.
  destruct (N.ltb_spec (msub 64 a' dst) (8*cw)) as [L|L]; [exfalso|reflexivity].
  assert (EA: a' mod 2^64 = b ⊕ (8*k + msub 64 a' (b ⊕ 8*k))) by mlia.
  destruct SOK as [E|NO].
    subst b. assert (msub 64 a' dst = 8*k + msub 64 a' (dst ⊕ 8*k)) by mlia. lia.
    assert (MA: msub 64 a' dst = msub 64 (b ⊕ (8*k + msub 64 a' (b ⊕ 8*k))) dst) by
      (rewrite <- EA; mlia).
    pose proof (noverlap_msub _ _ _ _ (8*k + msub 64 a' (b ⊕ 8*k)) NO ltac:(lia)). lia.
Qed.

(* Writing result word k extends the written prefix to k+1 words. *)
Lemma write_word: forall (mem m:memory) dst b1 b2 n k v,
  8*k + 8 <= 2^64 -> (forall a, mem Ⓑ[a] = written m dst b1 b2 n k a) -> v = wval m b1 b2 n k ->
  forall a, (setmem 64 LittleE 8 mem (dst + k*8) v) Ⓑ[a] = written m dst b1 b2 n (k+1) a.
Proof.
  intros mem m dst b1 b2 n k v KL MEMI V a.
  rewrite byte_setmem_cases by (try lia; reflexivity). rewrite MEMI. unfold written.
  destruct (N.ltb_spec (msub 64 a (dst + k*8)) 8) as [P|P].
    assert (O: msub 64 a dst = 8*k + msub 64 a (dst + k*8)) by mlia.
    rewrite O, (proj2 (N.ltb_lt _ _)) by lia.
    replace ((8*k + msub 64 a (dst + k*8)) / 8) with k by
      (apply N.div_unique with (msub 64 a (dst + k*8)); lia).
    replace ((8*k + msub 64 a (dst + k*8)) mod 8) with (msub 64 a (dst + k*8)) by
      (apply N.mod_unique with k; lia).
    subst v. reflexivity.
  assert (NO: ~ (8*k <= msub 64 a dst < 8*k+8)).
    intros [L1 L2]. assert (msub 64 a (dst + k*8) = msub 64 a dst - 8*k) by mlia. lia.
  destruct (N.ltb_spec (msub 64 a dst) (8*k)), (N.ltb_spec (msub 64 a dst) (8*(k+1))); try reflexivity; lia.
Qed.

Definition bitmap_andnot_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff816185e0 => true
  | _ => false
  end | _ => false end.

Definition bitmap_andnot_invs (m dst b1 b2 n rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81618580 => Some (s V_MEM64 = m /\ s R_RDI = dst /\ s R_RSI = b1 /\ s R_RDX = b2 /\
                            s R_RCX mod 2^32 = n /\ s R_RSP = rsp)
  | 0xffffffff81618596 => Some (s R_RDI = dst /\ s R_R9 = b1 /\ s R_R8 = b2 /\
                            s R_RCX mod 2^32 = n /\ s R_RSP = rsp /\
                            s R_R11 = n / 64 /\ s R_R10 = n / 64 /\
                            exists k, k < n / 64 /\ s R_RDX = k /\
                            s R_RSI = orw m b1 b2 n (N.to_nat k) /\
                            forall a, s V_MEM64 Ⓑ[a] = written m dst b1 b2 n k a)
  | 0xffffffff816185b1 => Some (s R_RDI = dst /\ s R_R9 = b1 /\ s R_R8 = b2 /\
                            s R_RCX mod 2^32 = n /\ s R_RSP = rsp /\ s R_R11 = n / 64 /\
                            s R_RSI = orw m b1 b2 n (N.to_nat (n / 64)) /\
                            forall a, s V_MEM64 Ⓑ[a] = written m dst b1 b2 n (n / 64) a)
  | 0xffffffff816185e0 => Some (s R_RAX mod 2^8 = (if orw m b1 b2 n (N.to_nat (nwords n)) =? 0 then 0 else 1) /\
                            s R_RSP = rsp /\
                            forall a, s V_MEM64 Ⓑ[a] = written m dst b1 b2 n (nwords n) a)
  | _ => None
  end | _ => None end.


Theorem bitmap_andnot_correct_lift:
  forall s t s' x' m dst b1 b2 n rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81618580,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (DST: s R_RDI = dst) (B1: s R_RSI = b1) (B2: s R_RDX = b2)
         (N: s R_RCX mod 2^32 = n) (RSP: s R_RSP = rsp)
         (OK1: src_ok dst b1 (nwords n)) (OK2: src_ok dst b2 (nwords n)),
  satisfies_all lk___bitmap_andnot_amd64 (bitmap_andnot_invs m dst b1 b2 n rsp) bitmap_andnot_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 OK1 OK2. rename t1 into t.
  destruct_inv 64 PRE.

  (* entry *)
  destruct PRE as [MEM [DST [B1 [B2 [N RSP]]]]].
  assert (W0: forall a, written m dst b1 b2 n 0 a = m Ⓑ[a]) by
    (intro a; unfold written; destruct (N.ltb_spec (msub 64 a dst) (8*0)); [lia|reflexivity]).
  assert (Q: n >> 6 = n / 64) by (rewrite N.shiftr_div_pow2; reflexivity).
  repeat x64_step; rewrite ?N, ?Q in *; change (6 .& 31 =? 0) with false in *; simpl negb in *.
    (* q <> 0: enter the loop *)
    assert (NZ: n / 64 <> 0) by (intro Z; rewrite Z in BC; simpl in BC; discriminate).
    repeat (split; [reflexivity || assumption|]).
    exists 0. split. lia. split. reflexivity. split. reflexivity.
    intro a. rewrite W0, MEM. reflexivity.
    (* q = 0 *)
    assert (Z: n / 64 = 0) by (destruct (N.eqb_spec (n/64) 0); [assumption|simpl in BC; discriminate]).
    repeat (split; [reflexivity || assumption|]).
    rewrite Z. split. reflexivity. intro a. rewrite W0, MEM. reflexivity.

  (* loop *)
  destruct PRE as [R9 [B1 [B2 [N [RSP [R11 [R10 [k [KQ [RAX [R8 MEMI]]]]]]]]]]].
  assert (WQ: n / 64 <= nwords n) by (unfold nwords; destruct (_ =? 0); lia).
  assert (NB: n < 2^32) by (rewrite <- N; apply N.mod_lt; discriminate).
  assert (WL: 8 * nwords n <= 2^64).
    unfold nwords. assert (n / 64 < 2^26) by (apply N.Div0.div_lt_upper_bound; lia).
    destruct (_ =? 0); lia.
  assert (RD1 := read_word _ _ _ _ _ _ _ _ k _ MEMI OK1 (N.le_refl k) ltac:(lia) WL).
  assert (RD2 := read_word _ _ _ _ _ _ _ _ k _ MEMI OK2 (N.le_refl k) ltac:(lia) WL).
  assert (WV: wval m b1 b2 n k = word m b1 k .& N.lnot (word m b2 k) 64) by
    (unfold wval; rewrite (proj2 (N.ltb_lt _ _)) by assumption; reflexivity).
  assert (STEP := write_word _ m dst b1 b2 n k _ ltac:(lia) MEMI (eq_sym WV)).
  repeat x64_step; rewrite ?RD1, ?RD2 in *; rewrite ?(N.land_comm (N.lnot _ _)) in *; eqb_to_prop_lk.
    (* last full word *)
    assert (K1: k + 1 = n / 64) by (revert BC; unfold msub; change (2^64) with 18446744073709551616; clear - KQ NB; intro; lia).
    repeat (split; [reflexivity || assumption|]).
    rewrite <- K1, orw_succ, WV. split. reflexivity. intro a. apply STEP.
    (* next word *)
    assert (K1: k + 1 < n / 64).
      assert (k + 1 <> n / 64) by (intro E; apply BC; unfold msub; change (2^64) with 18446744073709551616; lia). lia.
    repeat (split; [reflexivity || assumption|]).
    exists (k+1). split. assumption. split. rewrite N.mod_small by lia. apply N.add_comm.
    rewrite orw_succ, WV. split. reflexivity. intro a. apply STEP.

  (* after the loop: the partial last word, then the result *)
  destruct PRE as [R9 [B1 [B2 [N [RSP [R11 [R8 MEMI]]]]]]].
  assert (NB: n < 2^32) by (rewrite <- N; apply N.mod_lt; discriminate).
  assert (R64: s1 R_RCX mod 64 = n mod 64) by (rewrite <- N; change (2^32) with 4294967296; lia).
  assert (WL: 8 * nwords n <= 2^64).
    unfold nwords. assert (n / 64 < 2^26) by (apply N.Div0.div_lt_upper_bound; lia).
    destruct (_ =? 0); lia.
  repeat x64_step; eqb_to_prop_lk.
    (* n mod 64 = 0: no partial word *)
    assert (NW: nwords n = n / 64) by (unfold nwords; rewrite <- R64, BC; apply N.add_0_r).
    rewrite NW. split. reflexivity. split. assumption. exact MEMI.
    (* partial word q *)
    assert (NZ: n mod 64 <> 0) by (rewrite <- R64; assumption).
    assert (NW: nwords n = n / 64 + 1) by
      (unfold nwords; rewrite (proj2 (N.eqb_neq _ _) NZ); reflexivity).
    assert (QM: (n / 64) mod 2^32 = n / 64) by
      (apply N.mod_small; apply N.Div0.div_lt_upper_bound; lia).
    assert (MASK: 18446744073709551615 >> msub 6 0 (s1 R_RCX) = N.ones (n mod 64)).
      replace (msub 6 0 (s1 R_RCX)) with (64 - n mod 64).
        change 18446744073709551615 with (N.ones 64). rewrite N.shiftr_div_pow2, N.ones_div_pow2 by lia.
        f_equal. lia.
      pose proof (N.mod_lt n 64 ltac:(discriminate)).
      unfold msub. change (2^6) with 64. rewrite R64. lia.
    assert (RD1 := read_word _ _ _ _ _ _ _ _ (n/64) _ MEMI OK1 (N.le_refl _) ltac:(lia) WL).
    assert (RD2 := read_word _ _ _ _ _ _ _ _ (n/64) _ MEMI OK2 (N.le_refl _) ltac:(lia) WL).
    assert (WV: wval m b1 b2 n (n/64) = N.ones (n mod 64) .& word m b1 (n/64) .& N.lnot (word m b2 (n/64)) 64) by
      (unfold wval; rewrite (proj2 (N.ltb_ge _ _)) by lia; rewrite (N.land_comm (N.ones _) (word m b1 _)), <- !N.land_assoc, (N.land_comm (N.ones _)); reflexivity).
    rewrite QM, MASK, RD1, RD2, NW, orw_succ, WV.
    split. reflexivity. split. assumption.
    intro a. apply (write_word _ m dst b1 b2 n (n/64)). lia. exact MEMI. symmetry. exact WV.
Qed.

Theorem bitmap_andnot_correct:
  forall prog (SUB: lk___bitmap_andnot_amd64 ⊆2 prog)
         s t s' x' m dst b1 b2 n rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81618580,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (DST: s R_RDI = dst) (B1: s R_RSI = b1) (B2: s R_RDX = b2)
         (N: s R_RCX mod 2^32 = n) (RSP: s R_RSP = rsp)
         (OK1: src_ok dst b1 (nwords n)) (OK2: src_ok dst b2 (nwords n)),
  satisfies_all prog (bitmap_andnot_invs m dst b1 b2 n rsp) bitmap_andnot_exit ((x',s')::t).
Proof. intros. lift_to_prog lk___bitmap_andnot_amd64 bitmap_andnot_invs bitmap_andnot_correct_lift. Qed.
