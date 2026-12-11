(* bin2hex -- convert binary data to an ASCII hexadecimal string
   (Linux 6.18.67, lib/hexdump.c, x86_64)

   SEMANTICS
   ---------
   bin2hex(dst, src, count) writes, for each source byte, its high and low nibble as
   lowercase hex digits (looked up in the table hex_asc) and returns dst + 2*count.
   It writes no NUL terminator.

   SPECIFICATION (see ../POSTCONDITIONS.md, "bin2hex")
   -----------------------------------------------
     lib/hexdump.c:
         /**
          * bin2hex - convert binary data to an ascii hexadecimal string
          * @dst: ascii hexadecimal result
          * @src: binary data
          * @count: binary data length
          */
         char *bin2hex(char *dst, const void *src, size_t count)
   Postcondition: RAX = dst ⊕ 2*count, and every byte of memory equals
   written m dst src (2*count): for 0 <= j < 2*count, dst[j] is hexout m src j
   ("0123456789abcdef"[src[j/2] >> 4] for even j, [src[j/2] & 15] for odd j), and
   every other byte is unchanged.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol bin2hex at 0xffffffff81626580 (74 bytes); hex_asc at
            0xffffffff82059bc0 (17 bytes, "0123456789abcdef" and a NUL)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_bin2hex_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = dst, RSI = src, RDX = count.  Preconditions:
            table_in_mem m (hex_asc holds the 16 digits),
            ~ overlap 64 dst (2*count) src count, and
            ~ overlap 64 dst (2*count) hex_asc 16.
   Output:  At either RET, RAX = dst ⊕ 2*count and memory is written m dst src (2*count).
   Frame:   RSP is unchanged at the RET.  Callee-saved registers are not modified.
   Loop invariant (0xffffffff8162658c): RSI = src ⊕ i, R8 = dst ⊕ 2i, i < count,
     R10 = src ⊕ count and memory = written m dst src (2i).
   bin2hex_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_bin2hex_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset.
Open Scope N.

Theorem bin2hex_nwc: forall s2 s1, lk_bin2hex_amd64 s1 = lk_bin2hex_amd64 s2.
Proof. reflexivity. Qed.

Theorem bin2hex_welltyped: welltyped_prog x64typctx lk_bin2hex_amd64.
Proof. exact welltyped. Qed.

Theorem bin2hex_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_bin2hex_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* hex_asc[d] = "0123456789abcdef"[d] *)
Definition hexc (d:N) := if d <? 10 then 48 + d else 87 + d.

(* The table hex_asc at its vmlinux address. *)
Definition hex_asc_addr := 0xffffffff82059bc0.
Definition table_in_mem (m:memory) := forall d, d < 16 -> m Ⓑ[hex_asc_addr ⊕ d] = hexc d.

(* Byte j of bin2hex's output: two lowercase digits per source byte, high nibble first. *)
Definition hexout (m:memory) (src j:N) :=
  let b := m Ⓑ[src ⊕ (j / 2)] in
  if j mod 2 =? 0 then hexc (b >> 4) else hexc (b mod 16).

(* Memory after writing the first n output bytes. *)
Definition written (m:memory) (dst src n a:N) :=
  if msub 64 a dst <? n then hexout m src (msub 64 a dst) else m Ⓑ[a].

(* A region b..b+lb that does not overlap a..a+la starts at least la past a. *)
Lemma noverlap_msub: forall a la b lb k, ~ overlap 64 a la b lb -> k < lb -> la <= msub 64 (b ⊕ k) a.
Proof.
  intros a la b lb k NO K. destruct (N.le_gt_cases la (msub 64 (b ⊕ k) a)) as [|LT]. assumption.
  exfalso. apply NO. exists (msub 64 (b ⊕ k) a), k. split. assumption. split. assumption.
  unfold msub. change (2^64) with 18446744073709551616. rewrite N.add_mod_idemp_l by discriminate.
  pose proof (N.mod_lt a 18446744073709551616 ltac:(discriminate)). lia.
Qed.

Lemma tab_addr: forall y, msub 64 y 2113561664 = hex_asc_addr ⊕ y.
Proof. intros. unfold msub, hex_asc_addr. change (2^64) with 18446744073709551616. f_equal. lia. Qed.

Lemma hexc_lt: forall d, d < 16 -> hexc d < 2^8.
Proof. intros. unfold hexc. destruct (_ <? _); change (2^8) with 256; lia. Qed.

Lemma hexout_even: forall m src i, hexout m src (2*i) = hexc (m Ⓑ[src ⊕ i] >> 4).
Proof.
  intros. unfold hexout. rewrite (N.mul_comm 2 i), N.div_mul, N.Div0.mod_mul by discriminate. reflexivity.
Qed.

Lemma hexout_odd: forall m src i, hexout m src (2*i+1) = hexc (m Ⓑ[src ⊕ i] mod 16).
Proof.
  intros. unfold hexout.
  replace ((2*i+1)/2) with i by (apply N.div_unique with 1; lia).
  replace ((2*i+1) mod 2) with 1 by (apply N.mod_unique with i; lia). reflexivity.
Qed.

Lemma written_step: forall (mem m:memory) dst src i v1 v2,
  2*i + 2 <= 2^64 ->
  (forall a, mem Ⓑ[a] = written m dst src (2*i) a) ->
  v1 = hexout m src (2*i) -> v2 = hexout m src (2*i+1) -> v1 < 2^8 -> v2 < 2^8 ->
  forall a, (setmem 64 LittleE 1 (setmem 64 LittleE 1 mem (dst + 2*i) v1) (1 + dst + 2*i) v2) Ⓑ[a] =
            written m dst src (2*i+2) a.
Proof.
  intros mem m dst src i v1 v2 I MEMI V1 V2 L1 L2 a.
  rewrite !getmem1_setmem1, MEMI. unfold written.
  destruct (N.eqb_spec (a mod 2^64) ((1 + dst + 2*i) mod 2^64)) as [E1|E1].
    replace (msub 64 a dst) with (2*i+1) by mlia.
    rewrite (proj2 (N.ltb_lt _ _)) by lia. rewrite N.mod_small by assumption. assumption.
  destruct (N.eqb_spec (a mod 2^64) ((dst + 2*i) mod 2^64)) as [E2|E2].
    replace (msub 64 a dst) with (2*i) by mlia.
    rewrite (proj2 (N.ltb_lt _ (2*i+2))) by lia. rewrite N.mod_small by assumption. assumption.
  assert (J1: msub 64 a dst <> 2*i+1) by (intro J; apply E1; mlia).
  assert (J2: msub 64 a dst <> 2*i) by (intro J; apply E2; mlia).
  destruct (N.ltb_spec (msub 64 a dst) (2*i)), (N.ltb_spec (msub 64 a dst) (2*i+2)); try reflexivity; lia.
Qed.

Lemma cnt_bound: forall dst src cnt, ~ overlap 64 dst (2*cnt) src cnt -> 0 < cnt -> 2*cnt < 2^64.
Proof.
  intros. pose proof (noverlap_msub _ _ _ _ 0 H H0). unfold msub in H1.
  pose proof (N.mod_lt ((src ⊕ 0) + (2^64 - dst mod 2^64)) (2^64) ltac:(discriminate)). lia.
Qed.

Definition bin2hex_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff816265c5 | 0xffffffff816265c9 => true
  | _ => false
  end | _ => false end.

Definition bin2hex_invs (m dst src cnt rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81626580 => Some (s V_MEM64 = m /\ s R_RDI = dst /\ s R_RSI = src /\
                            s R_RDX = cnt /\ s R_RSP = rsp)
  | 0xffffffff8162658c => Some (s R_RDI = dst /\ s R_RDX = cnt /\ s R_RSP = rsp /\
                            s R_R10 = src ⊕ cnt /\ exists i, i < cnt /\
                            s R_RSI = src ⊕ i /\ s R_R8 = dst ⊕ 2*i /\
                            forall a, s V_MEM64 Ⓑ[a] = written m dst src (2*i) a)
  | 0xffffffff816265c5 | 0xffffffff816265c9 =>
      Some (s R_RAX = dst ⊕ 2*cnt /\ s R_RSP = rsp /\
            forall a, s V_MEM64 Ⓑ[a] = written m dst src (2*cnt) a)
  | _ => None
  end | _ => None end.

Theorem bin2hex_correct_lift:
  forall s t s' x' m dst src cnt rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81626580,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (DST: s R_RDI = dst) (SRC: s R_RSI = src)
         (CNT: s R_RDX = cnt) (RSP: s R_RSP = rsp)
         (TAB: table_in_mem m)
         (NOS: ~ overlap 64 dst (2*cnt) src cnt)
         (NOT: ~ overlap 64 dst (2*cnt) hex_asc_addr 16),
  satisfies_all lk_bin2hex_amd64 (bin2hex_invs m dst src cnt rsp) bin2hex_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 TAB NOS NOT. rename t1 into t.
  destruct_inv 64 PRE.

  (* entry *)
  destruct PRE as [MEM [DST [SRC [CNT RSP]]]].
  assert (DL: dst < 2^64) by (rewrite <- DST; apply (MDL1 R_RDI 64), eq_refl).
  assert (SL: src < 2^64) by (rewrite <- SRC; apply (MDL1 R_RSI 64), eq_refl).
  assert (W0: forall a, written m dst src 0 a = m Ⓑ[a]) by
    (intro a; unfold written; destruct (N.ltb_spec (msub 64 a dst) 0); [lia|reflexivity]).
  repeat x64_step; eqb_to_prop_lk.
    (* cnt = 0 *)
    split. rewrite N.mod_small; lia. split. assumption.
    intro a. replace (2*cnt) with 0 by lia. rewrite W0, MEM. reflexivity.
    (* enter the loop *)
    repeat (split; [reflexivity || assumption|]).
    exists 0. split. lia. split. rewrite N.mod_small; lia. split. rewrite N.mod_small; lia.
    intro a. rewrite N.mul_0_r, W0, MEM. reflexivity.

  (* loop *)
  destruct PRE as [DST [CNT [RSP [R10 [i [IC [RSI [R8 MEMI]]]]]]]].
  pose proof (cnt_bound _ _ _ NOS ltac:(lia)) as CB.
  assert (B: s1 V_MEM64 Ⓑ[src + i] = m Ⓑ[src ⊕ i]).
    rewrite <- getmem_mod_l, MEMI. unfold written.
    pose proof (noverlap_msub _ _ _ _ i NOS IC).
    destruct (N.ltb_spec (msub 64 (src ⊕ i) dst) (2*i)). lia. reflexivity.
  assert (T: forall d, d < 16 -> s1 V_MEM64 Ⓑ[hex_asc_addr ⊕ d] = hexc d).
    intros d D. rewrite MEMI. unfold written.
    pose proof (noverlap_msub _ _ _ _ d NOT D).
    destruct (N.ltb_spec (msub 64 (hex_asc_addr ⊕ d) dst) (2*i)). lia. apply TAB, D.
  assert (BL: m Ⓑ[src ⊕ i] < 2^8) by apply getmem_bound.
  assert (HI: m Ⓑ[src ⊕ i] >> 4 < 16).
    rewrite N.shiftr_div_pow2. apply N.Div0.div_lt_upper_bound. change (2^8) with 256 in BL. lia.
  assert (LO: m Ⓑ[src ⊕ i] mod 16 < 16) by (apply N.mod_lt; discriminate).
  assert (STEP := written_step (s1 V_MEM64) m dst src i
                    (hexc (m Ⓑ[src ⊕ i] >> 4)) (hexc (m Ⓑ[src ⊕ i] mod 16))
                    ltac:(lia) MEMI (eq_sym (hexout_even _ _ _)) (eq_sym (hexout_odd _ _ _))
                    (hexc_lt _ HI) (hexc_lt _ LO)).
  repeat x64_step; rewrite ?B, ?tab_addr, ?T by assumption; eqb_to_prop_lk.
    (* last byte: return *)
    assert (I1: i + 1 = cnt) by (revert BC; rewrite N.mod_small by lia; lia).
    split. rewrite N.mul_comm. reflexivity. split. assumption.
    intro a. rewrite STEP. f_equal. lia.
    (* next byte *)
    assert (I1: i + 1 < cnt) by (revert BC; rewrite N.mod_small by lia; lia).
    repeat (split; [reflexivity || assumption|]).
    exists (i+1). split. assumption.
    split. f_equal. lia. split. f_equal. lia.
    intro a. rewrite STEP. f_equal. lia.
Qed.

Theorem bin2hex_correct:
  forall prog (SUB: lk_bin2hex_amd64 ⊆2 prog)
         s t s' x' m dst src cnt rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81626580,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (DST: s R_RDI = dst) (SRC: s R_RSI = src)
         (CNT: s R_RDX = cnt) (RSP: s R_RSP = rsp)
         (TAB: table_in_mem m)
         (NOS: ~ overlap 64 dst (2*cnt) src cnt)
         (NOT: ~ overlap 64 dst (2*cnt) hex_asc_addr 16),
  satisfies_all prog (bin2hex_invs m dst src cnt rsp) bin2hex_exit ((x',s')::t).
Proof. intros. lift_to_prog lk_bin2hex_amd64 bin2hex_invs bin2hex_correct_lift. Qed.
