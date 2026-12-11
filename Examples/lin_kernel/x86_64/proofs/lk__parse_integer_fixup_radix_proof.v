(* _parse_integer_fixup_radix -- choose the base for a numeric string and skip "0x"
   (Linux 6.18.67, lib/kstrtox.c, x86_64)

   SEMANTICS
   ---------
   _parse_integer_fixup_radix(s, &base): if base is 0, it picks 16 when s starts with
   "0x"/"0X" followed by a hex digit, 8 when s starts with '0', and 10 otherwise, and
   stores that base.  Then, if the base is 16 and s starts with "0x"/"0X", it returns
   s + 2; otherwise it returns s.  isxdigit reads the _ctype table.

   SPECIFICATION (see ../POSTCONDITIONS.md, "_parse_integer_fixup_radix")
   ------------------------------------------------------------------------
   There is no kernel-doc; the specification is read from the C source.
   Postcondition fixup_post, with b0 = the 32-bit *base on entry and
   b = fixed_base m s b0: memory is m with *base := b if b0 = 0, and m otherwise;
   RAX = fixed_ptr m s b (s + 2 past a "0x"/"0X" prefix when b = 16, else s).

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol _parse_integer_fixup_radix at 0xffffffff81626d10 (89 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk__parse_integer_fixup_radix_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = s, RSI = &base.  Preconditions: the _ctype table at
            0xffffffff82188620 has a bit of 0x44 set exactly on 0-9, a-f, A-F
            (ctype_x); s[0, 2) is disjoint from the 4 bytes of *base (s[0] and s[1]
            are read again after the store in the base-0, "0x" case).
   Output:  At each RET, fixup_post (memory and RAX).
   Frame:   The callee-saved registers are not modified.
   No loops: every path is stepped to its RET.
   _parse_integer_fixup_radix_correct holds in any program that contains this
   function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk__parse_integer_fixup_radix_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset.
Open Scope N.

Theorem _parse_integer_fixup_radix_nwc: forall s2 s1, lk__parse_integer_fixup_radix_amd64 s1 = lk__parse_integer_fixup_radix_amd64 s2.
Proof. reflexivity. Qed.

Theorem _parse_integer_fixup_radix_welltyped: welltyped_prog x64typctx lk__parse_integer_fixup_radix_amd64.
Proof. exact welltyped. Qed.

Theorem _parse_integer_fixup_radix_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk__parse_integer_fixup_radix_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* The _ctype table: isxdigit(c) tests the _D|_X bits (0x44). *)
Definition ctype_addr := 0xffffffff82188620.
Definition xdig (c:N) :=
  ((48 <=? c) && (c <=? 57)) || ((97 <=? c) && (c <=? 102)) || ((65 <=? c) && (c <=? 70)).
Definition ctype_x (m:memory) :=
  forall c, c < 256 -> (N.land (m Ⓑ[ctype_addr ⊕ c]) 68 =? 0) = negb (xdig c).

(* _tolower(c) = c | 0x20 *)
Definition lower (c:N) := N.lor c 32.

(* the base after the call, given the base b0 on entry *)
Definition fixed_base (m:memory) (s b0:N) :=
  if b0 =? 0 then
    if m Ⓑ[s] =? 48 then
      if (lower (m Ⓑ[s ⊕ 1]) =? 120) && xdig (m Ⓑ[s ⊕ 2]) then 16 else 8
    else 10
  else b0.

(* the returned pointer: past a "0x" prefix if the base is 16 *)
Definition fixed_ptr (m:memory) (s b:N) :=
  if (b =? 16) && (m Ⓑ[s] =? 48) && (lower (m Ⓑ[s ⊕ 1]) =? 120) then s ⊕ 2 else s.

Definition fixup_post (m:memory) (s bp:N) (s':store) :=
  let b0 := m Ⓓ[bp] in
  let b := fixed_base m s b0 in
  s' V_MEM64 = (if b0 =? 0 then setmem 64 LittleE 4 m bp b else m) /\
  s' R_RAX = fixed_ptr m s b.

Definition fixup_exit (t:trace) :=
  match t with (Addr x,_)::_ => match x with
  | 0xffffffff81626d24 | 0xffffffff81626d3e | 0xffffffff81626d53 => true
  | _ => false
  end | _ => false end.

Definition fixup_invs (m s bp:N) (t:trace) :=
  match t with (Addr x,st)::_ => match x with
  | 0xffffffff81626d10 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSI = bp)
  | 0xffffffff81626d24 | 0xffffffff81626d3e | 0xffffffff81626d53 => Some (fixup_post m s bp st)
  | _ => None
  end | _ => None end.

Lemma ct_addr: forall y, msub 64 y 2112322016 = ctype_addr ⊕ y.
Proof.
  intros. unfold msub, ctype_addr.
  replace (2^64 - 2112322016 mod 2^64) with 0xffffffff82188620 by reflexivity.
  rewrite N.add_comm. reflexivity.
Qed.

Lemma byte_noverlap: forall (m:memory) s bp k v, k < 2 -> ~ overlap 64 s 2 bp 4 ->
  (setmem 64 LittleE 4 m bp v) Ⓑ[s ⊕ k] = m Ⓑ[s ⊕ k].
Proof.
  intros m s bp k v K NO. apply getmem_noverlap. intros [i [j [I [J E]]]]. apply NO.
  exists (k+i), j. split. lia. split. assumption.
  rewrite <- E, N.Div0.add_mod_idemp_l. f_equal. lia.
Qed.

Lemma byte_noverlap0: forall (m:memory) s bp v, s < 2^64 -> ~ overlap 64 s 2 bp 4 ->
  (setmem 64 LittleE 4 m bp v) Ⓑ[s] = m Ⓑ[s].
Proof.
  intros m s bp v SL NO.
  pose proof (byte_noverlap m s bp 0 v ltac:(lia) NO) as H.
  rewrite N.add_0_r, N.mod_small in H by assumption. exact H.
Qed.

Lemma lower_lt: forall c, c < 256 -> lower c < 256.
Proof.
  intros c C. unfold lower. apply N.ltb_lt.
  assert (IN: In c (map N.of_nat (seq 0 256))) by
    (apply in_map_iff; exists (N.to_nat c); split; [apply N2Nat.id | apply in_seq; lia]).
  repeat destruct IN as [<-|IN]; [reflexivity..|destruct IN].
Qed.

Theorem _parse_integer_fixup_radix_correct_lift:
  forall st t st' x' m s bp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81626d10,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (BP: st R_RSI = bp)
         (CT: ctype_x m) (NO: ~ overlap 64 s 2 bp 4),
  satisfies_all lk__parse_integer_fixup_radix_amd64 (fixup_invs m s bp) fixup_exit ((x',st')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 CT NO. rename t1 into t.
  destruct_inv 64 PRE.

  destruct PRE as [MEM [S BP]].
  assert (S0: m Ⓑ[s] < 256) by apply getmem_bound.
  assert (S1: m Ⓑ[s ⊕ 1] < 256) by apply getmem_bound.
  assert (S2: m Ⓑ[s ⊕ 2] < 256) by apply getmem_bound.
  assert (SL: s < 2^64) by (rewrite <- S; apply (MDL1 R_RDI 64), eq_refl).
  repeat x64_step; rewrite ?ct_addr in *; rewrite ?byte_plus in *;
    rewrite ?(N.add_comm 1 s), ?(N.add_comm 2 s) in *;
    repeat match goal with
      | H: context [(setmem 64 LittleE 4 ?mm bp ?vv) Ⓑ[s ⊕ 1]] |- _ =>
          rewrite (byte_noverlap mm s bp 1 vv ltac:(lia) NO) in H
      | H: context [(setmem 64 LittleE 4 ?mm bp ?vv) Ⓑ[s]] |- _ =>
          rewrite (byte_noverlap0 mm s bp vv SL NO) in H end;
    repeat match goal with H: (N.land _ 68 =? 0) = _ |- _ => rewrite CT in H by assumption end;
    repeat match goal with H: negb _ = true |- _ => apply Bool.negb_true_iff in H
                         | H: negb _ = false |- _ => apply Bool.negb_false_iff in H end;
    unfold fixed_ptr, fixed_base, lower;
    repeat match goal with H: ?e = true |- context [?e] => rewrite H
                         | H: ?e = false |- context [?e] => rewrite H end;
    first [exfalso; congruence | simpl; split; reflexivity].
Qed.

Theorem _parse_integer_fixup_radix_correct:
  forall prog (SUB: lk__parse_integer_fixup_radix_amd64 ⊆2 prog)
         st t st' x' m s bp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81626d10,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (BP: st R_RSI = bp)
         (CT: ctype_x m) (NO: ~ overlap 64 s 2 bp 4),
  satisfies_all prog (fixup_invs m s bp) fixup_exit ((x',st')::t).
Proof. intros. lift_to_prog lk__parse_integer_fixup_radix_amd64 fixup_invs _parse_integer_fixup_radix_correct_lift. Qed.
