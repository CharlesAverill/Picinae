(* dn_skipname -- skip over a compressed domain name (musl x86_64, C)

   SEMANTICS
   ---------
   musl src/network/dn_skipname.c:

       int dn_skipname(const unsigned char *s, const unsigned char *end)
       {
           const unsigned char *p = s;
           while (p < end)
               if ( ! *p) return p-s+1;
               else if ( *p>=192)
                   if (p+1<end) return p-s+2;
                   else break;
               else
                   if (end-p< *p+1) break;
                   else p += *p + 1;
           return -1;
       }

   SPECIFICATION (man 3 resolver, Linux man-pages 6.9.1; RFC 1035 4.1.4)
   --------------------------------------------------------------------
     The dn_skipname() function skips over a compressed domain name, which
     starts at a pointer comp_dn.  The size of the compressed name is
     returned.  [A name is a sequence of labels, each a length byte below
     192 followed by that many bytes, ended by a zero byte or by a two-byte
     pointer whose first byte is at least 192.]
     RETURN VALUE: the size of the compressed name, or -1 on error.

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            dn_skipname at 0x58818 (Ghidra image base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq (tools/ghidra-lifter) with
            --globalAddressing; see programs/dn_skipname_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = s, RSI = s + L (end); m = memory.  Precondition: L < 2^63
            and s + L < 2^64 (end does not precede s; the area does not wrap).
   Output:  At a RET (0x15884e, 0x158864, 0x15886a): there is a label boundary
            p <= L reached from s by whole labels (reach) such that
              p < L and s[p] = 0:                 RAX = (p + 1) mod 2^32;
              p + 1 < L and s[p] >= 192:          RAX = (p + 2) mod 2^32;
              p = L, or s[p] >= 192 and p + 1 = L, or 0 < s[p] < 192 and the
              label does not fit (L - p < s[p] + 1):  RAX = 2^32 - 1 (int -1).
            No byte at or beyond end is read.  Memory, RSP and RBX, RBP,
            R12-R15 unchanged.
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.dn_skipname_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_signed CoqEtTu.lib.x64_bitrefl.
Open Scope N.

(* p is a label boundary *)
Inductive reach (m s L:N) : N -> Prop :=
| reach0: reach m s L 0
| reachS: forall p, reach m s L p -> p < L -> 0 < m Ⓑ[s + p] < 192 -> p + m Ⓑ[s + p] + 1 <= L ->
          reach m s L (p + m Ⓑ[s + p] + 1).

Lemma reach_le: forall m s L p, reach m s L p -> p <= L.
Proof. intros m s L p R. destruct R. apply N.le_0_l. assumption. Qed.

Definition dn_res (m s L r:N) := exists p, reach m s L p /\ p <= L /\
  ((p < L /\ m Ⓑ[s + p] = 0 /\ r = (p + 1) mod 2^32) \/
   (p + 1 < L /\ 192 <= m Ⓑ[s + p] /\ r = (p + 2) mod 2^32) \/
   ((p = L \/ (p + 1 = L /\ 192 <= m Ⓑ[s + p]) \/ (p < L /\ 0 < m Ⓑ[s + p] < 192 /\ L - p < m Ⓑ[s + p] + 1)) /\
    r = 2^32 - 1)).

Definition dn_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x15884e | 0x158864 | 0x15886a => true
  | _ => false end | _ => false end.

Definition dn_invs (s0:store) (m s L:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0x158818 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSI = s + L /\ st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st)
  | 0x15881e => Some (exists p, reach m s L p /\ st R_RAX = s + p /\ st R_RSI = s + L /\ st R_R8 = s /\
                      st V_MEM64 = m /\ st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st)
  | 0x15884e | 0x158864 | 0x15886a =>
      Some (dn_res m s L (st R_RAX) /\ st V_MEM64 = m /\ st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st)
  | _ => None
  end | _ => None end.

(* the signed test end - p < b + 1 (OF <> SF) *)
Lemma jl_test: forall A b, A < 9223372036854775808 -> b < 256 ->
  ((A >> 63 .^ (A ⊖ 1 ⊖ b) >> 63) .& ((A ⊖ 1 ⊖ b) >> 63 .^ 1) =? (if slt 64 (A ⊖ (1 + b)) 0 then 1 else 0)) = negb (A <? b + 1).
Proof.
  intros A b AB B.
  assert (X: A ⊖ 1 ⊖ b < 2^64) by apply msub_lt.
  assert (Y: A ⊖ (1 + b) < 2^64) by apply msub_lt.
  rewrite (shr63 A), (shr63 _ X), (slt64_0 _ Y) by (change (2^64) with 18446744073709551616; lia).
  change (2^63) with 9223372036854775808.
  assert (V: A ⊖ (1 + b) = if A <? b + 1 then 18446744073709551616 + A - (1 + b) else A - (1 + b)).
  { unfold msub. change (2^64) with 18446744073709551616. destruct (N.ltb_spec A (b + 1)); lia. }
  rewrite V. rewrite (proj2 (N.ltb_lt A 9223372036854775808)) by exact AB.
  destruct (A ⊖ 1 ⊖ b <? 9223372036854775808); destruct (N.ltb_spec A (b + 1)); cbn [negb];
    destruct (N.ltb_spec (18446744073709551616 + A - (1 + b)) 9223372036854775808);
    destruct (N.ltb_spec (A - (1 + b)) 9223372036854775808); try reflexivity; exfalso; lia.
Qed.

Theorem dn_skipname_correct:
  forall prog s0 t st' x' m s L
         (DN: prog_subset dn_skipname_amd64 prog)
         (ENTRY: startof t (x',st') = (Addr 0x158818, s0))
         (MDL: models x64typctx s0)
         (MEM: s0 V_MEM64 = m) (S: s0 R_RDI = s) (E: s0 R_RSI = s + L) (LB: L < 2^63) (SL: s + L < 2^64),
  satisfies_all prog (dn_invs s0 m s L) dn_exit ((x',st')::t).
Proof.
  intros prog s0 t st' x' m s L DN ENTRY MDL MEM S E LB SL.
  eapply satisfies_all_pmono with (p1:=dn_skipname_amd64); [exact DN| |].
    intros a s1 t1 EXIT NOCODE. unfold dn_invs.
    repeat first
    [ reflexivity | discriminate EXIT | discriminate NOCODE
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  intros [x1 s1] t1 START. rewrite ENTRY in START.
  clear - s0 m s L MDL MEM S E LB SL START.
  rename t1 into t. rename s1 into st'. rename x1 into x'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. x64_step. conj_tac. apply callee_saved_eq_refl.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply dn_skipname_amd64.welltyped. intro MDL1.
  clear - PRE MDL1 LB SL. rename t1 into t.
  change (2^63) with 9223372036854775808 in LB.
  change (2^64) with 18446744073709551616 in SL.
  destruct_inv 64 PRE.
  - destruct PRE as (MEM & S & E & RSP & CS). repeat x64_step.
    exists 0. split. apply reach0. rewrite N.add_0_r. conj_tac.
  - destruct PRE as (p & R & RAX & RSI & R8 & MEM & RSP & CS).
    pose proof (reach_le _ _ _ _ R) as PL.
    assert (BB: m Ⓑ[s + p] < 256) by apply (getmem_bound 64 LittleE 1).
    assert (LP: L ⊖ p = L - p) by (clear - PL LB; unfold msub; change (2^64) with 18446744073709551616; lia).
    repeat x64_step.
    all: rewrite ?LP in *.
    all: try rewrite (jl_test (L - p) (m Ⓑ[s + p])) in BC2 by (clear - LB BB; lia).
    all: try rewrite Bool.negb_involutive in BC2.
    all: assert (HI: forall v, (v mod 2^32) .& 18446744069414584320 = 0) by (intro v; bitrefl_eq).
    all: rewrite ?HI, ?N.lor_0_r. all: clear HI.
    all: change (2^32) with 4294967296 in *; change (2^8) with 256 in *.
    all: bc_norm.
    all: repeat match goal with H: negb _ = _ |- _ => first [apply Bool.negb_true_iff in H | apply Bool.negb_false_iff in H] end.
    all: lazymatch goal with
    | |- dn_res _ _ _ _ /\ _ =>
        split; [ exists p; split; [exact R|]; split; [exact PL|]; clear R MDL1 CS MEM RSP RAX RSI R8;
                 generalize dependent (m Ⓑ[s + p]); intros;
                 first [ left; split; [lia|]; split; [lia|]; f_equal; lia
                       | right; left; split; [lia|]; split; [lia|]; f_equal; lia
                       | right; right; split; [lia | reflexivity] ]
               | conj_tac ]
    | |- exists _, _ =>
        exists (p + m Ⓑ[s + p] + 1); split;
        [ apply reachS; [exact R | lia | lia | lia] |];
        split; [ rewrite N.mod_small by (change (2^64) with 18446744073709551616; lia); lia |];
        conj_tac
    end.
Qed.
