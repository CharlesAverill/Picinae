(* hex2bin -- convert an ASCII hexadecimal string to its binary representation
   (Linux 6.18.67, lib/hexdump.c, x86_64)

   SEMANTICS
   ---------
   hex2bin(dst, src, count) decodes count pairs of hex digits (each with an inlined
   hex_to_bin) into count bytes.  It stops at the first pair with a non-digit and
   returns -EINVAL, having already written the bytes before that pair; otherwise it
   returns 0.  It saves RBX on the stack (push/pop) and uses EBX as scratch.

   SPECIFICATION (see ../POSTCONDITIONS.md, "hex2bin")
   -----------------------------------------------
     lib/hexdump.c:
         /**
          * hex2bin - convert an ascii hexadecimal string to its binary representation
          * @dst: binary result
          * @src: ascii hexadecimal string
          * @count: result length
          *
          * Return 0 on success, -EINVAL in case of bad input.
          */
   Postcondition hex2bin_post: for some J <= count, pairs 0..J-1 are digit pairs;
   either J = count and EAX = 0, or J < count, pair J is not a digit pair and
   RAX = 2^32 - 22 (-EINVAL as a 32-bit value).  dst[i] = 16*h(src[2i]) + h(src[2i+1])
   for i < J (h = hex_to_bin_spec from lk_hex_to_bin_proof.v), and every other byte
   outside the RBX save slot is unchanged.  RBX is restored.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol hex2bin at 0xffffffff81626b70 (192 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_hex2bin_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = dst, RSI = src, RDX = count, RSP = rsp, RBX = rbx.  Preconditions:
            dst[0,count) is disjoint from src[0,2*count) and from the 8-byte slot below
            rsp, and src[0,2*count) is disjoint from that slot.
   Output:  At each RET, hex2bin_post (result, memory outside the slot, RBX, RSP).
   Frame:   RBX is restored (in hex2bin_post); the other callee-saved registers are
            not modified.
   Invariants: loop head 0xffffffff81626b8f, after the first inlined hex_to_bin
     0xffffffff81626bc6 (R11 = h(src[2i])), after the second 0xffffffff81626c04
     (RCX = h(src[2i+1])).  Each inlined hex_to_bin is checked on all 256 bytes.
   hex2bin_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_hex2bin_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset lk_hex_to_bin_proof.
Open Scope N.

Theorem hex2bin_nwc: forall s2 s1, lk_hex2bin_amd64 s1 = lk_hex2bin_amd64 s2.
Proof. reflexivity. Qed.

Theorem hex2bin_welltyped: welltyped_prog x64typctx lk_hex2bin_amd64.
Proof. exact welltyped. Qed.

Theorem hex2bin_preserves_callee_saved:
  forall v, In v [R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_hex2bin_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* hex_to_bin as specified in lk_hex_to_bin_proof.v: a digit value, or 2^32-1 for -1. *)
Notation hb := hex_to_bin_spec.

Definition pairok (m:memory) (src i:N) :=
  hb (m Ⓑ[src ⊕ 2*i]) < 16 /\ hb (m Ⓑ[src ⊕ (2*i+1)]) < 16.

Definition outbyte (m:memory) (src i:N) :=
  16 * hb (m Ⓑ[src ⊕ 2*i]) + hb (m Ⓑ[src ⊕ (2*i+1)]).

(* Memory after writing the first n output bytes. *)
Definition written (m:memory) (dst src n a:N) :=
  if msub 64 a dst <? n then outbyte m src (msub 64 a dst) else m Ⓑ[a].

(* a is outside the 8-byte slot below rsp that holds the saved RBX *)
Definition offslot (rsp a:N) := 8 <= msub 64 a (msub 64 rsp 8).

Definition hex2bin_post (m:memory) (dst src cnt rsp rbx:N) (s:store) :=
  exists J, J <= cnt /\ (forall i, i < J -> pairok m src i) /\
    ((J = cnt /\ s R_RAX = 0) \/ (J < cnt /\ ~ pairok m src J /\ s R_RAX = 2^32 - 22)) /\
    (forall a, offslot rsp a -> s V_MEM64 Ⓑ[a] = written m dst src J a) /\
    s R_RBX = rbx /\ s R_RSP = rsp.

Lemma noverlap_msub: forall a la b lb k, ~ overlap 64 a la b lb -> k < lb -> la <= msub 64 (b ⊕ k) a.
Proof.
  intros a la b lb k NO K. destruct (N.le_gt_cases la (msub 64 (b ⊕ k) a)) as [|LT]. assumption.
  exfalso. apply NO. exists (msub 64 (b ⊕ k) a), k. split. assumption. split. assumption.
  unfold msub. change (2^64) with 18446744073709551616. rewrite N.add_mod_idemp_l by discriminate.
  pose proof (N.mod_lt a 18446744073709551616 ltac:(discriminate)). lia.
Qed.

(* Source bytes read during the loop still have their original values. *)
Lemma src_read: forall (mem m:memory) dst src cnt rsp n k,
  (forall a, offslot rsp a -> mem Ⓑ[a] = written m dst src n a) ->
  ~ overlap 64 dst cnt src (2*cnt) -> ~ overlap 64 src (2*cnt) (msub 64 rsp 8) 8 ->
  n <= cnt -> k < 2*cnt -> mem Ⓑ[src + k] = m Ⓑ[src ⊕ k].
Proof.
  intros mem m dst src cnt rsp n k MEMI NOS NOSS N K.
  rewrite <- (getmem_mod_l _ _ _ mem), MEMI. unfold written.
    pose proof (noverlap_msub _ _ _ _ k NOS K).
    destruct (N.ltb_spec (msub 64 (src ⊕ k) dst) n). lia. reflexivity.
  apply (noverlap_msub _ _ _ _ k (noverlap_sym _ _ _ _ _ NOSS) K).
Qed.

Lemma hb_cases: forall c, hb c < 16 \/ hb c = 2^32 - 1.
Proof.
  intro c. unfold hex_to_bin_spec.
  repeat match goal with |- context [if ?b then _ else _] => destruct b eqn:? end;
    rewrite ?Bool.andb_true_iff, ?N.leb_le in *; try (left; lia). right. reflexivity.
Qed.

Lemma outbyte_lor: forall m src i,
  hb (m Ⓑ[src ⊕ 2*i]) < 16 -> hb (m Ⓑ[src ⊕ (2*i+1)]) < 16 ->
  N.lor (N.shiftl (hb (m Ⓑ[src ⊕ 2*i])) 4) (hb (m Ⓑ[src ⊕ (2*i+1)])) = outbyte m src i /\
  outbyte m src i < 2^8.
Proof.
  intros m src i H L. unfold outbyte. rewrite lor_shiftl_low, N.shiftl_mul_pow2 by assumption.
  split. change (2^4) with 16. lia. change (2^8) with 256. lia.
Qed.

Lemma written_step1: forall (mem m:memory) dst src rsp i v,
  i < 2^64 ->
  (forall a, offslot rsp a -> mem Ⓑ[a] = written m dst src i a) ->
  v = outbyte m src i -> v < 2^8 ->
  forall a, offslot rsp a -> (setmem 64 LittleE 1 mem (dst + i) v) Ⓑ[a] = written m dst src (i+1) a.
Proof.
  intros mem m dst src rsp i v I MEMI V L a OFF.
  rewrite getmem1_setmem1, MEMI by assumption. unfold written.
  destruct (N.eqb_spec (a mod 2^64) ((dst + i) mod 2^64)) as [E|E].
    replace (msub 64 a dst) with i by mlia.
    rewrite (proj2 (N.ltb_lt _ _)) by lia. rewrite N.mod_small by assumption. assumption.
  assert (J: msub 64 a dst <> i) by (intro J; apply E; mlia).
  destruct (N.ltb_spec (msub 64 a dst) i), (N.ltb_spec (msub 64 a dst) (i+1)); try reflexivity; lia.
Qed.

Lemma slot_store: forall (mem:memory) dst cnt rsp i v,
  ~ overlap 64 dst cnt (msub 64 rsp 8) 8 -> i < cnt ->
  (setmem 64 LittleE 1 mem (dst + i) v) Ⓠ[msub 64 rsp 8] = mem Ⓠ[msub 64 rsp 8].
Proof.
  intros. apply getmem_noverlap. intros [i0 [j [I0 [J E]]]]. apply H.
  exists (i + j), i0. split. lia. split. assumption. rewrite E. f_equal. lia.
Qed.

Ltac ex256 c :=
  let IN := fresh "IN" in
  assert (IN: In c (map N.of_nat (seq 0 256))) by
    (apply in_map_iff; exists (N.to_nat c); split; [apply N2Nat.id | apply in_seq; lia]);
  repeat destruct IN as [<-|IN]; [vm_compute; reflexivity..|destruct IN].

Definition hex2bin_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81626c25 | 0xffffffff81626c2c | 0xffffffff81626c2f => true
  | _ => false
  end | _ => false end.

(* Facts that hold throughout loop iteration i (a notation, so x64_step sees through it). *)
Notation lp m dst src cnt rsp rbx s i := (
  rsp < 2^64 /\ cnt < 2^64 /\ s R_RSP = msub 64 rsp 8 /\ s V_MEM64 Ⓠ[msub 64 rsp 8] = rbx /\
  s R_R10 = 0x2f /\ s R_R9 = 0x40 /\ s R_RDX = dst ⊕ cnt /\
  i < cnt /\ s R_R8 = dst ⊕ i /\
  (forall j, j < i -> pairok m src j) /\
  (forall a, offslot rsp a -> s V_MEM64 Ⓑ[a] = written m dst src i a)) (only parsing).

Definition hex2bin_invs (m dst src cnt rsp rbx:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81626b70 => Some (s V_MEM64 = m /\ s R_RDI = dst /\ s R_RSI = src /\
                            s R_RDX = cnt /\ s R_RSP = rsp /\ s R_RBX = rbx)
  | 0xffffffff81626b8f => Some (exists i, lp m dst src cnt rsp rbx s i /\ s R_RDI = src ⊕ 2*i)
  (* after the first inlined hex_to_bin *)
  | 0xffffffff81626bc6 => Some (exists i, lp m dst src cnt rsp rbx s i /\ s R_RDI = src ⊕ 2*i /\
                            s R_R11 = hb (m Ⓑ[src ⊕ 2*i]))
  (* after the second *)
  | 0xffffffff81626c04 => Some (exists i, lp m dst src cnt rsp rbx s i /\ s R_RDI = src ⊕ (2*i+2) /\
                            s R_R11 = hb (m Ⓑ[src ⊕ 2*i]) /\ hb (m Ⓑ[src ⊕ 2*i]) < 16 /\
                            s R_RCX = hb (m Ⓑ[src ⊕ (2*i+1)]))
  | 0xffffffff81626c25 | 0xffffffff81626c2c | 0xffffffff81626c2f =>
      Some (hex2bin_post m dst src cnt rsp rbx s)
  | _ => None
  end | _ => None end.

Theorem hex2bin_correct_lift:
  forall s t s' x' m dst src cnt rsp rbx
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81626b70,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (DST: s R_RDI = dst) (SRC: s R_RSI = src)
         (CNT: s R_RDX = cnt) (RSP: s R_RSP = rsp) (RBX: s R_RBX = rbx)
         (NOS: ~ overlap 64 dst cnt src (2*cnt))
         (NOD: ~ overlap 64 dst cnt (msub 64 rsp 8) 8)
         (NOSS: ~ overlap 64 src (2*cnt) (msub 64 rsp 8) 8),
  satisfies_all lk_hex2bin_amd64 (hex2bin_invs m dst src cnt rsp rbx) hex2bin_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 NOS NOD NOSS. rename t1 into t.
  destruct_inv 64 PRE.

  (* entry *)
  destruct PRE as [MEM [DST [SRC [CNT [RSP RBX]]]]].
  assert (RL: rsp < 2^64) by (rewrite <- RSP; apply (MDL1 R_RSP 64), eq_refl).
  assert (CL: cnt < 2^64) by (rewrite <- CNT; apply (MDL1 R_RDX 64), eq_refl).
  assert (BL: rbx < 2^64) by (rewrite <- RBX; apply (MDL1 R_RBX 64), eq_refl).
  assert (DL: dst < 2^64) by (rewrite <- DST; apply (MDL1 R_RDI 64), eq_refl).
  assert (SL: src < 2^64) by (rewrite <- SRC; apply (MDL1 R_RSI 64), eq_refl).
  assert (W0: forall a, written m dst src 0 a = m Ⓑ[a]) by
    (intro a; unfold written; destruct (N.ltb_spec (msub 64 a dst) 0); [lia|reflexivity]).
  assert (PUSH: forall a v, offslot rsp a -> (setmem 64 LittleE 8 m (msub 64 rsp 8) v) Ⓑ[a] = m Ⓑ[a]).
    intros a v OFF. apply getmem_noverlap. intros [i0 [j [I0 [J E]]]]. unfold offslot in OFF.
    replace i0 with 0 in E by lia. rewrite N.add_0_r in E.
    assert (msub 64 a (msub 64 rsp 8) = j) by mlia. lia.
  repeat x64_step; eqb_to_prop_lk.
    (* cnt = 0 *)
    exists 0. split. lia. split. intros j J. lia. split. left. split. lia. reflexivity.
    split. intros a OFF. rewrite W0, MEM. reflexivity. split; assumption.
    (* enter the loop at i = 0 *)
    exists 0. split.
      split. assumption. split. assumption. split. reflexivity.
      split. reflexivity.
      split. reflexivity. split. reflexivity. split. rewrite N.add_comm. reflexivity.
      split. lia. split. rewrite N.add_0_r. symmetry. apply N.mod_small. assumption.
      split. intros j J. lia.
      intros a OFF. rewrite PUSH, W0 by assumption. reflexivity.
    rewrite N.mul_0_r, N.add_0_r. symmetry. apply N.mod_small. assumption.

  (* loop head -> first check *)
  destruct PRE as [i [[RL [CL [RSP [SLOT [R10 [R9 [RDX [IC [R8 [OK MEMI]]]]]]]]]] RDI]].
  assert (B: s1 V_MEM64 Ⓑ[src + 2*i] = m Ⓑ[src ⊕ 2*i]) by (eapply src_read; try eassumption; lia).
  repeat x64_step.
  exists i. split. repeat (split; [reflexivity || assumption|]). assumption.
  split. reflexivity.
  rewrite B. assert (CB: m Ⓑ[src ⊕ 2*i] < 256) by apply getmem_bound.
  revert CB. generalize (m Ⓑ[src ⊕ 2*i]). intros c CB. ex256 c.

  (* first check -> fail exit or second check *)
  destruct PRE as [i [[RL [CL [RSP [SLOT [R10 [R9 [RDX [IC [R8 [OK MEMI]]]]]]]]]] [RDI R11]]].
  assert (B: s1 V_MEM64 Ⓑ[1 + src + 2*i] = m Ⓑ[src ⊕ (2*i+1)]).
    replace (1 + src + 2*i) with (src + (2*i+1)) by lia. eapply src_read; try eassumption; lia.
  assert (HC := hb_cases (m Ⓑ[src ⊕ 2*i])).
  repeat x64_step; eqb_to_prop_lk.
    (* bad high digit: return -EINVAL *)
    assert (HB: hb (m Ⓑ[src ⊕ 2*i]) = 2^32 - 1).
      destruct HC as [H|H]; [|exact H]. rewrite N.mod_small in BC; lia.
    exists i. split. lia. split. assumption. split. right. split. assumption. split.
      intros [H _]. lia. reflexivity.
    split. assumption. split. assumption. reflexivity.
    (* good high digit: second check *)
    assert (HB: hb (m Ⓑ[src ⊕ 2*i]) < 16).
      destruct HC as [H|H]; [exact H|]. rewrite H in BC. contradiction BC. reflexivity.
    exists i. split. repeat (split; [reflexivity || assumption|]). assumption.
    split. f_equal. lia. split. reflexivity. split. assumption.
    rewrite B. assert (CB: m Ⓑ[src ⊕ (2*i+1)] < 256) by apply getmem_bound.
    revert CB. generalize (m Ⓑ[src ⊕ (2*i+1)]). intros c CB. ex256 c.

  (* second check -> fail exit, store and loop, or store and return *)
  destruct PRE as [i [[RL [CL [RSP [SLOT [R10 [R9 [RDX [IC [R8 [OK MEMI]]]]]]]]]] [RDI [R11 [HB RCX]]]]].
  assert (HC := hb_cases (m Ⓑ[src ⊕ (2*i+1)])).
  repeat x64_step; eqb_to_prop_lk.
    (* bad low digit: return -EINVAL *)
    assert (HL: hb (m Ⓑ[src ⊕ (2*i+1)]) = 2^32 - 1).
      destruct HC as [H|H]; [|exact H]. rewrite N.mod_small in BC; lia.
    exists i. split. lia. split. assumption. split. right. split. assumption. split.
      intros [_ H]. lia. reflexivity.
    split. assumption. split. assumption. reflexivity.
    (* good low digit *)
    all: assert (HL: hb (m Ⓑ[src ⊕ (2*i+1)]) < 16) by
      (destruct HC as [H|H]; [exact H|]; rewrite H in *; match goal with
         BC: (1 + _) mod _ <> 0 |- _ => contradiction BC; reflexivity end).
    all: destruct (outbyte_lor m src i HB HL) as [OB OBL]; rewrite OB.
    all: assert (OK1: forall j, j < i + 1 -> pairok m src j) by
      (intros j J; destruct (N.lt_ge_cases j i); [apply OK; assumption|
       replace j with i by lia; split; assumption]).
    (* last byte: return 0 *)
    assert (I1: i + 1 = cnt).
      rewrite N.mod_small in BC0 by lia. lia.
    exists (i+1). split. lia. split. exact OK1. split. left. split. assumption. reflexivity.
    split. intros a OFF. eapply written_step1; try eassumption. lia. reflexivity.
    split. rewrite (slot_store _ _ cnt) by first [eassumption | lia]. assumption. reflexivity.
    (* next byte *)
    assert (I1: i + 1 < cnt).
      assert (i + 1 <> cnt) by (intro E; apply BC0; rewrite N.mod_small; lia). lia.
    exists (i+1). split.
      split. assumption. split. assumption. split. assumption.
      split. rewrite (slot_store _ _ cnt) by first [eassumption | lia]. assumption.
      repeat (split; [reflexivity || assumption|]).
      split. f_equal. lia. split. exact OK1.
      intros a OFF. eapply written_step1; try eassumption. lia. reflexivity.
    rewrite RDI. f_equal. lia.
Qed.

Theorem hex2bin_correct:
  forall prog (SUB: lk_hex2bin_amd64 ⊆2 prog)
         s t s' x' m dst src cnt rsp rbx
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81626b70,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (DST: s R_RDI = dst) (SRC: s R_RSI = src)
         (CNT: s R_RDX = cnt) (RSP: s R_RSP = rsp) (RBX: s R_RBX = rbx)
         (NOS: ~ overlap 64 dst cnt src (2*cnt))
         (NOD: ~ overlap 64 dst cnt (msub 64 rsp 8) 8)
         (NOSS: ~ overlap 64 src (2*cnt) (msub 64 rsp 8) 8),
  satisfies_all prog (hex2bin_invs m dst src cnt rsp rbx) hex2bin_exit ((x',s')::t).
Proof. intros. lift_to_prog lk_hex2bin_amd64 hex2bin_invs hex2bin_correct_lift. Qed.
