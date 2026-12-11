(* strncasecmp -- case-insensitive, length-limited string comparison
   (Linux 6.18.67, lib/string.c, x86_64)

   SEMANTICS
   ---------
   strncasecmp(s1, s2, len) walks both strings for at most len bytes.  Equal raw
   bytes are skipped without touching the stack.  At the first raw mismatch it saves
   RBX and folds both bytes with the kernel's tolower, which reads the _ctype table.
   It stops at a NUL byte (returning the raw difference) or at a folded mismatch
   (returning the folded difference); it returns 0 if len bytes match.

   SPECIFICATION (see ../POSTCONDITIONS.md, "strncasecmp")
   -------------------------------------------------------
   The kernel-doc gives no return-value contract, so it is read from the source.
   Postcondition sncase_post: for some K <= len, positions 0..K-1 are nonzero in both
   strings and equal under tl (tolower); then K = len and EAX = 0, or one of
   s1[K], s2[K] is 0 and EAX = s1[K] - s2[K] (32-bit), or tl(s1[K]) <> tl(s2[K]) and
   EAX = tl(s1[K]) - tl(s2[K]) (32-bit).  tl adds 32 to bytes whose _ctype _U bit is
   set; the precondition ctype_ok fixes those bytes to 'A'..'Z', 0xC0..0xD6 and
   0xD8..0xDE, as in the 6.18.67 table.  RBX and RSP are restored.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol strncasecmp at 0xffffffff81ec5b10 (189 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_strncasecmp_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = s1, RSI = s2, RDX = len, RSP = rsp, RBX = rbx.  Preconditions: the
            _ctype table at 0xffffffff82188620 has bit 0 (_U) set exactly on the
            upper-case bytes above (ctype_ok); the table and the bytes of s1, s2
            that are read lie outside the 8-byte slot below rsp.
   Output:  At each RET, sncase_post (EAX), RSP = rsp, RBX = rbx.
   Frame:   The only memory written is the RBX save slot; RBX is restored; the
            other callee-saved registers are not modified.
   Invariants: entry, raw-compare loop 0xffffffff81ec5b21, case-folding path
     0xffffffff81ec5b3a (after the push), advance 0xffffffff81ec5b6c.
   strncasecmp_correct holds in any program that contains this function at its
   address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_strncasecmp_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset.
Open Scope N.

Theorem strncasecmp_nwc: forall s2 s1, lk_strncasecmp_amd64 s1 = lk_strncasecmp_amd64 s2.
Proof. reflexivity. Qed.

Theorem strncasecmp_welltyped: welltyped_prog x64typctx lk_strncasecmp_amd64.
Proof. exact welltyped. Qed.

Theorem strncasecmp_preserves_callee_saved:
  forall v, In v [R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_strncasecmp_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* The _ctype table and its _U (upper-case) bit, as in the 6.18.67 table:
   'A'..'Z' and the Latin-1 capitals 0xC0..0xD6, 0xD8..0xDE. *)
Definition ctype_addr := 0xffffffff82188620.
Definition upper (c:N) :=
  ((65 <=? c) && (c <=? 90)) || ((192 <=? c) && (c <=? 214)) || ((216 <=? c) && (c <=? 222)).
Definition ctype_ok (m:memory) := forall c, c < 256 -> N.testbit (m Ⓑ[ctype_addr ⊕ c]) 0 = upper c.

(* The kernel's tolower *)
Definition tl (c:N) := if upper c then c + 32 else c.

(* a is outside the 8-byte slot below rsp that holds the saved RBX *)
Definition offslot (rsp a:N) := 8 <= msub 64 a (msub 64 rsp 8).

(* s[0..k) is nonzero, case-insensitively equal *)
Definition same (m:memory) (a b k:N) :=
  forall j, j < k -> m Ⓑ[a ⊕ j] <> 0 /\ m Ⓑ[b ⊕ j] <> 0 /\ tl (m Ⓑ[a ⊕ j]) = tl (m Ⓑ[b ⊕ j]).

Lemma same_succ: forall m a b k, same m a b k ->
  m Ⓑ[a ⊕ k] <> 0 -> m Ⓑ[b ⊕ k] <> 0 -> tl (m Ⓑ[a ⊕ k]) = tl (m Ⓑ[b ⊕ k]) -> same m a b (k+1).
Proof. intros. unfold same. apply scanned_succ. exact H. repeat split; assumption. Qed.

Lemma push_read: forall (m:memory) rsp v x, offslot rsp x ->
  (setmem 64 LittleE 8 m (msub 64 rsp 8) v) Ⓑ[x] = m Ⓑ[x].
Proof.
  intros m rsp v x OFF. apply getmem_noverlap. intros [i0 [j [I0 [J E]]]]. unfold offslot in OFF.
  replace i0 with 0 in E by lia. rewrite N.add_0_r in E.
  assert (msub 64 x (msub 64 rsp 8) = j) by mlia. lia.
Qed.

Lemma ct_addr: forall y, msub 64 y 2112322016 = ctype_addr ⊕ y.
Proof.
  intros. unfold msub, ctype_addr.
  replace (2^64 - 2112322016 mod 2^64) with 0xffffffff82188620 by reflexivity.
  rewrite N.add_comm. reflexivity.
Qed.

Lemma bit0_mod2: forall x, (x mod 2 =? 0) = negb (N.testbit x 0).
Proof.
  intro x. assert (H: x mod 2 = 0 \/ x mod 2 = 1) by (pose proof (N.mod_lt x 2); lia).
  rewrite (N.div_mod x 2) at 2 by discriminate.
  destruct H as [H|H]; rewrite H; [rewrite N.add_0_r, N.testbit_even_0 | rewrite N.testbit_odd_0]; reflexivity.
Qed.

Lemma upper_lt: forall c, upper c = true -> c + 32 < 2^8.
Proof.
  intros c U. unfold upper in U. repeat rewrite Bool.orb_true_iff, Bool.andb_true_iff, !N.leb_le in U.
  change (2^8) with 256. lia.
Qed.

Definition sncase_post (m:memory) (a b len v:N) :=
  exists K, K <= len /\ same m a b K /\
    ((K = len /\ v = 0) \/
     (K < len /\ (m Ⓑ[a ⊕ K] = 0 \/ m Ⓑ[b ⊕ K] = 0) /\ v = msub 32 (m Ⓑ[a ⊕ K]) (m Ⓑ[b ⊕ K])) \/
     (K < len /\ m Ⓑ[a ⊕ K] <> 0 /\ m Ⓑ[b ⊕ K] <> 0 /\ tl (m Ⓑ[a ⊕ K]) <> tl (m Ⓑ[b ⊕ K]) /\
      v = msub 32 (tl (m Ⓑ[a ⊕ K])) (tl (m Ⓑ[b ⊕ K])))).

Definition sncase_exit (t:trace) :=
  match t with (Addr x,_)::_ => match x with
  | 0xffffffff81ec5ba8 | 0xffffffff81ec5baf | 0xffffffff81ec5bb7 | 0xffffffff81ec5bbb
  | 0xffffffff81ec5bbf | 0xffffffff81ec5bcc => true
  | _ => false
  end | _ => false end.

Definition sncase_invs (m a b len rsp rbx:N) (t:trace) :=
  match t with (Addr x,s)::_ => match x with
  | 0xffffffff81ec5b10 => Some (s V_MEM64 = m /\ s R_RDI = a /\ s R_RSI = b /\ s R_RDX = len /\
                            s R_RSP = rsp /\ s R_RBX = rbx)
  (* before the push: s1[0..k) = s2[0..k) exactly *)
  | 0xffffffff81ec5b21 => Some (s V_MEM64 = m /\ s R_R11 = a /\ s R_RSI = b /\ s R_RDX = len /\
                            s R_RSP = rsp /\ s R_RBX = rbx /\ exists k, s R_R8 = k /\ k < len /\
                            same m a b k)
  (* after the push, at a raw mismatch at k *)
  | 0xffffffff81ec5b3a => Some (s V_MEM64 = setmem 64 LittleE 8 m (msub 64 rsp 8) rbx /\
                            s R_R11 = a /\ s R_RSI = b /\ s R_RDX = len /\
                            s R_RSP = msub 64 rsp 8 /\ rsp < 2^64 /\ rbx < 2^64 /\
                            exists k, s R_R8 = k /\ k < len /\ same m a b k /\
                            s R_RDI = m Ⓑ[a ⊕ k] /\ s R_RCX = m Ⓑ[b ⊕ k] /\
                            m Ⓑ[a ⊕ k] <> 0 /\ m Ⓑ[b ⊕ k] <> 0 /\ m Ⓑ[a ⊕ k] <> m Ⓑ[b ⊕ k])
  (* after the push, position k matched *)
  | 0xffffffff81ec5b6c => Some (s V_MEM64 = setmem 64 LittleE 8 m (msub 64 rsp 8) rbx /\
                            s R_R11 = a /\ s R_RSI = b /\ s R_RDX = len /\
                            s R_RSP = msub 64 rsp 8 /\ rsp < 2^64 /\ rbx < 2^64 /\
                            exists k, s R_R8 = k /\ k < len /\ same m a b (k+1))
  | 0xffffffff81ec5ba8 | 0xffffffff81ec5baf | 0xffffffff81ec5bb7 | 0xffffffff81ec5bbb
  | 0xffffffff81ec5bbf | 0xffffffff81ec5bcc =>
      Some (sncase_post m a b len (s R_RAX) /\ s R_RSP = rsp /\ s R_RBX = rbx)
  | _ => None
  end | _ => None end.

Theorem strncasecmp_correct_lift:
  forall s t s' x' m a b len rsp rbx
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81ec5b10,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (A: s R_RDI = a) (B: s R_RSI = b) (LEN: s R_RDX = len)
         (RSP: s R_RSP = rsp) (RBX: s R_RBX = rbx)
         (CT: ctype_ok m) (CTS: forall c, c < 256 -> offslot rsp (ctype_addr ⊕ c))
         (AS: forall j, j < len -> (forall i, i < j -> m Ⓑ[a ⊕ i] <> 0) -> offslot rsp (a ⊕ j))
         (BS: forall j, j < len -> (forall i, i < j -> m Ⓑ[b ⊕ i] <> 0) -> offslot rsp (b ⊕ j)),
  satisfies_all lk_strncasecmp_amd64 (sncase_invs m a b len rsp rbx) sncase_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 CT CTS AS BS. rename t1 into t.
  destruct_inv 64 PRE.

  (* entry *)
  destruct PRE as [MEM [A [B [LEN [RSP RBX]]]]].
  repeat x64_step; eqb_to_prop_lk.
    split; [|split; assumption]. exists 0. split. lia. split. intros j J; lia. left. split; [lia|reflexivity].
    repeat (split; [reflexivity || assumption|]). exists 0. split. reflexivity. split. lia. intros j J; lia.

  (* before the push *)
  destruct PRE as [MEM [R11 [B [LEN [RSP [RBX [k [R8 [KL SAME]]]]]]]]].
  assert (LL: len < 2^64) by (rewrite <- LEN; apply (MDL1 R_RDX 64), eq_refl).
  repeat x64_step; eqb_to_prop_lk; rewrite ?byte_plus in *.
    (* s1[k] = 0 *)
    split; [|split; assumption]. exists k. split. lia. split. assumption.
    right. left. split. assumption. split. left. assumption. reflexivity.
    (* s2[k] = 0 *)
    split; [|split; assumption]. exists k. split. lia. split. assumption.
    right. left. split. assumption. split. right. assumption. reflexivity.
    (* equal, k+1 = len *)
    split; [|split; assumption]. exists len. split. lia. split.
      replace len with (k+1) by (unfold msub in BC2; change (2^64) with 18446744073709551616 in *; lia).
      apply same_succ; try assumption. f_equal. assumption.
    left. split; reflexivity.
    (* equal, continue *)
    repeat (split; [reflexivity || assumption|]).
    exists (k+1). split. rewrite N.mod_small by lia. apply N.add_comm.
    split. assert (k + 1 <> len) by (intro E; apply BC2; unfold msub; change (2^64) with 18446744073709551616 in *; lia). lia.
    apply same_succ; try assumption. f_equal. assumption.
    (* raw mismatch: push and go to the case-folding path *)
    assert (RL: rsp < 2^64) by (rewrite <- RSP; apply (MDL1 R_RSP 64), eq_refl).
    assert (BXL: rbx < 2^64) by (rewrite <- RBX; apply (MDL1 R_RBX 64), eq_refl).
    repeat (split; [reflexivity || assumption|]).
    exists k. repeat (split; [reflexivity || assumption|]). assumption.
  (* after the push: case folding at a raw mismatch *)
  destruct PRE as [MEM [R11 [B [LEN [RSP [RL [BXL [k [R8 [KL [SAME [RDI [RCX [NZA [NZB NE]]]]]]]]]]]]]]].
  assert (CTM: forall c, c < 256 ->
    N.testbit ((setmem 64 LittleE 8 m (msub 64 rsp 8) rbx) Ⓑ[ctype_addr ⊕ c]) 0 = upper c).
    intros c C. rewrite push_read by (apply CTS; assumption). apply CT, C.
  assert (AL: m Ⓑ[a ⊕ k] < 256) by apply getmem_bound.
  assert (BL: m Ⓑ[b ⊕ k] < 256) by apply getmem_bound.
  assert (TA: tl (m Ⓑ[a ⊕ k]) = if upper (m Ⓑ[a ⊕ k]) then m Ⓑ[a ⊕ k] + 32 else m Ⓑ[a ⊕ k]) by reflexivity.
  assert (TB: tl (m Ⓑ[b ⊕ k]) = if upper (m Ⓑ[b ⊕ k]) then m Ⓑ[b ⊕ k] + 32 else m Ⓑ[b ⊕ k]) by reflexivity.
  repeat x64_step; rewrite ?ct_addr in *; rewrite ?byte_plus in *;
    rewrite ?bit0_mod2, ?(CTM _ AL), ?(CTM _ BL) in *;
    destruct (upper (m Ⓑ[a ⊕ k])) eqn:UA, (upper (m Ⓑ[b ⊕ k])) eqn:UB; simpl negb in *;
    try discriminate;
    try rewrite (N.mod_small (32 + m Ⓑ[a ⊕ k])) in * by (pose proof (upper_lt _ UA); lia);
    try rewrite (N.mod_small (32 + m Ⓑ[b ⊕ k])) in * by (pose proof (upper_lt _ UB); lia);
    eqb_to_prop_lk.
  all: try first
   [ (* mismatch after folding: return tl(s1[k]) - tl(s2[k]) *)
     split; [|split; reflexivity]; exists k; split; [lia|]; split; [assumption|];
     right; right; split; [assumption|]; split; [assumption|]; split; [assumption|];
     split; [rewrite TA, TB; lia | rewrite TA, TB; f_equal; lia]
   | (* folded bytes equal: position k matched *)
     repeat (split; [reflexivity || assumption|]);
     exists k; split; [assumption|]; split; [assumption|];
     apply same_succ; try assumption; rewrite TA, TB;
     repeat match goal with H: msub 8 _ _ = _ |- _ =>
       unfold msub in H; change (2^8) with 256 in H end;
     try pose proof (upper_lt _ UA); try pose proof (upper_lt _ UB);
     change (2^8) with 256 in *; lia ].

  (* after the push, position k matched: advance *)
  destruct PRE as [MEM [R11 [B [LEN [RSP [RL [BXL [k [R8 [KL SAME]]]]]]]]]].
  assert (LL: len < 2^64) by (rewrite <- LEN; apply (MDL1 R_RDX 64), eq_refl).
  assert (RDA: k+1 < len -> (setmem 64 LittleE 8 m (msub 64 rsp 8) rbx) Ⓑ[1 + a + k] = m Ⓑ[a ⊕ (k+1)]).
    intro K1. replace (1+a+k) with (a+(k+1)) by lia. rewrite byte_plus. apply push_read.
    apply AS; [lia | intros i I; apply SAME; lia].
  assert (RDB: k+1 < len -> (setmem 64 LittleE 8 m (msub 64 rsp 8) rbx) Ⓑ[1 + b + k] = m Ⓑ[b ⊕ (k+1)]).
    intro K1. replace (1+b+k) with (b+(k+1)) by lia. rewrite byte_plus. apply push_read.
    apply BS; [lia | intros i I; apply SAME; lia].
  repeat x64_step; eqb_to_prop_lk.
    (* k+1 = len *)
    split; [|split; reflexivity]. exists len. split. lia. split.
      replace len with (k+1) by mlia. assumption.
    left. split; reflexivity.
  all: assert (K1: k+1 < len) by mlia; rewrite ?(RDA K1), ?(RDB K1) in *.
    (* next byte of s1 or s2 is zero *)
    1-2: split; [|split; reflexivity]; exists (k+1); split; [lia|]; split; [assumption|];
      right; left; split; [assumption|]; split; [first [left; assumption | right; assumption] | reflexivity].
    (* equal: continue *)
    repeat (split; [reflexivity || assumption|]).
    exists (k+1). split. rewrite N.mod_small by lia. apply N.add_comm. split. assumption.
    apply same_succ; try assumption. f_equal. assumption.
    (* raw mismatch: case folding *)
    repeat (split; [reflexivity || assumption|]).
    exists (k+1). split. rewrite N.mod_small by lia. apply N.add_comm.
    repeat (split; [reflexivity || assumption|]). assumption.
Qed.

Theorem strncasecmp_correct:
  forall prog (SUB: lk_strncasecmp_amd64 ⊆2 prog)
         s t s' x' m a b len rsp rbx
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81ec5b10,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (A: s R_RDI = a) (B: s R_RSI = b) (LEN: s R_RDX = len)
         (RSP: s R_RSP = rsp) (RBX: s R_RBX = rbx)
         (CT: ctype_ok m) (CTS: forall c, c < 256 -> offslot rsp (ctype_addr ⊕ c))
         (AS: forall j, j < len -> (forall i, i < j -> m Ⓑ[a ⊕ i] <> 0) -> offslot rsp (a ⊕ j))
         (BS: forall j, j < len -> (forall i, i < j -> m Ⓑ[b ⊕ i] <> 0) -> offslot rsp (b ⊕ j)),
  satisfies_all prog (sncase_invs m a b len rsp rbx) sncase_exit ((x',s')::t).
Proof. intros. lift_to_prog lk_strncasecmp_amd64 sncase_invs strncasecmp_correct_lift. Qed.
