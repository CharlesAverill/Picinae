(* strcspn -- length of the initial segment of a string with no rejected bytes

   SEMANTICS
   ---------
   strcspn(s, reject) returns the number of leading bytes of s that are not
   in reject.  In glibc 2.44 the strcspn IFUNC selects the generic C
   implementation (string/strcspn.c) on x86-64 CPUs without SSE4.2.  If
   reject has fewer than two bytes it returns strchrnul(s, reject[0]) - s.
   Otherwise it zeroes a 256-byte table on the stack, sets table[c] = 1 for
   every byte c of reject and for the NUL, tests s[0..3] one at a time, and
   then tests four bytes per iteration from s & -4 until table[s[i]] is 1.
   The function keeps a frame pointer and a stack-protector canary.

   SPECIFICATION (man 3 strcspn, Linux man-pages 5.10, Ubuntu 22.04)
   ------------------------------------------------------------------

     size_t strcspn(const char *s, const char *reject);

     The strcspn() function calculates the length of the initial segment of
     s which consists entirely of bytes not in reject.

     The strcspn() function returns the number of bytes in the initial
     segment of s which are not in the string reject.

   REPAIR NOTES (glibc 2.35 -> 2.44)
   ---------------------------------
   Ported from ../claude/amd64_strcspn_sse2_proof.v (the glibc 2.35 proof of strcspn_sse2_amd64)
   by repair/port_proof.py.  Unchanged instructions: 7 of 51.
   Mechanical change (addresses only): the code addresses in the invariant,
   exit and table matches and the entry point were moved to the 2.44 lift:
     0x1c4620 -> 0x1cf7c0, 0x1c46c6 -> 0x1cf960
   Moved data / external addresses (from aligned instructions):
     0x1c4650 -> 0x1cf990
   Not mapped automatically (changed code): 1852988, 1853008, 1853017, 1853028, 1853039, 1853076, 1853083, 1853091, 1853099
   Hand changes: full rewrite.  2.44 replaces __strcspn_sse2 with the
     generic C strcspn, so only the specification (cspn) and the overall
     table design carry over.
     * frame: PUSH RBP; MOV RBP,RSP; SUB RSP,0x120.  The canary from
       FS:[0x28] is at sp-16, the table at sp-280, the spill of s at
       sp-288 and the strchrnul return address at sp-304.  The window is
       304 bytes (2.35: 256), so SFS/SFR take 304, and the new
       precondition NOVC puts the canary outside the frame.
     * a short reject (reject[0] = 0 or reject[1] = 0) calls strchrnul.
       This adds subroutine 0 (Inv at 0x128580, Post at the return address
       0x1cf987) and the hypothesis SCN: strchrnul_contract, in the style of
       amd64_memccpy_proof.v.  Lemmas cspn_one and rd_prefix turn
       strchrnul's result into cspn.
     * table entries are 0 or 1 (2.35: table[c] = c).  tbl_ok is restated,
       and tbl_upd1, tbl_zero (the 16 MOVAPS stores) and tbl01 are new.
     * invariants: 0x1cf978 (before the call), 0x1cf860 (entering reject[j]),
       0x1cf900 (the aligned scan from s & -4, after s[0..3]).
     * the stack-protector exit (JNZ to 0x1cf990) is refuted by
       canary_ok/can_ref: the frame does not overlap FS:0x28.
     * the Post at the RET also states RBP = rbp and saved5 (RBX, R12-R15),
       because 2.44 pushes and restores RBP.
     * BUILD: Qed takes about 300 s; the file needs about 10 GB.

   PROVENANCE
   ----------
   Binary:  /usr/lib/x86_64-linux-gnu/libc.so.6, glibc 2.44-1ubuntu2 (Ubuntu 26.10)
            sha256 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
            symbol FUN_001cf7c0 at Ghidra address 0x1cf7c0 (image base 0x100000)
   Lifter:  Ghidra 12.1 (headless, PyGhidra) with the x86 SLEIGH patch in
            lifter/sleigh, + the pcode2coq copy in lifter/pcode2coq (l35 IL style,
            which reproduces the IL of the 2.35 lifts), driven by lifter/lift.ps1;
            see strcspn_generic_amd64.v (global addresses).
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = s, RSI = reject, RSP = sp, FS_BASE = fs; m = memory on
            entry.  Neither string (up to and including its NUL) lies in
            the 304 bytes below sp, the frame (saved RBP, canary, table,
            spill of s and the strchrnul return address), and the canary
            at FS:0x28 lies outside the frame.  The call to strchrnul
            (0x128580) is assumed to meet strchrnul_contract: it returns a
            pointer to the first byte of s equal to (char)c, or to the NUL,
            changes no memory, and preserves RBX, RBP, R12-R15 and FS_BASE.
   Output:  At the RET, RAX = n with cspn m s reject n (amd64_cstring.v): the
            first n bytes of s are nonzero and not in reject, and byte n is
            the NUL or in reject.  RSP = sp; RBP, RBX and R12-R15 have their
            entry values.  Memory agrees with m outside [sp-304, sp).
 *)

Require Import Picinae_amd64.
Require Import strcspn_generic_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Require Import amd64_common.
Require Import amd64_cstring.
Import ListNotations.
Open Scope N.

Theorem strcspn_generic_nwc: forall s2 s1, strcspn_generic_amd64 s1 = strcspn_generic_amd64 s2.
Proof. reflexivity. Qed.

Theorem strcspn_generic_welltyped: welltyped_prog x64typctx strcspn_generic_amd64.
Proof. Picinae_typecheck. Qed.

(* 2.44 sets up a frame pointer, so RBP is assigned (and restored by LEAVE). *)
Theorem strcspn_generic_preserves_callee_saved:
  forall v, In v [R_RBX; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates strcspn_generic_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition P_STRCHRNUL := 0x128580.
Definition RET_SCN := 0x1cf987.          (* after CALL strchrnul *)

Definition strcspn_with (cp: store -> addr -> N * stmt) : program := fun s a =>
  match strcspn_generic_amd64 s a with Some x => Some x | None => Some (cp s a) end.

Definition welltyped_code (cp: store -> addr -> N * stmt) :=
  forall s a, exists c', hastyp_stmt x64typctx x64typctx (snd (cp s a)) c'.

Lemma strcspn_with_welltyped:
  forall cp, welltyped_code cp -> welltyped_prog x64typctx (strcspn_with cp).
Proof.
  intros cp WT s a. unfold strcspn_with.
  pose proof (strcspn_generic_welltyped s a) as H.
  destruct (strcspn_generic_amd64 s a). exact H. destruct (cp s a) eqn:E. specialize (WT s a). rewrite E in WT. exact WT.
Qed.

(* The frame: saved RBP at sp-8, the stack-protector canary at sp-16, the
   256-byte table at sp-0x118, s spilled at sp-0x120, and the return address
   of the strchrnul call at sp-0x130. *)
Definition fr (sp:N) := sp ⊖ 304.
Definition T (sp:N) := sp ⊖ 280.

Section Invariants.
  Variables (sp:N) (mem:memory) (s r fs:N).
  Variables rbx rbp r12 r13 r14 r15 : N.

  Definition saved (st:store) :=
    st R_RBX = rbx /\ st R_RBP = rbp /\ st R_R12 = r12 /\
    st R_R13 = r13 /\ st R_R14 = r14 /\ st R_R15 = r15.

  Definition saved5 (st:store) :=
    st R_RBX = rbx /\ st R_R12 = r12 /\ st R_R13 = r13 /\ st R_R14 = r14 /\ st R_R15 = r15.

  (* the frame after the prologue *)
  Definition frame (st:store) :=
    st R_RBP = sp ⊖ 8 /\ st R_FS_BASE = fs /\
    st V_MEM64 Ⓠ[sp ⊖ 8] = rbp /\ st V_MEM64 Ⓠ[sp ⊖ 16] = mem Ⓠ[fs ⊕ 0x28] /\
    agree (fr sp) 304 mem (st V_MEM64) /\ saved5 st.

  (* Bytes r[0..L) are nonzero. *)
  Definition nz (L:N) := forall i, i < L -> mem Ⓑ[r ⊕ i] <> 0.

  (* After r[0..L) are entered: entry c is 0 or 1, and 1 exactly when c
     occurs among them. *)
  Definition tbl_ok (M:memory) (L:N) :=
    forall c, c < 256 ->
      (M Ⓑ[T sp ⊕ c] = 0 \/ M Ⓑ[T sp ⊕ c] = 1) /\
      (M Ⓑ[T sp ⊕ c] = 1 <-> exists i, i < L /\ mem Ⓑ[r ⊕ i] = c).

  (* Bytes s[0..k) are nonzero and not rejected. *)
  Definition scanned (k:N) := forall i, i < k -> mem Ⓑ[s ⊕ i] <> 0 /\ ~ inset mem r (mem Ⓑ[s ⊕ i]).

  Definition invs X (Inv Post: inv_type X) (NoInv:X) (st:store) (x:addr) : X :=
    match x with
    (* strchrnul (subroutine 0): strchrnul(s, c) *)
    | 0x128580 => Inv 0 (st R_RDI = s /\ st R_RSI = r /\ st R_RSP = sp /\ st V_MEM64 = mem /\
                         mem Ⓠ[sp] = RET_SCN /\ saved st)
    | 0x1cf987 => Post 0 (exists n, (forall k, k < n -> mem Ⓑ[s ⊕ k] <> 0 /\ mem Ⓑ[s ⊕ k] <> r mod 2^8) /\
                          (mem Ⓑ[s ⊕ n] = 0 \/ mem Ⓑ[s ⊕ n] = r mod 2^8) /\
                          st R_RAX = s ⊕ n /\ st R_RSP = sp ⊕ 8 /\ st V_MEM64 = mem /\
                          st R_FS_BASE = fs /\ saved st)
    (* strcspn (subroutine 1) *)
    | 0x1cf7c0 => Inv 1 (st R_RDI = s /\ st R_RSI = r /\ st R_RSP = sp /\ st V_MEM64 = mem /\
                         st R_FS_BASE = fs /\ saved st)
    (* reject has at most one byte: strchrnul(s, reject[0]) *)
    | 0x1cf978 => Inv 1 (st R_RAX = mem Ⓑ[r] /\ (mem Ⓑ[r] = 0 \/ mem Ⓑ[r ⊕ 1] = 0) /\
                         st R_RDI = s /\ st R_RSP = sp ⊖ 296 /\ frame st)
    (* entering reject into the table *)
    | 0x1cf860 => Inv 1 (exists j, st R_RSI = r ⊕ j /\ st R_RDX = T sp /\ st R_RDI = s /\
                         nz j /\ tbl_ok (st V_MEM64) j /\ st R_RSP = sp ⊖ 296 /\ frame st)
    (* the aligned scan: bytes s[0 .. 4k+4-(s mod 4)) are not rejected *)
    | 0x1cf900 => Inv 1 (exists k L, st R_RAX = (s - s mod 4) ⊕ 4*k /\ st R_RDX = T sp /\ st R_RDI = s /\
                         slen mem r L /\ tbl_ok (st V_MEM64) (L+1) /\ scanned (4*k + 4 - s mod 4) /\
                         st R_RSP = sp ⊖ 296 /\ frame st)
    | 0x1cf960 => Post 1 (cspn mem s r (st R_RAX) /\ st R_RSP = sp /\ st R_RBP = rbp /\ saved5 st /\
                          agree (fr sp) 304 mem (st V_MEM64))
    | _ => NoInv
    end.

  Definition exits0 cp := make_exits 0 (strcspn_with cp) invs.
  Definition invs0 cp := make_invs 0 (strcspn_with cp) invs.
  Definition exits1 cp := make_exits 1 (strcspn_with cp) invs.
  Definition invs1 cp := make_invs 1 (strcspn_with cp) invs.
End Invariants.

(* The callee contract: strchrnul returns a pointer to the first byte of s
   equal to (char) c, or to its terminator, changes no memory, and leaves
   the callee-saved registers and FS_BASE as they were. *)
Definition strchrnul_contract (cp: store -> addr -> N * stmt) :=
  forall st t xs' sp mem p c fs rbx rbp r12 r13 r14 r15,
  startof t xs' = (Addr P_STRCHRNUL, st) -> models x64typctx st ->
  st R_RDI = p -> st R_RSI = c -> st R_RSP = sp -> st V_MEM64 = mem ->
  saved rbx rbp r12 r13 r14 r15 st -> mem Ⓠ[sp] = RET_SCN ->
  satisfies_all (strcspn_with cp)
    (invs0 sp mem p c fs rbx rbp r12 r13 r14 r15 cp)
    (exits0 sp mem p c fs rbx rbp r12 r13 r14 r15 cp) (xs'::t).


(* The aligned scan starts at s & -4. *)
Lemma land_m4: forall x, x < 2^64 -> N.land x 18446744073709551612 = x - x mod 4.
Proof.
  intros x X. change 18446744073709551612 with (N.lnot 3 64).
  rewrite <- ldiff_land_low2 by exact X. rewrite ldiff_sub.
  change 3 with (N.ones 2). rewrite N.land_ones. reflexivity.
Qed.

(* A store inside the window, on the right-hand memory. *)
Lemma agree_setwin_r:
  forall lo len M1 M2 L a v, 0 < L -> L <= 2^64 -> len <= 2^64 -> msub 64 a lo + L <= len ->
  agree lo len M1 M2 -> agree lo len M1 (setmem 64 LittleE L M2 a v).
Proof.
  intros lo len M1 M2 L a v L0 LL LN W A b B. rewrite (A b B). symmetry.
  apply (agree_setwin lo len M2 M2 L a v L0 LL LN W (agree_refl lo len M2) b B).
Qed.

(* Reading reject (or s) through the current memory gives the original
   bytes up to and including the first NUL. *)
Lemma read_str:
  forall m mem lo p k a, agree lo 304 m mem -> strfree lo 304 m p ->
  (forall i, i < k -> m Ⓑ[p ⊕ i] <> 0) -> a mod 2^64 = (p + k) mod 2^64 ->
  mem Ⓑ[a] = m Ⓑ[p ⊕ k].
Proof.
  intros m mem lo p k a AG SF NZ A. rewrite <- getmem_mod_l, A.
  symmetry. apply AG, SF, NZ.
Qed.

Lemma tbl_upd1:
  forall sp mem r M L c, tbl_ok sp mem r M L -> mem Ⓑ[r ⊕ L] = c -> c < 256 ->
  tbl_ok sp mem r (setmem 64 LittleE 1 M (T sp + c) 1) (L+1).
Proof.
  intros sp mem r M L c TB RC C b B. rewrite byte_setmem_cases by lia.
  assert (E: msub 64 (T sp ⊕ b) (T sp + c) = if c <=? b then b - c else 2^64 + b - c).
  { destruct (N.leb_spec c b); apply msub_add_l.
    - change (2^64) with 18446744073709551616. lia.
    - rewrite N.mod_mod by discriminate. f_equal. lia.
    - change (2^64) with 18446744073709551616. lia.
    - rewrite N.mod_mod by discriminate.
      change (2^64) with 18446744073709551616.
      replace (T sp + c + (18446744073709551616 + b - c)) with (T sp + b + 1 * 18446744073709551616) by lia.
      rewrite N.mod_add by discriminate. reflexivity. }
  rewrite E. destruct (TB b B) as [Z EQ].
  destruct (N.leb_spec c b) as [H|H]; [destruct (N.ltb_spec (b - c) 1) as [H1|H1]|].
  - assert (b = c) by lia. subst b. replace (c - c) with 0 by lia. cbn [N.mul N.add].
    rewrite xbits_0_i. change (1 mod 2^8) with 1.
    split. right. reflexivity. split; intros _. exists L. split. lia. exact RC. reflexivity.
  - assert (b <> c) by lia. split. exact Z. rewrite EQ. split.
    + intros [i [I HH]]. exists i. split. lia. exact HH.
    + intros [i [I HH]]. exists i. split; [|exact HH]. destruct (N.eq_dec i L). subst i. congruence. lia.
  - replace (2^64 + b - c <? 1) with false by (symmetry; apply N.ltb_ge; change (2^64) with 18446744073709551616; lia).
    assert (b <> c) by lia. split. exact Z. rewrite EQ. split.
    + intros [i [I HH]]. exists i. split. lia. exact HH.
    + intros [i [I HH]]. exists i. split; [|exact HH]. destruct (N.eq_dec i L). subst i. congruence. lia.
Qed.

(* With reject and its NUL entered, the table marks exactly the NUL and
   the rejected bytes. *)
Lemma tbl_iff:
  forall mem r L c, slen mem r L ->
  ((exists i, i < L+1 /\ mem Ⓑ[r ⊕ i] = c) <-> (c = 0 \/ inset mem r c)).
Proof.
  intros mem r L c [PRE END]. split.
  - intros [i [I H]]. destruct (N.eq_dec c 0) as [C0|C0]. left. exact C0. right.
    assert (IL: i < L) by (destruct (N.eq_dec i L); [subst i; congruence | lia]).
    exists i. split. exact H. intros k K. apply PRE. lia.
  - intros [H|[j [H P]]].
    + subst c. exists L. split. lia. exact END.
    + exists j. split; [|exact H]. destruct (N.lt_ge_cases j (L+1)) as [J|J]. exact J.
      exfalso. apply (P L). lia. exact END.
Qed.

Lemma tbl_hit:
  forall sp mem r M L c, tbl_ok sp mem r M (L+1) -> slen mem r L -> c < 256 ->
  M Ⓑ[T sp ⊕ c] <> 0 -> c = 0 \/ inset mem r c.
Proof.
  intros sp mem r M L c TB SL C H. destruct (TB c C) as [[Z|Z] EQ]. contradiction.
  apply (tbl_iff mem r L c SL), EQ, Z.
Qed.

Lemma tbl_miss:
  forall sp mem r M L c, tbl_ok sp mem r M (L+1) -> slen mem r L -> c < 256 ->
  M Ⓑ[T sp ⊕ c] = 0 -> ~ (c = 0 \/ inset mem r c).
Proof.
  intros sp mem r M L c TB SL C H HH.
  apply (tbl_iff mem r L c SL), (proj2 (TB c C)) in HH. congruence.
Qed.

Lemma cspn_mod: forall m s r n, cspn m s r n -> cspn m s r (n mod 2^64).
Proof.
  intros m s r n [P E]. pose proof (N.mod_le n (2^64) ltac:(discriminate)). split.
  - intros k K. apply P. lia.
  - rewrite N.add_mod_idemp_r by discriminate. exact E.
Qed.

Lemma cspn_found:
  forall sp mem s r M L i, tbl_ok sp mem r M (L+1) -> slen mem r L -> scanned mem s r i ->
  M Ⓑ[T sp ⊕ mem Ⓑ[s ⊕ i]] <> 0 -> cspn mem s r i.
Proof.
  intros sp mem s r M L i TB SL SC H. split. exact SC.
  destruct (tbl_hit sp mem r M L _ TB SL (getmem_bound 64 LittleE 1 _ _) H) as [H0|H0].
  left. exact H0. right. exact H0.
Qed.

Lemma scanned_ext:
  forall sp mem s r M L i, tbl_ok sp mem r M (L+1) -> slen mem r L -> scanned mem s r i ->
  M Ⓑ[T sp ⊕ mem Ⓑ[s ⊕ i]] = 0 -> scanned mem s r (i+1).
Proof.
  intros sp mem s r M L i TB SL SC H j J.
  pose proof (tbl_miss sp mem r M L _ TB SL (getmem_bound 64 LittleE 1 _ _) H) as NO.
  destruct (N.lt_ge_cases j i) as [JI|JI]. apply SC, JI.
  replace j with i by lia. split; intro HH; apply NO; [left|right]; exact HH.
Qed.

Lemma tbl_init:
  forall sp mem r M, (forall c, c < 256 -> M Ⓑ[T sp ⊕ c] = 0) -> tbl_ok sp mem r M 0.
Proof.
  intros sp mem r M Z c C. rewrite (Z c C). split. left. reflexivity.
  split. discriminate. intros [i [I _]]. lia.
Qed.

(* A byte at offset x from a store's start: stores of zero cover it. *)
Lemma byte_set0_in:
  forall M a b L, 0 < L -> L <= 2^64 -> msub 64 b a < L -> (setmem 64 LittleE L M a 0) Ⓑ[b] = 0.
Proof.
  intros M a b L L0 LL H. rewrite byte_setmem_cases by assumption.
  apply N.ltb_lt in H. rewrite H. apply xbits_0_l.
Qed.

Lemma byte_set_out:
  forall M a b L v, 0 < L -> L <= 2^64 -> L <= msub 64 b a -> (setmem 64 LittleE L M a v) Ⓑ[b] = M Ⓑ[b].
Proof.
  intros M a b L v L0 LL H. rewrite byte_setmem_cases by assumption.
  apply N.ltb_ge in H. rewrite H. reflexivity.
Qed.

Lemma msub_add_s: forall x n, x < 2^64 -> msub 64 (x + n) x = n mod 2^64.
Proof.
  intros x n X. unfold msub. rewrite (N.mod_small x) by exact X.
  replace (x + n + (2^64 - x)) with (n + 1 * 2^64) by lia. apply N.mod_add. discriminate.
Qed.

Lemma msub_dec: forall n d, d < 2^64 -> msub 64 ((n + d) mod 2^64) d = n mod 2^64.
Proof.
  intros n d D. unfold msub. rewrite (N.mod_small d) by exact D.
  rewrite N.add_mod_idemp_l by discriminate.
  replace (n + d + (2^64 - d)) with (n + 1 * 2^64) by lia. apply N.mod_add. discriminate.
Qed.

(* The canary at FS:0x28 lies outside the frame, so the epilogue reads the
   value the prologue saved. *)
Lemma canary_ok:
  forall sp fs mem M, agree (fr sp) 304 mem M -> ~ overlap 64 (fs ⊕ 0x28) 8 (fr sp) 304 ->
  M Ⓠ[40 + fs] = mem Ⓠ[fs ⊕ 0x28].
Proof.
  intros sp fs mem M AG NO.
  rewrite <- (getmem_mod_l 64 LittleE 8 M (40 + fs)), N.add_comm.
  apply getmem_frame_mem. intros a' A. rewrite <- !(getmem_1 64 LittleE).
  symmetry. apply AG. intro W. apply NO.
  exists (msub 64 a' (fs ⊕ 0x28)), (msub 64 a' (fr sp)).
  split. exact A. split. exact W. rewrite !add_msub. reflexivity.
Qed.

(* ---- frame arithmetic ---- *)

Lemma frame_disj: forall sp x y n m, x <= 304 -> y <= 304 -> n <= 304 -> m <= 304 ->
  (y + n <= x \/ x + m <= y) -> ~ overlap 64 (sp ⊖ x) n (sp ⊖ y) m.
Proof.
  intros sp x y n m X Y NB MB D [i [j [I [J E]]]]. unfold msub in E.
  change (2^64) with 18446744073709551616 in *.
  rewrite (N.mod_small x), (N.mod_small y) in E by lia. lia.
Qed.

Lemma slot_tbl: forall sp y c, 8 <= y <= 16 -> c < 256 -> ~ overlap 64 (sp ⊖ y) 8 (T sp + c) 1.
Proof.
  intros sp y c Y C [i [j [I [J E]]]]. unfold T, msub in E.
  change (2^64) with 18446744073709551616 in *.
  rewrite (N.mod_small y), (N.mod_small 280) in E by lia. lia.
Qed.

Lemma win_off: forall sp y, y <= 304 -> msub 64 (sp ⊖ y) (fr sp) = 304 - y.
Proof.
  intros sp y Y. unfold fr, msub. change (2^64) with 18446744073709551616.
  rewrite (N.mod_small y), (N.mod_small 304) by lia. lia.
Qed.

Lemma win_off_c: forall sp c, c < 256 -> msub 64 (T sp + c) (fr sp) = 24 + c.
Proof.
  intros sp c C. unfold T, fr, msub. change (2^64) with 18446744073709551616.
  rewrite (N.mod_small 280), (N.mod_small 304) by lia. lia.
Qed.

Lemma tbl_off_ge: forall sp c k, c < 256 -> k <= 304 -> 280 <= c + k ->
  msub 64 (T sp ⊕ c) (sp ⊖ k) = c + k - 280.
Proof.
  intros sp c k C K H. unfold T, msub. change (2^64) with 18446744073709551616.
  rewrite (N.mod_small k), (N.mod_small 280) by lia. lia.
Qed.

Lemma tbl_off_lt: forall sp c k, c < 256 -> k <= 304 -> c + k < 280 ->
  msub 64 (T sp ⊕ c) (sp ⊖ k) = 18446744073709551616 + c + k - 280.
Proof.
  intros sp c k C K H. unfold T, msub. change (2^64) with 18446744073709551616.
  rewrite (N.mod_small k), (N.mod_small 280) by lia. lia.
Qed.

(* the canary (8 bytes at FS:0x28) is outside the frame *)
Lemma can_nov: forall sp fs b n, ~ overlap 64 (fs ⊕ 0x28) 8 (fr sp) 304 ->
  msub 64 b (fr sp) + n <= 304 -> ~ overlap 64 (40 + fs) 8 b n.
Proof.
  intros sp fs b n NO W [i [j [I [J E]]]]. apply NO.
  exists i, (msub 64 b (fr sp) + j). split. exact I. split. lia.
  assert (Q: (fr sp + (msub 64 b (fr sp) + j)) mod 2^64 = (b + j) mod 2^64).
  { rewrite N.add_assoc, <- (N.add_mod_idemp_l (fr sp + msub 64 b (fr sp))) by discriminate.
    rewrite add_msub, N.add_mod_idemp_l by discriminate. reflexivity. }
  rewrite Q, <- E, N.add_mod_idemp_l by discriminate. f_equal. lia.
Qed.

Lemma can_norm: forall (m:memory) fs, m Ⓠ[40 + fs] = m Ⓠ[fs ⊕ 0x28].
Proof. intros. rewrite <- getmem_mod_l, N.add_comm. reflexivity. Qed.

Lemma tbl_rd: forall (M:memory) sp d, M Ⓑ[sp ⊖ 280 + d] = M Ⓑ[T sp ⊕ d].
Proof. intros. unfold T. rewrite getmem_mod_l. reflexivity. Qed.

(* the 16 MOVAPS stores zero the table *)
Lemma tbl_zero: forall sp M0 c, c < 256 ->
  (M0 [Ⓧ sp ⊖ 280 := 0] [Ⓧ sp ⊖ 264 := 0] [Ⓧ sp ⊖ 248 := 0] [Ⓧ sp ⊖ 232 := 0]
      [Ⓧ sp ⊖ 216 := 0] [Ⓧ sp ⊖ 200 := 0] [Ⓧ sp ⊖ 184 := 0] [Ⓧ sp ⊖ 168 := 0]
      [Ⓧ sp ⊖ 152 := 0] [Ⓧ sp ⊖ 136 := 0] [Ⓧ sp ⊖ 120 := 0] [Ⓧ sp ⊖ 104 := 0]
      [Ⓧ sp ⊖ 88 := 0] [Ⓧ sp ⊖ 72 := 0] [Ⓧ sp ⊖ 56 := 0] [Ⓧ sp ⊖ 40 := 0]) Ⓑ[T sp ⊕ c] = 0.
Proof.
  intros sp M0 c C.
  assert (Q: c < 16 \/ 16 <= c < 32 \/ 32 <= c < 48 \/ 48 <= c < 64 \/ 64 <= c < 80 \/
             80 <= c < 96 \/ 96 <= c < 112 \/ 112 <= c < 128 \/ 128 <= c < 144 \/
             144 <= c < 160 \/ 160 <= c < 176 \/ 176 <= c < 192 \/ 192 <= c < 208 \/
             208 <= c < 224 \/ 224 <= c < 240 \/ 240 <= c) by lia.
  repeat destruct Q as [Q|Q];
  repeat first
    [ rewrite byte_set0_in; [reflexivity | reflexivity | discriminate |
        first [rewrite tbl_off_ge by lia | rewrite tbl_off_lt by lia]; lia]
    | rewrite byte_set_out; [ | reflexivity | discriminate |
        first [rewrite tbl_off_ge by lia | rewrite tbl_off_lt by lia]; lia] ].
Qed.

Lemma rd_same:
  forall m M lo p k a, agree lo 304 m M -> strfree lo 304 m p ->
  (forall i, i < k -> m Ⓑ[p ⊕ i] <> 0) -> a mod 2^64 = (p + k) mod 2^64 ->
  M Ⓑ[a] = m Ⓑ[a].
Proof.
  intros m M lo p k a AG SF NZ A.
  rewrite <- (getmem_mod_l 64 LittleE 1 M a), <- (getmem_mod_l 64 LittleE 1 m a), A.
  symmetry. apply AG, SF, NZ.
Qed.

Lemma scanned_le: forall mem s r k k', scanned mem s r k -> k' <= k -> scanned mem s r k'.
Proof. intros mem s r k k' SC K i I. apply SC. lia. Qed.

(* One byte of the scan, at address a = s + i. *)
Lemma scan_byte:
  forall sp mem s r M L i a, agree (fr sp) 304 mem M -> strfree (fr sp) 304 mem s ->
  tbl_ok sp mem r M (L+1) -> slen mem r L -> scanned mem s r i -> a mod 2^64 = (s + i) mod 2^64 ->
  (M Ⓑ[T sp + M Ⓑ[a]] = 0 -> scanned mem s r (i+1)) /\
  (M Ⓑ[T sp + M Ⓑ[a]] <> 0 -> cspn mem s r i).
Proof.
  intros sp mem s r M L i a AG SF TB SL SC A.
  rewrite (read_str mem M (fr sp) s i a AG SF (fun j J => proj1 (SC j J)) A).
  rewrite <- (getmem_mod_l 64 LittleE 1 M (T sp + _)).
  split; intro H.
  - exact (scanned_ext sp mem s r M L i TB SL SC H).
  - exact (cspn_found sp mem s r M L i TB SL SC H).
Qed.

Lemma tbl01: forall sp mem r M L c, tbl_ok sp mem r M L -> c < 256 ->
  M Ⓑ[T sp + c] = 0 \/ M Ⓑ[T sp + c] = 1.
Proof.
  intros sp mem r M L c TB C. rewrite <- getmem_mod_l. apply (TB c C).
Qed.

(* reject has at most one byte: strchrnul's result is strcspn's *)
Lemma cspn_one:
  forall mem s r n, (mem Ⓑ[r] = 0 \/ mem Ⓑ[r ⊕ 1] = 0) ->
  (forall k, k < n -> mem Ⓑ[s ⊕ k] <> 0 /\ mem Ⓑ[s ⊕ k] <> mem Ⓑ[r]) ->
  (mem Ⓑ[s ⊕ n] = 0 \/ mem Ⓑ[s ⊕ n] = mem Ⓑ[r]) -> cspn mem s r n.
Proof.
  intros mem s r n R01 PRE END.
  assert (R0: mem Ⓑ[r ⊕ 0] = mem Ⓑ[r]) by (rewrite N.add_0_r, getmem_mod_l; reflexivity).
  assert (IN: forall x, x <> 0 -> inset mem r x -> x = mem Ⓑ[r]).
  { intros x X [j [J P]]. destruct j as [|j]. rewrite <- R0. symmetry. exact J.
    exfalso. destruct R01 as [R|R].
    - apply (P 0). lia. rewrite R0. exact R.
    - destruct (N.eq_dec (N.pos j) 1) as [E|E].
      + rewrite E in J. apply X. rewrite <- J. exact R.
      + apply (P 1). lia. exact R. }
  split.
  - intros k K. destruct (PRE k K) as [NZ NE]. split. exact NZ.
    intro H. apply NE, IN. exact NZ. exact H.
  - destruct END as [E|E]. left. exact E. right. exists 0. split. rewrite R0. symmetry. exact E.
    intros k K. lia.
Qed.

(* the same, for the unrolled scan, whose table reads print as sp-280+c *)
Lemma scan_byte':
  forall sp mem s r M L i a, agree (fr sp) 304 mem M -> strfree (fr sp) 304 mem s ->
  tbl_ok sp mem r M (L+1) -> slen mem r L -> scanned mem s r i -> a mod 2^64 = (s + i) mod 2^64 ->
  (M Ⓑ[sp ⊖ 280 + M Ⓑ[a]] = 0 -> scanned mem s r (i+1)) /\
  (M Ⓑ[sp ⊖ 280 + M Ⓑ[a]] <> 0 -> cspn mem s r i).
Proof. exact scan_byte. Qed.

(* Reading s through a memory that agrees with mem outside the frame: byte
   by byte, while the bytes read so far are nonzero. *)
Lemma rd_prefix: forall m M lo p k, agree lo 304 m M -> strfree lo 304 m p ->
  (forall i, i < k -> M Ⓑ[p ⊕ i] <> 0) -> forall i, i <= k -> M Ⓑ[p ⊕ i] = m Ⓑ[p ⊕ i].
Proof.
  intros m M lo p k AG SF NZ.
  assert (H: forall i, i <= k -> forall j, j <= i -> M Ⓑ[p ⊕ j] = m Ⓑ[p ⊕ j]).
  { induction i using N.peano_ind; intros I j J.
    - replace j with 0 by lia. symmetry. apply AG, SF. intros j' J'. lia.
    - destruct (N.eq_dec j (N.succ i)) as [E|E].
      + subst j. symmetry. apply AG, SF. intros j' J'.
        rewrite <- (IHi ltac:(lia) j' ltac:(lia)). apply NZ. lia.
      + apply IHi; lia. }
  intros i I. exact (H i I i (N.le_refl i)).
Qed.


Ltac bc_norm :=
  repeat match goal with
  | H: (_ =? _) = true |- _ => apply N.eqb_eq in H
  | H: (_ =? _) = false |- _ => apply N.eqb_neq in H
  end.

(* close a goal by a hypothesis of the same statement, matched
   syntactically ("assumption" may unfold memory reads while comparing) *)
Ltac hyp := lazymatch goal with |- ?G => match goal with H: G |- _ => exact H end end.

Ltac nov_tac :=
  first [ apply frame_disj; lia | apply slot_tbl; lia | apply noverlap_symmetry, slot_tbl; lia ].

(* a frame slot, read through the later stores *)
Ltac slot_rd :=
  repeat (rewrite getmem_noverlap by nov_tac);
  first [ hyp
        | rewrite can_norm; hyp
        | rewrite getmem_setmem by (apply N.leb_le; reflexivity);
          rewrite N.mod_small; [ first [ lazymatch goal with |- ?x = ?x => reflexivity end
                                       | rewrite can_norm; lazymatch goal with |- ?x = ?x => reflexivity end ]
                               | first [assumption | apply (getmem_bound 64 LittleE 8)]] ].

Ltac agree_chain :=
  repeat (apply agree_setwin_r; [reflexivity | discriminate | discriminate |
            first [rewrite win_off by lia | rewrite win_off_c by lia]; lia |]);
  first [hyp | apply agree_refl].

Ltac frame_tac :=
  unfold frame, saved5; psimpl;
  repeat split;
  first [ lazymatch goal with |- ?x = ?x => reflexivity end | hyp | slot_rd | agree_chain ].

(* the stack-protector check fails only if the canary changed *)
Ltac can_ref S16 CAN :=
  exfalso;
  match goal with H: getmem 64 LittleE 8 _ (msub 64 _ 16) <> _ |- _ => apply H end;
  rewrite S16, CAN; reflexivity.

Theorem strcspn_generic_correct:
  forall cp st t xs' sp mem s r fs
         (WT: welltyped_code cp) (SCN: strchrnul_contract cp)
         (ENTRY: startof t xs' = (Addr 0x1cf7c0, st))
         (MDL: models x64typctx st)
         (RDI: st R_RDI = s) (RSI: st R_RSI = r) (SP: st R_RSP = sp) (MEM: st V_MEM64 = mem)
         (FS: st R_FS_BASE = fs)
         (SFS: strfree (fr sp) 304 mem s) (SFR: strfree (fr sp) 304 mem r)
         (NOVC: ~ overlap 64 (fs ⊕ 0x28) 8 (fr sp) 304),
  satisfies_all (strcspn_with cp)
    (invs1 sp mem s r fs (st R_RBX) (st R_RBP) (st R_R12) (st R_R13) (st R_R14) (st R_R15) cp)
    (exits1 sp mem s r fs (st R_RBX) (st R_RBP) (st R_R12) (st R_R13) (st R_R14) (st R_R15) cp)
    (xs'::t).
Proof.
  intros.
  assert (SPB: sp < 2^64) by (rewrite <- SP; apply (MDL R_RSP 64); reflexivity).
  assert (SB: s < 2^64) by (rewrite <- RDI; apply (MDL R_RDI 64); reflexivity).
  assert (RB: r < 2^64) by (rewrite <- RSI; apply (MDL R_RSI 64); reflexivity).
  assert (SM: s mod 4 <= s) by (apply N.mod_le; discriminate).
  assert (SM4: s mod 4 < 4) by (apply N.mod_lt; discriminate).
  apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply strcspn_with_welltyped, WT. intro MDL1.
  set (rbx0 := st R_RBX) in *. set (rbp0 := st R_RBP) in *. set (r120 := st R_R12) in *.
  set (r130 := st R_R13) in *. set (r140 := st R_R14) in *. set (r150 := st R_R15) in *.
  assert (B: rbp0 < 2^64) by (apply (MDL R_RBP 64); reflexivity).
  clearbody rbx0 rbp0 r120 r130 r140 r150.
  clear - PRE MDL1 WT SCN SPB SB RB SM SM4 B SFS SFR NOVC. rename t1 into t. rename s1 into st. rename MDL1 into MDL.
  destruct_inv 64 PRE.

  - (* entry: the prologue, the short-reject test and zeroing the table *)
    destruct PRE as (RDI & RSI & SP & MEM & FS & RBX & RBP & R12 & R13 & R14 & R15).
    Time repeat x64_step.
    all: bc_norm.
    all: rewrite (getmem_noverlap 64 LittleE LittleE 8 8 mem (40 + fs) (sp ⊖ 8) rbp0) in *
           by (apply (can_nov sp); [exact NOVC | rewrite win_off by lia; lia]).
    all: rewrite can_norm in *.
    all: assert (AG2: agree (fr sp) 304 mem (mem [Ⓠ sp ⊖ 8 := rbp0] [Ⓠ sp ⊖ 16 := mem Ⓠ[fs ⊕ 0x28]]))
           by agree_chain.
    all: rewrite (rd_same mem _ (fr sp) r 0 r AG2 SFR) in *
           by first [intros i I; lia | rewrite N.add_0_r; reflexivity].
    all: try rewrite (rd_same mem _ (fr sp) r 1 (1 + r) AG2 SFR) in *
           by first [ intros i I; replace i with 0 by lia; rewrite N.add_0_r, getmem_mod_l; hyp
                    | f_equal; lia ].
    + (* reject = "" *)
      split. reflexivity. split. left. hyp. split. hyp. split. reflexivity. frame_tac.
    + (* reject has one byte *)
      split. reflexivity. split. right. hyp. split. hyp. split. reflexivity. frame_tac.
    + (* the table is zero *)
      exists 0. split. rewrite N.add_0_r, N.mod_small by exact RB. reflexivity.
      split. reflexivity. split. hyp. split. intros i I. lia.
      split. apply tbl_init. intros c C. apply tbl_zero. exact C.
      split. reflexivity. frame_tac.

  - (* entering reject[j]; after the NUL, the unrolled scan of s[0..3] *)
    unfold frame, saved5 in PRE.
    destruct PRE as (j & RSI & RDX & RDI & NZ & TB & SP & RBP & FS & SL8 & SL16 & AG & RBX & R12 & R13 & R14 & R15).
    assert (RC: st V_MEM64 Ⓑ[r + j] = mem Ⓑ[r ⊕ j]).
    { rewrite getmem_mod_l. exact (rd_same mem _ (fr sp) r j (r + j) AG SFR NZ eq_refl). }
    Time repeat x64_step.
    all: bc_norm.
    all: rewrite RC in *.
    all: set (c := mem Ⓑ[r ⊕ j]) in *.
    all: assert (CB: c < 256) by apply (getmem_bound 64 LittleE 1).
    all: set (M := st V_MEM64 [Ⓑ T sp + c := 1]) in *.
    all: assert (AGM: agree (fr sp) 304 mem M) by (unfold M; agree_chain).
    all: assert (TB1: tbl_ok sp mem r M (j+1)) by exact (tbl_upd1 sp mem r (st V_MEM64) j c TB eq_refl CB).
    all: assert (S8M: M Ⓠ[sp ⊖ 8] = rbp0) by (unfold M; slot_rd).
    all: assert (S16M: M Ⓠ[sp ⊖ 16] = mem Ⓠ[fs ⊕ 0x28]) by (unfold M; slot_rd).
    all: assert (CANM: M Ⓠ[40 + fs] = mem Ⓠ[fs ⊕ 0x28]) by exact (canary_ok sp fs mem M AGM NOVC).
    all: try (can_ref S16M CANM).
    (* the loop *)
    all: lazymatch type of BC with
         | _ <> 0 =>
           exists (j+1); split; [f_equal; lia|];
           split; [reflexivity|]; split; [hyp|];
           split; [ intros i I; destruct (N.lt_ge_cases i j) as [IJ|IJ];
                    [apply NZ, IJ | replace i with j by lia; exact BC] |];
           split; [exact TB1|]; split; [hyp|];
           unfold M; frame_tac
         | _ => idtac end.
    (* reject ends: the scan *)
    all: assert (SL: slen mem r j) by (split; [exact NZ | exact BC]).
    all: pose proof (scan_byte' sp mem s r M j 0 s AGM SFS TB1 SL ltac:(intros i I; lia)
                       ltac:(rewrite N.add_0_r; reflexivity)) as P0.
    all: try pose proof (scan_byte' sp mem s r M j 1 (1 + s) AGM SFS TB1 SL (proj1 P0 BC0)
                           ltac:(f_equal; lia)) as P1.
    all: try pose proof (scan_byte' sp mem s r M j 2 (2 + s) AGM SFS TB1 SL (proj1 P1 BC1)
                           ltac:(f_equal; lia)) as P2.
    all: try pose proof (scan_byte' sp mem s r M j 3 (3 + s) AGM SFS TB1 SL (proj1 P2 BC2)
                           ltac:(f_equal; lia)) as P3.
    (* into the aligned loop *)
    all: try (lazymatch goal with |- exists _ _, _ =>
      pose proof (proj1 P3 BC3) as SC4;
      exists 0, j; split;
        [rewrite land_m4 by exact SB; rewrite N.mul_0_r, N.add_0_r, (N.mod_small (s - s mod 4)) by lia; reflexivity|];
      split; [reflexivity|]; split; [reflexivity|]; split; [exact SL|]; split; [exact TB1|];
      split; [apply (scanned_le mem s r (3+1)); [exact SC4 | lia]|];
      split; [hyp|]; unfold M; frame_tac end).
    all: split; [ first [ apply (proj2 P0); hyp | apply (proj2 P1); hyp
                        | apply (proj2 P2); hyp | apply (proj2 P3); hyp ] |].
    all: split; [reflexivity|]; split; [exact S8M|]; split; [unfold saved5; psimpl; repeat split; hyp | exact AGM].

  - (* the aligned scan, four bytes per iteration *)
    unfold frame, saved5 in PRE.
    destruct PRE as (k & L & RAX & RDX & RDI & SL & TB & SC & SP & RBP & FS & SL8 & SL16 & AG & RBX & R12 & R13 & R14 & R15).
    pose proof (canary_ok sp fs mem _ AG NOVC) as CANM.
    Time repeat x64_step.
    all: bc_norm.
    all: try (can_ref SL16 CANM).
    all: destruct (tbl01 sp mem r (st V_MEM64) (L+1) (st V_MEM64 Ⓑ[4 + (s - s mod 4) + 4 * k]) TB
                     (getmem_bound 64 LittleE 1 _ _)) as [E4|E4]; rewrite E4 in *.
    all: destruct (tbl01 sp mem r (st V_MEM64) (L+1) (st V_MEM64 Ⓑ[5 + (s - s mod 4) + 4 * k]) TB
                     (getmem_bound 64 LittleE 1 _ _)) as [E5|E5]; rewrite E5 in *.
    all: destruct (tbl01 sp mem r (st V_MEM64) (L+1) (st V_MEM64 Ⓑ[6 + (s - s mod 4) + 4 * k]) TB
                     (getmem_bound 64 LittleE 1 _ _)) as [E6|E6]; rewrite E6 in *.
    all: destruct (tbl01 sp mem r (st V_MEM64) (L+1) (st V_MEM64 Ⓑ[7 + (s - s mod 4) + 4 * k]) TB
                     (getmem_bound 64 LittleE 1 _ _)) as [E7|E7]; rewrite E7 in *.
    all: try (exfalso; match goal with
              | H: N.lor _ _ = 0 |- _ => clear - H; cbv in H; discriminate H
              | H: N.lor _ _ <> 0 |- _ => clear - H; apply H; reflexivity end).
    all: set (K := 4 * k + 4 - s mod 4) in *.
    all: pose proof (scan_byte sp mem s r (st V_MEM64) L K (4 + (s - s mod 4) + 4 * k) AG SFS TB SL SC
                       ltac:(f_equal; unfold K; lia)) as P4.
    all: try pose proof (scan_byte sp mem s r (st V_MEM64) L (K+1) (5 + (s - s mod 4) + 4 * k) AG SFS TB SL
                           (proj1 P4 E4) ltac:(f_equal; unfold K; lia)) as P5.
    all: try pose proof (scan_byte sp mem s r (st V_MEM64) L (K+1+1) (6 + (s - s mod 4) + 4 * k) AG SFS TB SL
                           (proj1 P5 E5) ltac:(f_equal; unfold K; lia)) as P6.
    all: try pose proof (scan_byte sp mem s r (st V_MEM64) L (K+1+1+1) (7 + (s - s mod 4) + 4 * k) AG SFS TB SL
                           (proj1 P6 E6) ltac:(f_equal; unfold K; lia)) as P7.
    (* next iteration *)
    all: try (lazymatch goal with |- exists _ _, _ =>
      exists (k+1), L; split; [f_equal; lia|];
      split; [reflexivity|]; split; [hyp|]; split; [exact SL|]; split; [exact TB|];
      split; [apply (scanned_le mem s r (K+1+1+1+1)); [exact (proj1 P7 E7) | unfold K; lia]|];
      split; [hyp|]; frame_tac end).
    all: split; [ match goal with |- cspn _ _ _ ?X =>
                    first [ replace X with (K mod 2^64) by
                              (unfold msub; change (2^64) with 18446744073709551616 in *; unfold K; clear - SB SM SM4; lia);
                            apply cspn_mod, (proj2 P4); rewrite E4; discriminate
                          | replace X with ((K+1) mod 2^64) by
                              (unfold msub; change (2^64) with 18446744073709551616 in *; unfold K; clear - SB SM SM4; lia);
                            apply cspn_mod, (proj2 P5); rewrite E5; discriminate
                          | replace X with ((K+1+1) mod 2^64) by
                              (unfold msub; change (2^64) with 18446744073709551616 in *; unfold K; clear - SB SM SM4; lia);
                            apply cspn_mod, (proj2 P6); rewrite E6; discriminate
                          | replace X with ((K+1+1+1) mod 2^64) by
                              (unfold msub; change (2^64) with 18446744073709551616 in *; unfold K; clear - SB SM SM4; lia);
                            apply cspn_mod, (proj2 P7); rewrite E7; discriminate ] end |].
    all: split; [reflexivity|]; split; [hyp|]; split; [unfold saved5; psimpl; repeat split; hyp | hyp].

  - (* reject has at most one byte: strchrnul *)
    unfold frame, saved5 in PRE.
    destruct PRE as (RAX & R01 & RDI & SP & RBP & FS & SL8 & SL16 & AG & RBX & R12 & R13 & R14 & R15).
    repeat x64_step.
    set (s1 := update _ _ _).
    eapply models_after_steps. eassumption. apply strcspn_with_welltyped, WT. intro MDL1.
    eapply (perform_call 0). reflexivity.
    intros. eapply SCN with (fs := fs); try (eassumption || reflexivity).
      unfold saved. repeat split; reflexivity.
      unfold s1. cbn [update iseq vareq]. psimpl. reflexivity.
    reflexivity.
    intros. unfold s1 in PRE. psimpl in PRE.
    destruct_inv 64 PRE.
    destruct PRE as (n & PN & EN & RAXc & RSPc & MEMc & FSc & SVc).
    destruct SVc as (RBXc & RBPc & R12c & R13c & R14c & R15c).
    assert (MDL': models x64typctx s')
      by (eapply preservation_exec_prog; try eassumption; apply strcspn_with_welltyped, WT).
    set (t' := t2++t0++_::t) in *. clearbody s1 t'.
    rewrite RBX in RBXc. rewrite R12 in R12c. rewrite R13 in R13c. rewrite R14 in R14c. rewrite R15 in R15c.
    set (M1 := st V_MEM64 [Ⓠ sp ⊖ 288 := s] [Ⓠ sp ⊖ 304 := 1898887]) in *.
    assert (AG1: agree (fr sp) 304 mem M1) by (unfold M1; agree_chain).
    assert (RP: forall i, i <= n -> M1 Ⓑ[s ⊕ i] = mem Ⓑ[s ⊕ i])
      by (apply (rd_prefix mem M1 (fr sp) s n AG1 SFS); intros i I; apply (PN i I)).
    assert (CE: (scast 8 32 ((mem Ⓑ[r] >> 0) mod 2^8) mod 2^32) mod 2^8 = mem Ⓑ[r]).
    { rewrite mp2_mod_mod_min. change (N.min 32 8) with 8. rewrite scast_low by discriminate.
      rewrite N.shiftr_0_r, N.mod_mod by discriminate. apply N.mod_small, (getmem_bound 64 LittleE 1). }
    assert (CSP: cspn mem s r n).
    { apply cspn_one. exact R01.
      - intros k K. rewrite <- (RP k ltac:(lia)), <- CE. apply PN, K.
      - rewrite <- (RP n ltac:(lia)), <- CE. exact EN. }
    assert (S8: M1 Ⓠ[sp ⊖ 8] = rbp0) by (unfold M1; slot_rd).
    assert (S16: M1 Ⓠ[sp ⊖ 16] = mem Ⓠ[fs ⊕ 0x28]) by (unfold M1; slot_rd).
    assert (CAN: M1 Ⓠ[40 + fs] = mem Ⓠ[fs ⊕ 0x28]) by exact (canary_ok sp fs mem M1 AG1 NOVC).
    assert (SPILL: M1 Ⓠ[sp ⊖ 288] = s) by (unfold M1; slot_rd).
    clearbody M1.
    clear - FSc RAXc RSPc MEMc RBXc RBPc R12c R13c R14c R15c MDL' CSP S8 S16 CAN SPILL AG1 SPB SB.
    rename s' into st. rename MDL' into MDL. rename t' into t.
    repeat x64_step.
    all: bc_norm.
    all: try rewrite FSc in *.
    all: try (can_ref S16 CAN).
    match goal with |- cspn _ _ _ ?X /\ _ =>
      replace X with (n mod 2^64) by
        (rewrite ?SPILL;
         first [ rewrite msub_add_s by exact SB; reflexivity
               | rewrite <- (msub_dec n s SB); f_equal; rewrite N.add_comm; reflexivity
               | unfold msub; change (2^64) with 18446744073709551616 in *; clear - SB; lia ]) end.
    split. apply cspn_mod, CSP.
    split. reflexivity. split. hyp. split. unfold saved5; psimpl; repeat split; hyp. hyp.
Time Qed.
