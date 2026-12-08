(* strspn -- length of the initial segment of a string made of accepted bytes

   SEMANTICS
   ---------
   strspn(s, accept) returns the number of leading bytes of s that occur in
   accept.  In glibc 2.44 the strspn IFUNC selects the generic C
   implementation (string/strspn.c) on x86-64 CPUs without SSE4.2.  If
   accept is empty it returns 0; if accept has one byte a it counts the run
   of a's at the start of s.  Otherwise it zeroes a 256-byte table on the
   stack, sets table[c] = 1 for every byte c of accept (the NUL stays 0),
   tests s[0..3] one at a time, and then tests four bytes per iteration
   from s & -4 until table[s[i]] is 0.  The function keeps a frame pointer
   and a stack-protector canary.

   SPECIFICATION (man 3 strspn, Linux man-pages 5.10, Ubuntu 22.04)
   -----------------------------------------------------------------

     size_t strspn(const char *s, const char *accept);

     The strspn() function calculates the length (in bytes) of the initial
     segment of s which consists entirely of bytes in accept.

     The strspn() function returns the number of bytes in the initial segment
     of s which consist only of bytes from accept.

   REPAIR NOTES (glibc 2.35 -> 2.44)
   ---------------------------------
   Ported from ../claude/amd64_strspn_sse2_proof.v (the glibc 2.35 proof of strspn_sse2_amd64)
   by repair/port_proof.py.  Unchanged instructions: 3 of 51.
   Mechanical change (addresses only): the code addresses in the invariant,
   exit and table matches and the entry point were moved to the 2.44 lift:
     0x1c4780 -> 0x1cfa40
   Not mapped automatically (changed code): 1853340, 1853360, 1853369, 1853380, 1853391, 1853428, 1853435, 1853443, 1853451, 1853478
   Hand changes: full rewrite.  2.44 replaces __strspn_sse2 with the
     generic C strspn, so only the specification (spn) and the overall
     table design carry over.  The proof follows
     amd64_strcspn_generic_proof.v.
     * frame: PUSH RBP; MOV RBP,RSP; SUB RSP,0x110.  The canary from
       FS:[0x28] is at sp-16 and the table at sp-280, which is also the
       bottom of the frame.  The window is 280 bytes (2.35: 256), so SFS
       and SFR take 280, and the new precondition NOVC puts the canary
       outside the frame.
     * empty accept: returns 0 (spn_empty).  One-byte accept: an inline
       loop at 0x1cfbf0 counts the run of accept[0] (new invariant, and the
       lemma spn_one).
     * table entries are 0 or 1 and the NUL is not entered (2.35: table[c]
       = c).  tbl_ok is restated, tbl_iff excludes c = 0, and scan_byte
       returns accd (i+1) or spn i.
     * invariants: 0x1cfae0 (entering accept[j], already in AL), 0x1cfb80
       (the aligned scan from s & -4, after s[0..3]) and 0x1cfbf0.  The
       aligned loop combines four table entries with AND; destructing each
       entry as 0 or 1 refutes the impossible branches.
     * the stack-protector exit (JNZ to 0x1cfc00) is refuted by
       canary_ok/can_ref.
     * the Post at the RET also states RBP = rbp and saved5 (RBX, R12-R15),
       because 2.44 pushes and restores RBP.
     * BUILD: Qed takes about 430 s; the file needs about 10 GB.

   PROVENANCE
   ----------
   Binary:  /usr/lib/x86_64-linux-gnu/libc.so.6, glibc 2.44-1ubuntu2 (Ubuntu 26.10)
            sha256 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
            symbol FUN_001cfa40 at Ghidra address 0x1cfa40 (image base 0x100000)
   Lifter:  Ghidra 12.1 (headless, PyGhidra) with the x86 SLEIGH patch in
            lifter/sleigh, + the pcode2coq copy in lifter/pcode2coq (l35 IL style,
            which reproduces the IL of the 2.35 lifts), driven by lifter/lift.ps1;
            see strspn_generic_amd64.v (global addresses).
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = s, RSI = accept, RSP = sp, FS_BASE = fs; m = memory on
            entry.  Neither string (up to and including its NUL) lies in
            the 280 bytes below sp, the frame (saved RBP, canary and table),
            and the canary at FS:0x28 lies outside the frame.
   Output:  At the RET, RAX = n with spn m s accept n (amd64_cstring.v): the
            first n bytes of s are nonzero bytes of accept and byte n is
            not.  RSP = sp; RBP, RBX and R12-R15 have their entry values.
            Memory agrees with m outside [sp-280, sp).
 *)

Require Import Picinae_amd64.
Require Import strspn_generic_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Require Import amd64_common.
Require Import amd64_cstring.
Import ListNotations.
Open Scope N.

Theorem strspn_generic_nwc: forall s2 s1, strspn_generic_amd64 s1 = strspn_generic_amd64 s2.
Proof. reflexivity. Qed.

Theorem strspn_generic_welltyped: welltyped_prog x64typctx strspn_generic_amd64.
Proof. Picinae_typecheck. Qed.

(* 2.44 sets up a frame pointer, so RBP is assigned (and restored by LEAVE). *)
Theorem strspn_generic_preserves_callee_saved:
  forall v, In v [R_RBX; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates strspn_generic_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* The frame: saved RBP at sp-8, the stack-protector canary at sp-16 and the
   256-byte table at sp-0x118 = RBP-0x110, which is also the bottom of the
   frame (RSP after the prologue). *)
Definition fr (sp:N) := sp ⊖ 280.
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
    agree (fr sp) 280 mem (st V_MEM64) /\ saved5 st.

  (* Bytes accept[0..L) are nonzero. *)
  Definition nz (L:N) := forall i, i < L -> mem Ⓑ[r ⊕ i] <> 0.

  (* After accept[0..L) are entered: entry c is 0 or 1, and 1 exactly when c
     occurs among them. *)
  Definition tbl_ok (M:memory) (L:N) :=
    forall c, c < 256 ->
      (M Ⓑ[T sp ⊕ c] = 0 \/ M Ⓑ[T sp ⊕ c] = 1) /\
      (M Ⓑ[T sp ⊕ c] = 1 <-> exists i, i < L /\ mem Ⓑ[r ⊕ i] = c).

  (* Bytes s[0..k) are nonzero and accepted. *)
  Definition accd (k:N) := forall i, i < k -> mem Ⓑ[s ⊕ i] <> 0 /\ inset mem r (mem Ⓑ[s ⊕ i]).

  Definition invs X (Inv Post: inv_type X) (NoInv:X) (st:store) (x:addr) : X :=
    match x with
    | 0x1cfa40 => Inv 0 (st R_RDI = s /\ st R_RSI = r /\ st R_RSP = sp /\ st V_MEM64 = mem /\
                         st R_FS_BASE = fs /\ saved st)
    (* entering accept[j] (nonzero, already loaded into AL) into the table *)
    | 0x1cfae0 => Inv 0 (exists j, st R_RSI = r ⊕ j /\ st R_RAX = mem Ⓑ[r ⊕ j] /\ st R_RDX = T sp /\
                         st R_RDI = s /\ nz (j+1) /\ tbl_ok (st V_MEM64) j /\ st R_RSP = sp ⊖ 280 /\ frame st)
    (* the aligned scan: bytes s[0 .. 4k+4-(s mod 4)) are accepted *)
    | 0x1cfb80 => Inv 0 (exists k L, st R_RAX = (s - s mod 4) ⊕ 4*k /\ st R_RDX = T sp /\ st R_RDI = s /\
                         slen mem r L /\ tbl_ok (st V_MEM64) L /\ accd (4*k + 4 - s mod 4) /\
                         st R_RSP = sp ⊖ 280 /\ frame st)
    (* accept has one byte a: bytes s[0..i] all equal a *)
    | 0x1cfbf0 => Inv 0 (exists i, st R_RDX = s ⊕ i /\ st R_RAX = mem Ⓑ[r] /\ mem Ⓑ[r] <> 0 /\
                         mem Ⓑ[r ⊕ 1] = 0 /\ (forall k, k <= i -> mem Ⓑ[s ⊕ k] = mem Ⓑ[r]) /\
                         st R_RDI = s /\ st R_RSP = sp ⊖ 280 /\ frame st)
    | 0x1cfbd2 => Post 0 (spn mem s r (st R_RAX) /\ st R_RSP = sp /\ st R_RBP = rbp /\ saved5 st /\
                          agree (fr sp) 280 mem (st V_MEM64))
    | _ => NoInv
    end.

  Definition exits := make_exits 0 strspn_generic_amd64 invs.
  Definition invs0 := make_invs 0 strspn_generic_amd64 invs.
End Invariants.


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

(* Reading accept (or s) through the current memory gives the original
   bytes up to and including the first NUL. *)
Lemma read_str:
  forall m mem lo p k a, agree lo 280 m mem -> strfree lo 280 m p ->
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
  forall sp fs mem M, agree (fr sp) 280 mem M -> ~ overlap 64 (fs ⊕ 0x28) 8 (fr sp) 280 ->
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

Lemma frame_disj: forall sp x y n m, x <= 280 -> y <= 280 -> n <= 280 -> m <= 280 ->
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

Lemma win_off: forall sp y, y <= 280 -> msub 64 (sp ⊖ y) (fr sp) = 280 - y.
Proof.
  intros sp y Y. unfold fr, msub. change (2^64) with 18446744073709551616.
  rewrite (N.mod_small y), (N.mod_small 280) by lia. lia.
Qed.

Lemma win_off_c: forall sp c, c < 256 -> msub 64 (T sp + c) (fr sp) = c.
Proof.
  intros sp c C. change (T sp) with (fr sp). rewrite msub_add_s.
  apply N.mod_small. change (2^64) with 18446744073709551616. lia.
  unfold fr, msub. apply N.mod_lt. discriminate.
Qed.

Lemma tbl_off_ge: forall sp c k, c < 256 -> k <= 280 -> 280 <= c + k ->
  msub 64 (T sp ⊕ c) (sp ⊖ k) = c + k - 280.
Proof.
  intros sp c k C K H. unfold T, msub. change (2^64) with 18446744073709551616.
  rewrite (N.mod_small k), (N.mod_small 280) by lia. lia.
Qed.

Lemma tbl_off_lt: forall sp c k, c < 256 -> k <= 280 -> c + k < 280 ->
  msub 64 (T sp ⊕ c) (sp ⊖ k) = 18446744073709551616 + c + k - 280.
Proof.
  intros sp c k C K H. unfold T, msub. change (2^64) with 18446744073709551616.
  rewrite (N.mod_small k), (N.mod_small 280) by lia. lia.
Qed.

(* the canary (8 bytes at FS:0x28) is outside the frame *)
Lemma can_nov: forall sp fs b n, ~ overlap 64 (fs ⊕ 0x28) 8 (fr sp) 280 ->
  msub 64 b (fr sp) + n <= 280 -> ~ overlap 64 (40 + fs) 8 b n.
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
  forall m M lo p k a, agree lo 280 m M -> strfree lo 280 m p ->
  (forall i, i < k -> m Ⓑ[p ⊕ i] <> 0) -> a mod 2^64 = (p + k) mod 2^64 ->
  M Ⓑ[a] = m Ⓑ[a].
Proof.
  intros m M lo p k a AG SF NZ A.
  rewrite <- (getmem_mod_l 64 LittleE 1 M a), <- (getmem_mod_l 64 LittleE 1 m a), A.
  symmetry. apply AG, SF, NZ.
Qed.



(* With accept entered (NUL excluded), the table marks exactly the accepted
   bytes. *)
Lemma tbl_iff:
  forall mem r L c, slen mem r L -> c <> 0 ->
  ((exists i, i < L /\ mem Ⓑ[r ⊕ i] = c) <-> inset mem r c).
Proof.
  intros mem r L c [PRE END] C. split.
  - intros [i [I H]]. exists i. split. exact H. intros k K. apply PRE. lia.
  - intros [j [H P]]. exists j. split; [|exact H]. destruct (N.lt_ge_cases j L) as [J|J]. exact J.
    destruct (N.eq_dec j L) as [E|E]. subst j. congruence.
    exfalso. apply (P L). lia. exact END.
Qed.

Lemma tbl_nz:
  forall sp mem r M L c, tbl_ok sp mem r M L -> nz mem r L -> c < 256 ->
  M Ⓑ[T sp ⊕ c] <> 0 -> c <> 0.
Proof.
  intros sp mem r M L c TB NZ C H. destruct (TB c C) as [[Z|Z] [EQ _]]. contradiction.
  destruct (EQ Z) as [i [I E]]. rewrite <- E. apply NZ, I.
Qed.

Lemma spn_mod: forall m s r n, spn m s r n -> spn m s r (n mod 2^64).
Proof.
  intros m s r n [P E]. pose proof (N.mod_le n (2^64) ltac:(discriminate)). split.
  - intros k K. apply P. lia.
  - rewrite N.add_mod_idemp_r by discriminate. exact E.
Qed.

Lemma accd_le: forall mem s r k k', accd mem s r k -> k' <= k -> accd mem s r k'.
Proof. intros mem s r k k' SC K i I. apply SC. lia. Qed.

(* One byte of the scan, at address a = s + i. *)
Lemma scan_byte:
  forall sp mem s r M L i a, agree (fr sp) 280 mem M -> strfree (fr sp) 280 mem s ->
  tbl_ok sp mem r M L -> slen mem r L -> accd mem s r i -> a mod 2^64 = (s + i) mod 2^64 ->
  (M Ⓑ[T sp + M Ⓑ[a]] <> 0 -> accd mem s r (i+1)) /\
  (M Ⓑ[T sp + M Ⓑ[a]] = 0 -> spn mem s r i).
Proof.
  intros sp mem s r M L i a AG SF TB SL SC A.
  rewrite (read_str mem M (fr sp) s i a AG SF (fun j J => proj1 (SC j J)) A).
  rewrite <- (getmem_mod_l 64 LittleE 1 M (T sp + _)).
  set (c := mem Ⓑ[s ⊕ i]). assert (C: c < 256) by apply (getmem_bound 64 LittleE 1).
  destruct (TB c C) as [Z01 EQ].
  split; intro H.
  - intros j J. destruct (N.lt_ge_cases j i) as [JI|JI]. apply SC, JI.
    replace j with i by lia. fold c.
    assert (C1: M Ⓑ[T sp ⊕ c] = 1) by (destruct Z01; [contradiction | assumption]).
    destruct (proj1 EQ C1) as [i' [I' E]].
    assert (C0: c <> 0) by (rewrite <- E; apply (proj1 SL), I').
    split. exact C0. apply (tbl_iff mem r L c SL C0). exists i'. split; assumption.
  - split. exact SC. fold c. intros [C0 IN].
    apply (tbl_iff mem r L c SL C0), EQ in IN. congruence.
Qed.

Lemma tbl01: forall sp mem r M L c, tbl_ok sp mem r M L -> c < 256 ->
  M Ⓑ[T sp + c] = 0 \/ M Ⓑ[T sp + c] = 1.
Proof.
  intros sp mem r M L c TB C. rewrite <- getmem_mod_l. apply (TB c C).
Qed.

(* accept is empty *)
Lemma spn_empty: forall mem s r, mem Ⓑ[r] = 0 -> spn mem s r 0.
Proof.
  intros mem s r R. split. intros k K. lia.
  intros [NZ [j [J P]]]. destruct j as [|j].
  - apply NZ. rewrite <- J, N.add_0_r, getmem_mod_l. exact R.
  - apply (P 0). lia. rewrite N.add_0_r, getmem_mod_l. exact R.
Qed.

(* accept has one byte a *)
Lemma spn_one:
  forall mem s r n, mem Ⓑ[r] <> 0 -> mem Ⓑ[r ⊕ 1] = 0 ->
  (forall k, k < n -> mem Ⓑ[s ⊕ k] = mem Ⓑ[r]) -> mem Ⓑ[s ⊕ n] <> mem Ⓑ[r] -> spn mem s r n.
Proof.
  intros mem s r n R0 R1 PRE END.
  assert (RR: mem Ⓑ[r ⊕ 0] = mem Ⓑ[r]) by (rewrite N.add_0_r, getmem_mod_l; reflexivity).
  split.
  - intros k K. rewrite (PRE k K). split. exact R0. exists 0. split. exact RR. intros i I. lia.
  - intros [NZ [j [J P]]]. destruct j as [|j].
    + apply END. rewrite <- J, RR. reflexivity.
    + destruct (N.eq_dec (N.pos j) 1) as [E|E].
      * apply NZ. rewrite <- J, E. exact R1.
      * apply (P 1). lia. exact R1.
Qed.

(* the same, for the unrolled scan, whose table reads print as sp-280+c *)
Lemma scan_byte':
  forall sp mem s r M L i a, agree (fr sp) 280 mem M -> strfree (fr sp) 280 mem s ->
  tbl_ok sp mem r M L -> slen mem r L -> accd mem s r i -> a mod 2^64 = (s + i) mod 2^64 ->
  (M Ⓑ[sp ⊖ 280 + M Ⓑ[a]] <> 0 -> accd mem s r (i+1)) /\
  (M Ⓑ[sp ⊖ 280 + M Ⓑ[a]] = 0 -> spn mem s r i).
Proof. exact scan_byte. Qed.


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

(* the rest of the postcondition after LEAVE *)
Ltac post_rest :=
  split; [reflexivity|];
  split; [first [reflexivity | hyp | slot_rd]|];
  split; [unfold saved5; psimpl; repeat split; hyp | first [hyp | agree_chain]].

Theorem strspn_generic_correct:
  forall st t xs' sp mem s r fs
         (ENTRY: startof t xs' = (Addr 0x1cfa40, st))
         (MDL: models x64typctx st)
         (RDI: st R_RDI = s) (RSI: st R_RSI = r) (SP: st R_RSP = sp) (MEM: st V_MEM64 = mem)
         (FS: st R_FS_BASE = fs)
         (SFS: strfree (fr sp) 280 mem s) (SFR: strfree (fr sp) 280 mem r)
         (NOVC: ~ overlap 64 (fs ⊕ 0x28) 8 (fr sp) 280),
  satisfies_all strspn_generic_amd64
    (invs0 sp mem s r fs (st R_RBX) (st R_RBP) (st R_R12) (st R_R13) (st R_R14) (st R_R15))
    (exits sp mem s r fs (st R_RBX) (st R_RBP) (st R_R12) (st R_R13) (st R_R14) (st R_R15))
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
  eapply models_at_invariant; try eassumption. apply strspn_generic_welltyped. intro MDL1.
  set (rbx0 := st R_RBX) in *. set (rbp0 := st R_RBP) in *. set (r120 := st R_R12) in *.
  set (r130 := st R_R13) in *. set (r140 := st R_R14) in *. set (r150 := st R_R15) in *.
  assert (B: rbp0 < 2^64) by (apply (MDL R_RBP 64); reflexivity).
  clearbody rbx0 rbp0 r120 r130 r140 r150.
  clear - PRE MDL1 SPB SB RB SM SM4 B SFS SFR NOVC. rename t1 into t. rename s1 into st. rename MDL1 into MDL.
  destruct_inv 64 PRE.

  - (* entry: the prologue, the short-accept tests and zeroing the table *)
    destruct PRE as (RDI & RSI & SP & MEM & FS & RBX & RBP & R12 & R13 & R14 & R15).
    Time repeat x64_step.
    all: bc_norm.
    all: rewrite (getmem_noverlap 64 LittleE LittleE 8 8 mem (40 + fs) (sp ⊖ 8) rbp0) in *
           by (apply (can_nov sp); [exact NOVC | rewrite win_off by lia; lia]).
    all: try rewrite (getmem_noverlap 64 LittleE LittleE 8 8 (mem [Ⓠ sp ⊖ 8 := rbp0]) (40 + fs) (sp ⊖ 16)) in *
           by (apply (can_nov sp); [exact NOVC | rewrite win_off by lia; lia]).
    all: try rewrite (getmem_noverlap 64 LittleE LittleE 8 8 mem (40 + fs) (sp ⊖ 8) rbp0) in *
           by (apply (can_nov sp); [exact NOVC | rewrite win_off by lia; lia]).
    all: try (exfalso; match goal with H: ?x <> ?x |- _ => apply H; reflexivity end).
    all: rewrite can_norm in *.
    all: assert (AG2: agree (fr sp) 280 mem (mem [Ⓠ sp ⊖ 8 := rbp0] [Ⓠ sp ⊖ 16 := mem Ⓠ[fs ⊕ 0x28]]))
           by agree_chain.
    all: rewrite (rd_same mem _ (fr sp) r 0 r AG2 SFR) in *
           by first [intros i I; lia | rewrite N.add_0_r; reflexivity].
    all: try rewrite (rd_same mem _ (fr sp) r 1 (1 + r) AG2 SFR) in *
           by first [ intros i I; replace i with 0 by lia; rewrite N.add_0_r, getmem_mod_l; hyp
                    | f_equal; lia ].
    all: try rewrite (rd_same mem _ (fr sp) s 0 s AG2 SFS) in *
           by first [intros i I; lia | rewrite N.add_0_r; reflexivity].
    all: try assert (R1: mem Ⓑ[r ⊕ 1] = 0) by (rewrite getmem_mod_l, N.add_comm; hyp).
    + (* accept = "" *)
      split. apply spn_empty. hyp. post_rest.
    + (* accept = a, s[0] = a *)
      exists 0. split. rewrite N.add_0_r, N.mod_small by exact SB. reflexivity.
      split. reflexivity. split. hyp. split. hyp.
      split. intros k K. replace k with 0 by lia. rewrite N.add_0_r, getmem_mod_l. symmetry. hyp.
      split. reflexivity. split. reflexivity. frame_tac.
    + (* accept = a, s[0] <> a *)
      split. apply spn_one. hyp. exact R1. intros k K. lia.
      rewrite N.add_0_r, getmem_mod_l. intro H. symmetry in H. contradiction.
      post_rest.
    + (* the table is zero *)
      exists 0. split. rewrite N.add_0_r, N.mod_small by exact RB. reflexivity.
      split. rewrite N.add_0_r, getmem_mod_l. reflexivity.
      split. reflexivity. split. hyp.
      split. intros i I. replace i with 0 by lia. rewrite N.add_0_r, getmem_mod_l. hyp.
      split. apply tbl_init. intros c C. apply tbl_zero. exact C.
      split. reflexivity. frame_tac.

  - (* entering accept[j]; after the NUL, the unrolled scan of s[0..3] *)
    unfold frame, saved5 in PRE.
    destruct PRE as (j & RSI & RAX & RDX & RDI & NZ & TB & SP & RBP & FS & SL8 & SL16 & AG & RBX & R12 & R13 & R14 & R15).
    Time repeat x64_step.
    all: bc_norm.
    all: set (c := mem Ⓑ[r + j]) in *.
    all: assert (RC: mem Ⓑ[r ⊕ j] = c) by (unfold c; apply getmem_mod_l).
    all: assert (CB: c < 256) by apply (getmem_bound 64 LittleE 1).
    all: set (M := st V_MEM64 [Ⓑ T sp + c := 1]) in *.
    all: assert (AGM: agree (fr sp) 280 mem M) by (unfold M; agree_chain).
    all: assert (TB1: tbl_ok sp mem r M (j+1)) by exact (tbl_upd1 sp mem r (st V_MEM64) j c TB RC CB).
    all: assert (S8M: M Ⓠ[sp ⊖ 8] = rbp0) by (unfold M; slot_rd).
    all: assert (S16M: M Ⓠ[sp ⊖ 16] = mem Ⓠ[fs ⊕ 0x28]) by (unfold M; slot_rd).
    all: assert (CANM: M Ⓠ[40 + fs] = mem Ⓠ[fs ⊕ 0x28]) by exact (canary_ok sp fs mem M AGM NOVC).
    all: try (can_ref S16M CANM).
    all: assert (RN: M Ⓑ[1 + r + j] = mem Ⓑ[1 + r + j])
           by exact (rd_same mem M (fr sp) r (j+1) (1 + r + j) AGM SFR NZ ltac:(f_equal; lia)).
    all: rewrite RN in BC; try rewrite RN.
    (* the loop *)
    all: try (lazymatch type of BC with
         | _ <> 0 =>
           exists (j+1); split; [f_equal; lia|];
           split; [rewrite getmem_mod_l; f_equal; lia|];
           split; [reflexivity|]; split; [hyp|];
           split; [ intros i I; destruct (N.lt_ge_cases i (j+1)) as [IJ|IJ];
                    [apply NZ, IJ | replace i with (j+1) by lia; rewrite getmem_mod_l;
                                    replace (r + (j+1)) with (1 + r + j) by lia; exact BC] |];
           split; [exact TB1|]; split; [hyp|];
           unfold M; frame_tac
         end).
    (* accept ends: the scan *)
    all: assert (SL: slen mem r (j+1))
           by (split; [exact NZ | rewrite getmem_mod_l; replace (r + (j+1)) with (1 + r + j) by lia; exact BC]).
    all: pose proof (scan_byte' sp mem s r M (j+1) 0 s AGM SFS TB1 SL ltac:(intros i I; lia)
                       ltac:(rewrite N.add_0_r; reflexivity)) as P0.
    all: try pose proof (scan_byte' sp mem s r M (j+1) 1 (1 + s) AGM SFS TB1 SL (proj1 P0 BC0)
                           ltac:(f_equal; lia)) as P1.
    all: try pose proof (scan_byte' sp mem s r M (j+1) 2 (2 + s) AGM SFS TB1 SL (proj1 P1 BC1)
                           ltac:(f_equal; lia)) as P2.
    all: try pose proof (scan_byte' sp mem s r M (j+1) 3 (3 + s) AGM SFS TB1 SL (proj1 P2 BC2)
                           ltac:(f_equal; lia)) as P3.
    (* into the aligned loop *)
    all: try (lazymatch goal with |- exists _ _, _ =>
      pose proof (proj1 P3 BC3) as SC4;
      exists 0, (j+1); split;
        [rewrite land_m4 by exact SB; rewrite N.mul_0_r, N.add_0_r, (N.mod_small (s - s mod 4)) by lia; reflexivity|];
      split; [reflexivity|]; split; [reflexivity|]; split; [exact SL|]; split; [exact TB1|];
      split; [apply (accd_le mem s r (3+1)); [exact SC4 | lia]|];
      split; [hyp|]; unfold M; frame_tac end).
    all: split; [ first [ apply (proj2 P0); hyp | apply (proj2 P1); hyp
                        | apply (proj2 P2); hyp | apply (proj2 P3); hyp ] |].
    all: split; [reflexivity|]; split; [first [reflexivity | exact S8M]|];
         split; [unfold saved5; psimpl; repeat split; hyp | exact AGM].

  - (* the aligned scan, four bytes per iteration *)
    unfold frame, saved5 in PRE.
    destruct PRE as (k & L & RAX & RDX & RDI & SL & TB & SC & SP & RBP & FS & SL8 & SL16 & AG & RBX & R12 & R13 & R14 & R15).
    pose proof (canary_ok sp fs mem _ AG NOVC) as CANM.
    Time repeat x64_step.
    all: bc_norm.
    all: try (can_ref SL16 CANM).
    all: destruct (tbl01 sp mem r (st V_MEM64) L (st V_MEM64 Ⓑ[4 + (s - s mod 4) + 4 * k]) TB
                     (getmem_bound 64 LittleE 1 _ _)) as [E4|E4]; rewrite E4 in *.
    all: destruct (tbl01 sp mem r (st V_MEM64) L (st V_MEM64 Ⓑ[5 + (s - s mod 4) + 4 * k]) TB
                     (getmem_bound 64 LittleE 1 _ _)) as [E5|E5]; rewrite E5 in *.
    all: destruct (tbl01 sp mem r (st V_MEM64) L (st V_MEM64 Ⓑ[6 + (s - s mod 4) + 4 * k]) TB
                     (getmem_bound 64 LittleE 1 _ _)) as [E6|E6]; rewrite E6 in *.
    all: destruct (tbl01 sp mem r (st V_MEM64) L (st V_MEM64 Ⓑ[7 + (s - s mod 4) + 4 * k]) TB
                     (getmem_bound 64 LittleE 1 _ _)) as [E7|E7]; rewrite E7 in *.
    all: try (exfalso; match goal with
              | H: N.land _ _ = 0 |- _ => clear - H; cbv in H; discriminate H
              | H: N.land _ _ <> 0 |- _ => clear - H; apply H; reflexivity end).
    all: set (K := 4 * k + 4 - s mod 4) in *.
    all: pose proof (scan_byte sp mem s r (st V_MEM64) L K (4 + (s - s mod 4) + 4 * k) AG SFS TB SL SC
                       ltac:(f_equal; unfold K; lia)) as P4.
    all: try pose proof (scan_byte sp mem s r (st V_MEM64) L (K+1) (5 + (s - s mod 4) + 4 * k) AG SFS TB SL
                           (proj1 P4 ltac:(rewrite E4; discriminate)) ltac:(f_equal; unfold K; lia)) as P5.
    all: try pose proof (scan_byte sp mem s r (st V_MEM64) L (K+1+1) (6 + (s - s mod 4) + 4 * k) AG SFS TB SL
                           (proj1 P5 ltac:(rewrite E5; discriminate)) ltac:(f_equal; unfold K; lia)) as P6.
    all: try pose proof (scan_byte sp mem s r (st V_MEM64) L (K+1+1+1) (7 + (s - s mod 4) + 4 * k) AG SFS TB SL
                           (proj1 P6 ltac:(rewrite E6; discriminate)) ltac:(f_equal; unfold K; lia)) as P7.
    (* next iteration *)
    all: try (lazymatch goal with |- exists _ _, _ =>
      exists (k+1), L; split; [f_equal; lia|];
      split; [reflexivity|]; split; [hyp|]; split; [exact SL|]; split; [exact TB|];
      split; [apply (accd_le mem s r (K+1+1+1+1)); [exact (proj1 P7 ltac:(rewrite E7; discriminate)) | unfold K; lia]|];
      split; [hyp|]; frame_tac end).
    all: split; [ match goal with |- spn _ _ _ ?X =>
                    first [ replace X with (K mod 2^64) by
                              (unfold msub; change (2^64) with 18446744073709551616 in *; unfold K; clear - SB SM SM4; lia);
                            apply spn_mod, (proj2 P4); exact E4
                          | replace X with ((K+1) mod 2^64) by
                              (unfold msub; change (2^64) with 18446744073709551616 in *; unfold K; clear - SB SM SM4; lia);
                            apply spn_mod, (proj2 P5); exact E5
                          | replace X with ((K+1+1) mod 2^64) by
                              (unfold msub; change (2^64) with 18446744073709551616 in *; unfold K; clear - SB SM SM4; lia);
                            apply spn_mod, (proj2 P6); exact E6
                          | replace X with ((K+1+1+1) mod 2^64) by
                              (unfold msub; change (2^64) with 18446744073709551616 in *; unfold K; clear - SB SM SM4; lia);
                            apply spn_mod, (proj2 P7); exact E7 ] end |].
    all: post_rest.

  - (* accept has one byte a: skip the run of a's *)
    unfold frame, saved5 in PRE.
    destruct PRE as (i & RDX & RAX & R0 & R1 & EQ & RDI & SP & RBP & FS & SL8 & SL16 & AG & RBX & R12 & R13 & R14 & R15).
    pose proof (canary_ok sp fs mem _ AG NOVC) as CANM.
    Time repeat x64_step.
    all: bc_norm.
    all: try (can_ref SL16 CANM).
    all: assert (RN: st V_MEM64 Ⓑ[1 + s + i] = mem Ⓑ[1 + s + i])
           by (apply (rd_same mem (st V_MEM64) (fr sp) s (i+1) (1 + s + i) AG SFS);
               [ intros k K; rewrite (EQ k ltac:(lia)); exact R0 | f_equal; lia ]).
    all: rewrite RN in BC; try rewrite RN.
    + (* next a *)
      exists (i+1). split. f_equal. lia.
      split. first [reflexivity | hyp]. split. exact R0.
      split. first [exact R1 | rewrite N.add_comm, <- getmem_mod_l; exact R1].
      split. intros k K. destruct (N.le_gt_cases k i) as [KI|KI]. apply EQ, KI.
        replace k with (i+1) by lia. rewrite getmem_mod_l. replace (s + (i+1)) with (1 + s + i) by lia.
        symmetry. hyp.
      split. first [reflexivity | hyp]. split. first [reflexivity | hyp]. frame_tac.
    + (* s[i+1] <> a *)
      match goal with |- spn _ _ _ ?X /\ _ =>
        replace X with ((i+1) mod 2^64) by
          (unfold msub; change (2^64) with 18446744073709551616 in *; clear - SB; lia) end.
      split. apply spn_mod, spn_one. exact R0. exact R1.
        intros k K. apply EQ. lia.
        rewrite getmem_mod_l. replace (s + (i+1)) with (1 + s + i) by lia. intro H. symmetry in H. contradiction.
      post_rest.
Time Qed.
