(* cfsetospeed, cfsetispeed, cfsetspeed -- set terminal line speeds (musl x86_64, C)

   SEMANTICS
   ---------
   musl src/termios/cfsetospeed.c, cfsetispeed (same file) and cfsetspeed:

       int cfsetospeed(struct termios *tio, speed_t speed)
       {
           if (speed & ~CBAUD) { errno = EINVAL; return -1; }
           tio->c_cflag &= ~CBAUD;
           tio->c_cflag |= speed;
           return 0;
       }
       int cfsetispeed(struct termios *tio, speed_t speed)
       {
           if (speed & ~CBAUD) { errno = EINVAL; return -1; }
           tio->c_cflag &= ~CIBAUD;
           tio->c_cflag |= speed * (CIBAUD/CBAUD);
           return 0;
       }
       int cfsetspeed(struct termios *tio, speed_t speed)
       {
           int r = cfsetospeed(tio, speed);
           if (r == 0) cfsetispeed(tio, 0);
           return r;
       }

   with CBAUD = 0x100f, CIBAUD = 0x100f0000 and c_cflag at offset 8.  errno
   is at *(void ** )fs:0 + 0x34 (__errno_location, 0x14262e).  All callees
   are straight-line, so each theorem steps through them.

   SPECIFICATION (man 3 termios, Linux man-pages 6.9.1)
   ---------------------------------------------------
     cfsetospeed() sets the output baud rate stored in the termios structure
     pointed to by termios_p to speed, which must be one of these constants
     [...].  cfsetispeed() sets the input baud rate stored in the termios
     structure to speed [...].  cfsetspeed() is a 4.4BSD extension.  It takes
     the same arguments as cfsetispeed(), and sets both input and output
     speed.
     RETURN VALUE: 0 on success and -1 on failure and set errno to indicate
     the error.

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            cfsetospeed at 0x663aa, cfsetispeed at 0x663db, cfsetspeed at
            0x6640f, __errno_location at 0x4262e (Ghidra image base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq with Claude's private overlay
            tools/lifter/pcode2coq_private.py (Ghidra's FS_OFFSET is
            Picinae's R_FS_BASE; see the overlay's header).
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = x (tio), RSI = y (speed: its low 32 bits); FS base = fs;
            RSP = rsp; m = memory.  Precondition (tio_ok F): the 8 bytes at fs
            and the 4 bytes at x+8 lie outside the F bytes below rsp (F = 16;
            48 for cfsetspeed, which also needs the 4 bytes of errno, at
            m[fs] + 0x34, outside them).
   Output:  At a RET, with bad = (y mod 2^32) & 0xffffeff0 <> 0:
            bad: RAX = 2^32 - 1 (int -1), and outside the F bytes below rsp
            memory is m with the 4 bytes at m[fs] + 0x34 (errno) set to 22;
            otherwise RAX = 0 and memory is m with c_cflag (4 bytes at x+8)
            updated: ospeed: (f & 0xffffeff0) | y;  ispeed: (f & 0xeff0ffff)
            | (y << 16);  cfsetspeed: ((f & 0xffffeff0) | y) & 0xeff0ffff.
            RSP = rsp; RBX, RBP, R12-R15 are unchanged.
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.cfsetospeed_amd64 CoqEtTu.programs.cfsetispeed_amd64 CoqEtTu.programs.cfsetspeed_amd64
               CoqEtTu.programs.__errno_location_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_compose CoqEtTu.lib.x64_bitrefl.
Require Import CoqEtTu.proofs.strsep_proof.
Open Scope N.

Notation BAD := 0xffffeff0.

Definition ospeed_program : program := updateall2 cfsetospeed_amd64 __errno_location_amd64.
Definition ispeed_program : program := updateall2 cfsetispeed_amd64 __errno_location_amd64.
Definition speed_program : program := updateall2 cfsetspeed_amd64 (updateall2 cfsetispeed_amd64 ospeed_program).

Lemma ospeed_program_welltyped: welltyped_prog x64typctx ospeed_program.
Proof.
  intros s a. unfold ospeed_program, updateall2, updateall.
  destruct (__errno_location_amd64 s a) as [[sz q]|] eqn:SC.
    pose proof (__errno_location_amd64.welltyped s a) as WT. rewrite SC in WT. exact WT.
    apply cfsetospeed_amd64.welltyped.
Qed.
Lemma ispeed_program_welltyped: welltyped_prog x64typctx ispeed_program.
Proof.
  intros s a. unfold ispeed_program, updateall2, updateall.
  destruct (__errno_location_amd64 s a) as [[sz q]|] eqn:SC.
    pose proof (__errno_location_amd64.welltyped s a) as WT. rewrite SC in WT. exact WT.
    apply cfsetispeed_amd64.welltyped.
Qed.
Lemma speed_program_welltyped: welltyped_prog x64typctx speed_program.
Proof.
  intros s a. unfold speed_program, updateall2 at 1, updateall.
  destruct (updateall2 cfsetispeed_amd64 ospeed_program s a) as [[sz q]|] eqn:SC; [|apply cfsetspeed_amd64.welltyped].
  unfold updateall2, updateall in SC.
  destruct (ospeed_program s a) as [[sz' q']|] eqn:SC2.
    pose proof (ospeed_program_welltyped s a) as WT. rewrite SC2 in WT. injection SC as <- <-. exact WT.
    pose proof (cfsetispeed_amd64.welltyped s a) as WT. rewrite SC in WT. exact WT.
Qed.

Definition tio_ok (F x fs rsp:N) :=
  ~ overlap 64 fs 8 (rsp ⊖ F) F /\ ~ overlap 64 (x ⊕ 8) 4 (rsp ⊖ F) F.

(* fl: the new c_cflag, as a function of the old one *)
Definition speed_post (F:N) (s0:store) (m x y fs fl:N) (st:store) :=
  (if y mod 2^32 .& BAD =? 0
   then st R_RAX = 0 /\ stack_frame (m [Ⓓ8 + x := fl]) (st V_MEM64) (s0 R_RSP) F
   else st R_RAX = 2^32 - 1 /\ stack_frame (m [Ⓓm Ⓠ[fs] + 0x34 := 22]) (st V_MEM64) (s0 R_RSP) F) /\
  st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st.

Definition sp_exit (rs:list N) (t:trace) :=
  match t with (Addr a,_)::_ => existsb (N.eqb a) rs | _ => false end.

Definition sp_invs (e:N) (rs:list N) (F:N) (s0:store) (m x y fs fl:N) (t:trace) :=
  match t with (Addr a,s)::_ =>
    if a =? e then Some (s V_MEM64 = m /\ s R_RDI = x /\ s R_RSI = y /\ s R_FS_BASE = fs /\
                         s R_RSP = s0 R_RSP /\ callee_saved_eq s0 s)
    else if existsb (N.eqb a) rs then Some (speed_post F s0 m x y fs fl s)
    else None
  | _ => None end.

Lemma fs_q: forall (m:memory) fs rsp F k v, ~ overlap 64 fs 8 (rsp ⊖ F) F -> 8 <= k <= F -> F < 2^63 ->
  (m [Ⓠrsp ⊖ k := v]) Ⓠ[fs] = m Ⓠ[fs].
Proof.
  intros m fs rsp F k v NOV K FB. apply getmem_noverlap. intros [i [j [I [J E]]]]. apply NOV.
  exists i, (F - k + j). split. exact I. split. lia. clear NOV.
  change (2^63) with 9223372036854775808 in FB. unfold msub in *. change (2^64) with 18446744073709551616 in *. lia.
Qed.

Ltac sp_start wt ENTRY :=
  intros [x1 s1] t1 START; rewrite ENTRY in START;
  apply prove_invs;
  [ cbn [ostartof]; rewrite START; x64_step; conj_tac; apply callee_saved_eq_refl
  | intros tt1 aa1 ss1 tt2 UT SPL PRE;
    erewrite startof_prefix in START; try eassumption;
    eapply models_at_invariant; try eassumption; [exact wt|]; intro MDL1;
    destruct_inv 64 PRE;
    destruct PRE as (MEM' & X' & Y' & FS' & RSP & CS) ].

Ltac reg := repeat first [rewrite update_updated | rewrite update_frame by discriminate].

Theorem cfsetospeed_correct:
  forall prog s t s' x' m x y fs
         (P1: prog_subset cfsetospeed_amd64 prog) (P2: prog_subset __errno_location_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x1663aa, s)) (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (X: s R_RDI = x) (Y: s R_RSI = y) (FS: s R_FS_BASE = fs)
         (OK: tio_ok 16 x fs (s R_RSP)),
  satisfies_all prog (sp_invs 0x1663aa [0x1663c1; 0x1663da] 16 s m x y fs ((m Ⓓ[8 + x] .& BAD) .| y)) (sp_exit [0x1663c1; 0x1663da])
                ((x',s')::t).
Proof.
  intros prog s0 t s' x' m x y fs P1 P2 ENTRY MDL MEM X Y FS OK.
  assert (RB: s0 R_RSP < 2^64) by (apply (MDL R_RSP 64); reflexivity).
  assert (RBXB: s0 R_RBX < 2^64) by (apply (MDL R_RBX 64); reflexivity).
  destruct OK as [OF OX].
  eapply satisfies_all_pmono with (p1:=ospeed_program).
    unfold ospeed_program. repeat apply updateall2_lub; assumption.
    intros a s1 t1 EXIT NOCODE. unfold sp_invs, sp_exit in *. cbn [existsb orb] in *.
    repeat match goal with |- context [a =? ?e] => destruct (N.eqb_spec a e) as [->|_] end;
    first [discriminate NOCODE | discriminate EXIT | reflexivity].
  sp_start ospeed_program_welltyped ENTRY.
  pose proof (fs_q m fs (s0 R_RSP) 16 16 0x1663cb OF ltac:(lia) ltac:(reflexivity)) as FQ.
  repeat x64_step.
  - rewrite BC. split. split. reflexivity. apply stack_frame_refl. split. exact RSP. conj_tac.
  - rewrite BC, FQ. split. split. reflexivity. apply stack_frame_same_store, stack_frame_store.
    lia. reflexivity. apply stack_frame_refl. split. reflexivity. conj_tac.
Qed.

Theorem cfsetispeed_correct:
  forall prog s t s' x' m x y fs
         (P1: prog_subset cfsetispeed_amd64 prog) (P2: prog_subset __errno_location_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x1663db, s)) (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (X: s R_RDI = x) (Y: s R_RSI = y) (FS: s R_FS_BASE = fs)
         (OK: tio_ok 16 x fs (s R_RSP)),
  satisfies_all prog (sp_invs 0x1663db [0x1663f5; 0x16640e] 16 s m x y fs ((m Ⓓ[8 + x] .& 0xeff0ffff) .| (y << 16))) (sp_exit [0x1663f5; 0x16640e])
                ((x',s')::t).
Proof.
  intros prog s0 t s' x' m x y fs P1 P2 ENTRY MDL MEM X Y FS OK.
  assert (RB: s0 R_RSP < 2^64) by (apply (MDL R_RSP 64); reflexivity).
  assert (RBXB: s0 R_RBX < 2^64) by (apply (MDL R_RBX 64); reflexivity).
  destruct OK as [OF OX].
  eapply satisfies_all_pmono with (p1:=ispeed_program).
    unfold ispeed_program. repeat apply updateall2_lub; assumption.
    intros a s1 t1 EXIT NOCODE. unfold sp_invs, sp_exit in *. cbn [existsb orb] in *.
    repeat match goal with |- context [a =? ?e] => destruct (N.eqb_spec a e) as [->|_] end;
    first [discriminate NOCODE | discriminate EXIT | reflexivity].
  sp_start ispeed_program_welltyped ENTRY.
  pose proof (fs_q m fs (s0 R_RSP) 16 16 0x1663ff OF ltac:(lia) ltac:(reflexivity)) as FQ.
  repeat x64_step.
  - rewrite BC. split. split. reflexivity. apply stack_frame_refl. split. exact RSP. conj_tac.
  - rewrite BC, FQ. split. split. reflexivity. apply stack_frame_same_store, stack_frame_store.
    lia. reflexivity. apply stack_frame_refl. split. reflexivity. conj_tac.
Qed.

(* the termios dword is unaffected by stores in the frame *)
Lemma tio_d: forall (m:memory) x rsp F len k v, ~ overlap 64 (x ⊕ 8) 4 (rsp ⊖ F) F -> len <= k <= F -> F < 2^63 ->
  (setmem 64 LittleE len m (rsp ⊖ k) v) Ⓓ[8 + x] = m Ⓓ[8 + x].
Proof.
  intros m x rsp F len k v NOV K FB. apply getmem_noverlap. intros [i [j [I [J E]]]]. apply NOV.
  exists i, (F - k + j). split. exact I. split. lia. clear NOV.
  change (2^63) with 9223372036854775808 in FB. unfold msub in *. change (2^64) with 18446744073709551616 in *. lia.
Qed.

(* a frame slot is unaffected by a store to the termios dword or to errno *)
Lemma slot_d: forall (m:memory) a rsp F k v, ~ overlap 64 a 4 (rsp ⊖ F) F -> 8 <= k <= F -> F < 2^63 ->
  (m [Ⓓa := v]) Ⓠ[rsp ⊖ k] = m Ⓠ[rsp ⊖ k].
Proof.
  intros m a rsp F k v NOV K FB. apply getmem_noverlap. intros [i [j [I [J E]]]]. apply NOV.
  exists j, (F - k + i). split. exact J. split. lia. clear NOV.
  change (2^63) with 9223372036854775808 in FB. unfold msub in *. change (2^64) with 18446744073709551616 in *. lia.
Qed.

Lemma x8: forall x a n, ~ overlap 64 (x ⊕ 8) 4 a n -> ~ overlap 64 (8 + x) 4 a n.
Proof.
  intros x a n NOV [i [j [I [J E]]]]. apply NOV. exists i, j. split. exact I. split. exact J.
  rewrite <- E, N.add_mod_idemp_l, (N.add_comm x 8) by discriminate. reflexivity.
Qed.

(* slots of the frame are disjoint *)
Lemma slots: forall rsp i li j lj, rsp < 2^64 -> j + li <= i \/ i + lj <= j -> i < 64 -> j < 64 -> li <= i -> lj <= j ->
  ~ overlap 64 (rsp ⊖ i) li (rsp ⊖ j) lj.
Proof.
  intros rsp i li j lj RB D I J LI LJ [x [y [X [Y E]]]]. unfold msub in *. change (2^64) with 18446744073709551616 in *. lia.
Qed.

Lemma frame_storen: forall (m M:memory) rsp F len k v, len <= k <= F -> F < 2^63 -> rsp < 2^64 -> stack_frame m M rsp F ->
  stack_frame m (setmem 64 LittleE len M (rsp ⊖ k) v) rsp F.
Proof.
  intros m M rsp F len k v K FB RB SF b B. rewrite getmem_noverlap. apply SF, B.
  intros [i [j [I [J E]]]]. change (2^63) with 9223372036854775808 in FB.
  unfold msub in *. change (2^64) with 18446744073709551616 in *. lia.
Qed.

Theorem cfsetspeed_correct:
  forall prog s t s' x' m x y fs
         (P1: prog_subset cfsetspeed_amd64 prog) (P2: prog_subset cfsetispeed_amd64 prog) (P3: prog_subset cfsetospeed_amd64 prog) (P4: prog_subset __errno_location_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x16640f, s)) (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (X: s R_RDI = x) (Y: s R_RSI = y) (FS: s R_FS_BASE = fs)
         (OK: tio_ok 48 x fs (s R_RSP)) (OE: ~ overlap 64 (m Ⓠ[fs] + 0x34) 4 (s R_RSP ⊖ 48) 48),
  satisfies_all prog (sp_invs 0x16640f [0x166429] 48 s m x y fs (((m Ⓓ[8 + x] .& BAD) .| y) .& 0xeff0ffff)) (sp_exit [0x166429])
                ((x',s')::t).
Proof.
  intros prog s0 t s' x' m x y fs P1 P2 P3 P4 ENTRY MDL MEM X Y FS OK OE.
  assert (RB: s0 R_RSP < 2^64) by (apply (MDL R_RSP 64); reflexivity).
  assert (RBXB: s0 R_RBX < 2^64) by (apply (MDL R_RBX 64); reflexivity).
  destruct OK as [OF OX].
  eapply satisfies_all_pmono with (p1:=speed_program).
    unfold speed_program, ospeed_program. repeat apply updateall2_lub; assumption.
    intros a s1 t1 EXIT NOCODE. unfold sp_invs, sp_exit in *. cbn [existsb orb] in *.
    repeat match goal with |- context [a =? ?e] => destruct (N.eqb_spec a e) as [->|_] end;
    first [discriminate NOCODE | discriminate EXIT | reflexivity].
  sp_start speed_program_welltyped ENTRY.
  pose proof CS as (B0 & B1 & B2 & B3 & B4 & B5).
  set (M1 := m [Ⓠs0 R_RSP ⊖ 8 := s0 R_RBX] [Ⓠs0 R_RSP ⊖ 32 := 0x16641c]).
  assert (D1: M1 Ⓓ[8 + x] = m Ⓓ[8 + x]) by (unfold M1; rewrite !tio_d with (F:=48) by (first [exact OX | split; discriminate | reflexivity]); reflexivity).
  assert (R1: M1 Ⓠ[s0 R_RSP ⊖ 32] = 0x16641c) by (unfold M1; rewrite getmem_setmem by discriminate; reflexivity).
  pose proof (x8 _ _ _ OX) as OX8.
  repeat x64_step.
  - (* speed is valid: go on to cfsetispeed(tio, 0) *)
    fold M1. rewrite (slot_d M1 (8 + x) (s0 R_RSP) 48 32 _ OX8) by (first [reflexivity | split; discriminate]).
    rewrite R1, D1. repeat x64_step.
    assert (W: (M1 [Ⓓ8 + x := m Ⓓ[8 + x] .& BAD .| y] [Ⓓs0 R_RSP ⊖ 12 := 0] [Ⓠs0 R_RSP ⊖ 32 := 0x166438]) Ⓓ[8 + x]
               = (m Ⓓ[8 + x] .& BAD .| y) mod 2^32)
      by (rewrite !tio_d with (F:=48) by (first [exact OX | split; discriminate | reflexivity]);
          rewrite getmem_setmem by discriminate; reflexivity).
    rewrite W.
    set (w := (m Ⓓ[8 + x] .& BAD .| y) mod 2^32 .& 0xeff0ffff).
    set (N1 := M1 [Ⓓs0 R_RSP ⊖ 12 := 0] [Ⓠs0 R_RSP ⊖ 32 := 0x166438]).
    assert (R2: (N1 [Ⓓ8 + x := w]) Ⓠ[s0 R_RSP ⊖ 32] = 0x166438)
      by (rewrite (slot_d N1 (8 + x) (s0 R_RSP) 48 32 _ OX8) by (first [reflexivity | split; discriminate]);
          unfold N1; rewrite getmem_setmem by discriminate; reflexivity).
    assert (R3: (N1 [Ⓓ8 + x := w]) Ⓓ[s0 R_RSP ⊖ 12] = 0).
    { rewrite getmem_noverlap.
      - unfold N1. rewrite getmem_noverlap, getmem_setmem by (first [discriminate | apply slots; first [exact RB | (clear; lia)]]). reflexivity.
      - intros [a [b [A [B E]]]]. apply OX8. exists b, (36 + a). split. exact B. split. clear - A; lia.
        clear - E. unfold msub in *. change (2^64) with 18446744073709551616 in *. lia. }
    assert (R4: (N1 [Ⓓ8 + x := w]) Ⓠ[s0 R_RSP ⊖ 8] = s0 R_RBX).
    { rewrite (slot_d N1 (8 + x) (s0 R_RSP) 48 8 _ OX8) by (first [reflexivity | split; discriminate]).
      unfold N1, M1. rewrite !getmem_noverlap, getmem_setmem
        by (first [discriminate | apply slots; first [exact RB | (clear; lia)]]).
      apply N.mod_small, RBXB. }
    rewrite R2. repeat x64_step.
    rewrite BC, R3, R4. split; [split; [reflexivity|]|].
    + replace ((m Ⓓ[8 + x] .& BAD .| y) .& 0xeff0ffff) with w
        by (unfold w; generalize (m Ⓓ[8 + x] .& BAD .| y); intro v; bitrefl_eq).
      apply stack_frame_same_store. unfold N1, M1.
      repeat (apply frame_storen; [split; discriminate | reflexivity | exact RB |]). apply stack_frame_refl.
    + split. reflexivity. unfold callee_saved_eq. reg. repeat split; assumption.
  - fold M1.
    assert (FQ: (M1 [Ⓠs0 R_RSP ⊖ 48 := 0x1663cb]) Ⓠ[fs] = m Ⓠ[fs])
      by (unfold M1; rewrite !(fun mm => fs_q mm fs (s0 R_RSP) 48) by (first [exact OF | split; discriminate | reflexivity]); reflexivity).
    rewrite FQ.
    assert (OE': ~ overlap 64 (52 + m Ⓠ[fs]) 4 (s0 R_RSP ⊖ 48) 48) by (rewrite N.add_comm; exact OE).
    set (N1 := M1 [Ⓠs0 R_RSP ⊖ 48 := 0x1663cb]).
    assert (R2: (N1 [Ⓓ52 + m Ⓠ[fs] := 22]) Ⓠ[s0 R_RSP ⊖ 32] = 0x16641c)
      by (rewrite (slot_d N1 _ (s0 R_RSP) 48 32 _ OE') by (first [reflexivity | split; discriminate]);
          unfold N1; rewrite getmem_noverlap by (apply slots; first [exact RB | (clear; lia)]); exact R1).
    assert (R4: (N1 [Ⓓ52 + m Ⓠ[fs] := 22]) Ⓠ[s0 R_RSP ⊖ 8] = s0 R_RBX).
    { rewrite (slot_d N1 _ (s0 R_RSP) 48 8 _ OE') by (first [reflexivity | split; discriminate]).
      unfold N1, M1. rewrite !getmem_noverlap, getmem_setmem
        by (first [discriminate | apply slots; first [exact RB | (clear; lia)]]).
      apply N.mod_small, RBXB. }
    rewrite R2. repeat x64_step.
    rewrite BC, R4. split; [split; [reflexivity|]|].
    + rewrite (N.add_comm 52). change (m Ⓠ[fs] + 52) with (m Ⓠ[fs] + 0x34).
      apply stack_frame_same_store. unfold N1, M1.
      repeat (apply frame_storen; [split; discriminate | reflexivity | exact RB |]). apply stack_frame_refl.
    + split. reflexivity. unfold callee_saved_eq. reg. repeat split; assumption.
Qed.
