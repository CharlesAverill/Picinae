(* ctermid -- get the controlling terminal's name (musl x86_64, C), a tail
   call into strcpy

   SEMANTICS
   ---------
   musl src/unistd/ctermid.c:

       char *ctermid(char *s)
       {
           return s ? strcpy(s, "/dev/tty") : "/dev/tty";
       }

   compiled to TEST RDI,RDI; JZ L; LEA RSI,["/dev/tty"]; JMP strcpy;
   L: LEA RAX,["/dev/tty"]; RET.  The string literal is at 0x1a2213.
   strcpy's contract (strcpy_proof.v, itself composed with stpcpy) is used
   through tail_leaf_ni (lib/x64_tail.v): ctermid's exits are its own RET
   and strcpy's RET.

   SPECIFICATION (man 3 ctermid, Linux man-pages 6.9.1)
   ---------------------------------------------------
     ctermid() returns a string which is the pathname for the current
     controlling terminal for this process.  If s is NULL, a static buffer
     is used, otherwise s points to a buffer used to hold the terminal
     pathname.

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            ctermid at 0x6b28a, strcpy at 0x659c7 (Ghidra image base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq (tools/ghidra-lifter) with
            --globalAddressing; see programs/ctermid_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = d; RSP = rsp; m = memory.  Precondition: if d <> 0 then
            strcpy_ok m d 0x1a2213 8 rsp (the 8-byte literal "/dev/tty" is a
            string at 0x1a2213 in m, d[0..8] does not overlap it or the 16
            bytes below rsp).
   Output:  d = 0: at ctermid's RET (0x16b2a2), RAX = 0x1a2213 and memory,
            RSP, RBX, RBP, R12-R15 are unchanged.  d <> 0: at strcpy's RET
            (0x1659d4), strcpy_post: RAX = d, d[0..8] = the literal's 9
            bytes, nothing else outside 16 bytes below rsp changes, RSP and
            callee-saved registers unchanged.
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.ctermid_amd64 CoqEtTu.programs.strcpy_amd64 CoqEtTu.programs.stpcpy_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_compose CoqEtTu.lib.x64_tail
               CoqEtTu.lib.x64_memcpy_sets.
Require Import CoqEtTu.proofs.strlen_proof CoqEtTu.proofs.stpcpy_proof CoqEtTu.proofs.strcpy_proof.
Open Scope N.

Definition ctermid_program : program := updateall2 ctermid_amd64 strcpy_program.

Lemma ctermid_program_welltyped: welltyped_prog x64typctx ctermid_program.
Proof.
  intros s a. unfold ctermid_program, updateall2 at 1, updateall.
  destruct (strcpy_program s a) as [[sz q]|] eqn:SL.
    pose proof (strcpy_program_welltyped s a) as WT. rewrite SL in WT. exact WT.
    apply ctermid_amd64.welltyped.
Qed.

Lemma strcpy_in_strcpy_program: prog_subset strcpy_amd64 strcpy_program.
Proof.
  intros s a insn SC. unfold strcpy_program, updateall2, updateall.
  destruct (stpcpy_amd64 s a) eqn:SL; [|exact SC].
  exfalso. revert SC SL. unfold strcpy_amd64, stpcpy_amd64.
  cbv beta.
  repeat first
  [ (let H1 := fresh in let H2 := fresh in intros H1 H2; first [discriminate H1 | discriminate H2])
  | match goal with |- context [match ?n with _ => _ end] => is_var n; destruct n end ].
Qed.

Definition ctermid_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x16b2a2 | 0x1659d4 => true
  | _ => false end | _ => false end.

Definition ctermid_invs (s0:store) (m d:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0x16b28a => Some (s V_MEM64 = m /\ s R_RDI = d /\ s R_RSP = s0 R_RSP /\ callee_saved_eq s0 s)
  | 0x16b2a2 => Some (d = 0 /\ s R_RAX = 0x1a2213 /\ s V_MEM64 = m /\ s R_RSP = s0 R_RSP /\
                      callee_saved_eq s0 s)
  | 0x1659d4 => Some (strcpy_post s0 m d 0x1a2213 8 s)
  | _ => None
  end | _ => None end.

Ltac reg := repeat first [rewrite update_updated | rewrite update_frame by discriminate].

Theorem ctermid_correct:
  forall prog s t s' x' m d
         (CTERMID: prog_subset ctermid_amd64 prog) (STRCPY: prog_subset strcpy_amd64 prog)
         (STPCPY: prog_subset stpcpy_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x16b28a, s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (D: s R_RDI = d)
         (OK: d <> 0 -> strcpy_ok m d 0x1a2213 8 (s R_RSP)),
  satisfies_all prog (ctermid_invs s m d) ctermid_exit ((x',s')::t).
Proof.
  intros prog s0 t s' x' m d CTERMID STRCPY STPCPY ENTRY MDL MEM D OK.
  eapply satisfies_all_pmono with (p1:=ctermid_program).
    unfold ctermid_program, strcpy_program. repeat apply updateall2_lub; assumption.
    intros a s1 t1 EXIT NOCODE. unfold ctermid_invs.
    unfold ctermid_program, strcpy_program, updateall2, updateall in NOCODE.
    repeat first
    [ reflexivity | discriminate EXIT | discriminate NOCODE
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  intros [x1 s1] t1 START. rewrite ENTRY in START.
  clear - s0 m d MDL MEM D OK START.
  rename t1 into t. rename s1 into s'. rename x1 into x'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. x64_step. conj_tac. apply callee_saved_eq_refl.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply ctermid_program_welltyped. intro MDL1.
  clear - PRE MDL1 OK. rename t1 into t.
  destruct_inv 64 PRE.
  destruct PRE as [MEM [D [RSP CS]]].
  x64_step. x64_step.
  - apply N.eqb_eq in BC. repeat x64_step. split. exact BC. conj_tac.
  - apply N.eqb_neq in BC. x64_step. x64_step.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s2 := S) end.
    apply (models_after_steps ctermid_program _ _ _ _ s2 _ _ s1 t MDL1 ctermid_program_welltyped).
    intro MDL2.
    eapply (tail_leaf_ni ctermid_program strcpy_program _ _ (strcpy_invs s2 (s2 V_MEM64) d 0x1a2213 8) strcpy_exit).
    + apply prog_subset_updateall2.
    + intros a s t' EXIT NOCODE. unfold strcpy_invs.
      unfold strcpy_program, updateall2, updateall in NOCODE.
      repeat first
      [ reflexivity | discriminate EXIT | discriminate NOCODE
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    + intros t' [x' s'] START. apply strcpy_correct; first
        [ apply strcpy_in_strcpy_program | (unfold strcpy_program; apply prog_subset_updateall2)
        | assumption | reflexivity | (unfold s2; reg; assumption)
        | (unfold s2; reg; rewrite ?RSP, ?MEM; exact (OK BC)) ].
    + intros a s t' NC X2. unfold ctermid_invs, ctermid_exit. unfold strcpy_exit in X2.
      unfold strcpy_program, updateall2, updateall in NC.
      repeat first
      [ split | reflexivity | (exfalso; apply NC; reflexivity) | discriminate X2
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    + intros a s t' X2. unfold ctermid_exit, ctermid_invs, strcpy_invs. unfold strcpy_exit in X2.
      repeat first
      [ discriminate X2
      | (split; [reflexivity|]; unfold post_or_true, true_inv; intro POST)
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
      all: destruct CS as (B0 & B1 & B2 & B3 & B4 & B5).
      all: unfold strcpy_post, callee_saved_eq in POST |- *; unfold s2 in POST.
      all: rewrite ?update_frame in POST by discriminate.
      all: rewrite ?update_updated in POST.
      all: rewrite MEM, RSP, B0, B1, B2, B3, B4, B5 in POST.
      all: exact POST.
    + intros [[a|i] s] t'; reflexivity.
    + intros [[a|i] s] t'; reflexivity.
    + intros a s t' X. unfold strcpy_exit in X. addr_cases X; discriminate.
    + split; reflexivity.
    + intros. split; reflexivity.
Qed.
