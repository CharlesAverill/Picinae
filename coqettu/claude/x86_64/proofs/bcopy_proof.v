(* bcopy -- copy byte sequence (musl x86_64, C), composed with memmove

   SEMANTICS
   ---------
   musl src/string/bcopy.c:

       void bcopy(const void *s1, void *s2, size_t n)
       {
           memmove(s2, s1, n);
       }

   compiled to a register swap and a tail jump to memmove (0x134680), whose
   contract (proofs/memmove_proof.v, which itself tail-jumps to memcpy for
   areas that do not overlap) is composed by tail_leaf_ni.

   SPECIFICATION (man 3 bcopy, Linux man-pages 6.9.1)
   --------------------------------------------------
     SYNOPSIS
            #include <strings.h>

            [[deprecated]] void bcopy(const void src[.n], void dest[.n], size_t n);

     DESCRIPTION
            The bcopy() function copies n bytes from src to dest.  The result is
            correct, even when both areas overlap.

     RETURN VALUE
            None.

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            bcopy at 0x658a5, memmove at 0x34680, memcpy at 0x23a40 (Ghidra
            image base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq (tools/ghidra-lifter) with
            --globalAddressing; see lift.sh and programs/bcopy_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = src, RSI = d, RDX = n; RSP = rsp; DF = 0; m = memory.
            Precondition: memmove_ok d src n rsp (proofs/memmove_proof.v):
            n < 2^63; d + n < 2^64 and src + n < 2^64; both areas lie
            outside the 16 bytes below rsp.  The areas may overlap.
   Output:  At a RET (memmove's 0x134732/0x134790 or memcpy's 0x123baa/
            0x123c6e): d[i] = (old) src[i] for i < n; every byte outside
            d[0..n) and the 16 bytes below rsp is unchanged; RSP = rsp; RBX,
            RBP, R12-R15 are unchanged (and RAX = d).
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.bcopy_amd64 CoqEtTu.programs.memmove_amd64 CoqEtTu.programs.memcpy_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_compose CoqEtTu.lib.x64_tail
               CoqEtTu.lib.x64_callback.
Require Import CoqEtTu.proofs.memmove_proof.
Open Scope N.

Definition bcopy_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x134732 | 0x134790 | 0x123baa | 0x123c6e => true
  | _ => false end | _ => false end.

Definition bcopy_invs (s0:store) (m src d n:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0x1658a5 => Some (st V_MEM64 = m /\ st R_RDI = src /\ st R_RSI = d /\ st R_RDX = n /\ st R_DF = 0 /\
                      st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st)
  | 0x134732 | 0x134790 | 0x123baa | 0x123c6e => Some (memmove_post s0 m d src n st)
  | _ => None
  end | _ => None end.

Definition bcopy_code : program := updateall2 bcopy_amd64 memmove_code.

Ltac enum_disj P :=
  let st := fresh "st" in let a := fresh "a" in let H := fresh "H" in let L := fresh "L" in
  intros st a H; destruct (P st a) eqn:L; [|contradiction]; clear H; revert L; unfold P;
  repeat first [ discriminate | match goal with |- context [match ?n with _ => _ end] => destruct n end ];
  intros; vm_compute; reflexivity.

Lemma memmove_memcpy_disj: forall s a, memmove_amd64 s a <> None -> memcpy_amd64 s a = None.
Proof. enum_disj memmove_amd64. Qed.

Lemma memmove_in_code: prog_subset memmove_amd64 memmove_code.
Proof. apply cb_subset, memmove_memcpy_disj. Qed.

Lemma bcopy_code_welltyped: welltyped_prog x64typctx bcopy_code.
Proof. apply cb_welltyped. exact bcopy_amd64.welltyped. exact memmove_code_welltyped. Qed.

Lemma bcopy_precond: forall s0 m src d n a st t,
  get_precondition bcopy_code (bcopy_invs s0 m src d n) bcopy_exit a st t =
  get_precondition bcopy_amd64 (bcopy_invs s0 m src d n) bcopy_exit a st t.
Proof.
  intros. unfold get_precondition. destruct (bcopy_exit _) eqn:X; [reflexivity|].
  unfold bcopy_code, updateall2, updateall.
  destruct (memmove_code st a) eqn:MC; [|reflexivity].
  destruct (bcopy_amd64 st a) eqn:B; [reflexivity|].
  unfold bcopy_invs.
  repeat first
  [ reflexivity | discriminate X | (vm_compute in B; discriminate B)
  | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
Qed.

Theorem bcopy_correct:
  forall prog s0 t s' x' m src d n
         (BCOPY: prog_subset bcopy_amd64 prog) (MEMMOVE: prog_subset memmove_amd64 prog)
         (MEMCPY: prog_subset memcpy_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x1658a5, s0))
         (MDL: models x64typctx s0)
         (MEM: s0 V_MEM64 = m) (S: s0 R_RDI = src) (D: s0 R_RSI = d) (Nn: s0 R_RDX = n)
         (DF: s0 R_DF = 0) (OK: memmove_ok d src n (s0 R_RSP)),
  satisfies_all prog (bcopy_invs s0 m src d n) bcopy_exit ((x',s')::t).
Proof.
  intros prog s0 t s' x' m src d n BCOPY MEMMOVE MEMCPY ENTRY MDL MEM S D Nn DF OK.
  set (p := bcopy_code).
  eapply satisfies_all_pmono with (p1:=p).
  { apply updateall2_lub. exact BCOPY. apply updateall2_lub; assumption. }
  { intros a s1 t1 EXIT NOCODE. unfold bcopy_invs.
    repeat first
    [ reflexivity | discriminate EXIT | (vm_compute in NOCODE; discriminate NOCODE)
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ]. }
  intros [x1 s1] t1 START.
  assert (START2: startof t1 (x1,s1) = (Addr 0x1658a5, s0)) by (etransitivity; [exact START | exact ENTRY]).
  clear START. rename START2 into START.
  apply prove_invs.
  simpl. rewrite START. x64_step. conj_tac. apply callee_saved_eq_refl.
  intros.
  erewrite startof_prefix in START; try eassumption.
  eapply models_at_invariant; try eassumption. apply bcopy_code_welltyped. intro MDL1.
  clear - PRE MDL MDL1 OK START.
  unfold p in PRE. rewrite bcopy_precond in PRE.
  destruct_inv 64 PRE.
  destruct PRE as (MEM & RDI & RSI & RDX & DF & RSP & CS).
  do 4 x64_step.
  match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s5 := S) end.
  apply (models_after_steps p _ _ _ _ s5 t _ s2 t0 MDL1 bcopy_code_welltyped). intro MDL5.
  assert (R5: s5 R_RSP = s0 R_RSP) by (unfold s5; cb_reg; exact RSP).
  assert (CS5: callee_saved_eq s0 s5) by (unfold s5; callee_saved_tac).
  eapply (tail_leaf_ni p memmove_code _ _ (memmove_invs s5 m d src n) memmove_exit).
  - apply prog_subset_updateall2.
  - intros a st t' EXIT NOCODE. unfold memmove_invs.
    repeat first
    [ reflexivity | discriminate EXIT | (vm_compute in NOCODE; discriminate NOCODE)
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  - intros t' [x'' s''] START'.
    apply memmove_correct;
      first [ apply memmove_in_code | apply prog_subset_updateall2 | exact START' | exact MDL5 | reflexivity
            | (unfold s5; cb_reg; assumption) | (rewrite R5; exact OK) ].
  - intros a st t' NC X2. unfold bcopy_invs, bcopy_exit. unfold memmove_exit in X2.
    repeat first
    [ split | reflexivity | (exfalso; apply NC; reflexivity) | discriminate X2
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  - intros a st t' X2. unfold bcopy_exit, bcopy_invs, memmove_invs. unfold memmove_exit in X2.
    repeat first
    [ discriminate X2
    | (split; [reflexivity|]; unfold post_or_true, true_inv; intro POST)
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    all: destruct POST as (PA & PB & PC & PR & PCS).
    all: split; [exact PA|]; split; [exact PB|]; split; [rewrite <- R5; exact PC|].
    all: split; [rewrite PR; exact R5|]; exact (callee_saved_eq_trans _ _ _ CS5 PCS).
  - intros [[a|i] st] t'; reflexivity.
  - intros [[a|i] st] t'; reflexivity.
  - intros a st t' X. unfold memmove_exit in X. addr_cases X; discriminate.
  - split; reflexivity.
  - intros. split; reflexivity.
Qed.

Print Assumptions bcopy_correct.
