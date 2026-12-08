(* sigismember -- signal-set membership test (musl x86_64, C)

   SEMANTICS
   ---------
   musl src/signal/sigismember.c (_NSIG = 65 on x86_64, so only the first
   64-bit word of the set is consulted):

       int sigismember(const sigset_t *set, int sig)
       { unsigned s = sig-1; if (s >= _NSIG-1) return 0;
         return !!(set->__bits[s/8/sizeof *set->__bits] & 1UL<<(s&8*sizeof *set->__bits - 1)); }

   compiled to LEA ECX,[RSI-1]; CMP ECX,63; JA ret0; RAX = [RDI] >> CL; AND EAX,1.

   SPECIFICATION (man 3 sigsetops, Linux man-pages 6.9.1, paraphrased)
   -----------------------------------------------------------------
     sigismember returns 1 if signum is a member of set, 0 if it is not
     (musl: also 0 for an invalid signal number).

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            sigismember at 0x5f4f7 (Ghidra image base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq (tools/ghidra-lifter) with
            --globalAddressing; see programs/sigismember_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = set, RSI = sig (int); m = memory.  No precondition.
   Output:  At the RET: RAX = (if sig-1 (mod 2^32) > 63 then 0 else bit
            sig-1 of the 64-bit word at set); memory unchanged; RSP and RBX,
            RBP, R12-R15 unchanged.
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.sigismember_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia Bool.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.proofs.sigset_proof.
Open Scope N.

Local Arguments N.shiftr : simpl never.
Local Arguments N.shiftl : simpl never.

Definition sigismember_spec (m:memory) (set sig:N) :=
  let s := msub 32 sig 1 in if 63 <? s then 0 else (m Ⓠ[set] >> s) .& 1.

Lemma msub32_1: forall y, msub 32 y 1 = if y mod 2^32 =? 0 then 2^32 - 1 else y mod 2^32 - 1.
Proof.
  intros. rewrite <- (msub_mod_l 32 32) by reflexivity.
  assert (H := N.mod_lt y (2^32) ltac:(discriminate)).
  remember (y mod 2^32) as Y. clear HeqY. unfold msub.
  destruct (N.eqb_spec Y 0). subst. reflexivity.
  replace (Y + (2^32 - 1 mod 2^32)) with ((Y-1) + 1*2^32) by (cbn in *; lia).
  rewrite N.mod_add, N.mod_small by (cbn in *; lia). reflexivity.
Qed.

Theorem sigismember_correct:
  forall prog s t s' x' m x y z (P: prog_subset sigismember_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x15f4f7, s)) (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (X: s R_RDI = x) (Y: s R_RSI = y) (Z: s R_RDX = z),
  satisfies_all prog (l3_invs 0x15f4f7 0x15f50a 0x15f50a (fun m x y _ => sigismember_spec m x y)
                        (fun m _ _ _ => m) s m x y z)
                (l3_exit 0x15f50a 0x15f50a) ((x',s')::t).
Proof.
  intros prog s0 t s' x' m x y z P ENTRY MDL MEM X Y Z.
  eapply satisfies_all_pmono; [exact P| |].
  { intros a s1 t1 EXIT NOCODE; unfold l3_invs, l3_exit in *.
    repeat match goal with |- context [a =? ?e] => destruct (N.eqb_spec a e) as [->|_] end;
    first [discriminate NOCODE | discriminate EXIT | reflexivity]. }
  intros [x1 s1] t1 START; rewrite ENTRY in START.
  apply prove_invs.
  { cbn [ostartof]; rewrite START; x64_step; conj_tac; apply callee_saved_eq_refl. }
  intros tt1 aa1 ss1 tt2 UT SPL PRE.
  erewrite startof_prefix in START; try eassumption.
  eapply models_at_invariant; try eassumption; [exact sigismember_amd64.welltyped|]; intro MDL1.
  destruct_inv 64 PRE.
  destruct PRE as [MEM' [X' [Y' [Z' [RSP CS]]]]].
  repeat x64_step.
  all: split; [| conj_tac].
  all: unfold sigismember_spec; assert (S := msub32_1 y).
  all: destruct (msub 32 y 1 <? 63) eqn:E1, (y mod 2^32 =? 64) eqn:E2; try (vm_compute in BC; discriminate BC).
  all: destruct (y mod 2^32 =? 0) eqn:E0 in S.
  all: repeat match goal with H: (_ <? _) = _ |- _ => first [apply N.ltb_lt in H | apply N.ltb_ge in H]
                        | H: (_ =? _) = _ |- _ => first [apply N.eqb_eq in H | apply N.eqb_neq in H] end.
  all: change (2^32 - 1) with 4294967295 in S; try (exfalso; lia).
  all: try (replace (63 <? msub 32 y 1) with false by (symmetry; apply N.ltb_ge; lia);
            replace (msub 6 y 1) with (msub 32 y 1 mod 2^6) by (rewrite msub_mod_pow2; reflexivity);
            rewrite (N.mod_small (msub 32 y 1) (2^6)) by (change (2^6) with 64; lia); symmetry; apply (N.land_ones _ 1)).
  all: try (replace (63 <? msub 32 y 1) with true by (symmetry; apply N.ltb_lt; lia); reflexivity).
Qed.
