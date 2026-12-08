(* __sched_cpucount -- count the CPUs in a set (musl x86_64, C)

   SEMANTICS
   ---------
   musl src/sched/sched_cpucount.c:

       int __sched_cpucount(size_t size, const cpu_set_t *set)
       {
           size_t i, j, cnt=0;
           const unsigned char *p = (const void * )set;
           for (i=0; i<size; i++) for (j=0; j<8; j++)
               if (p[i] & (1<<j)) cnt++;
           return cnt;
       }

   SPECIFICATION (man 3 CPU_SET, Linux man-pages 6.9.1)
   ---------------------------------------------------
     CPU_COUNT_S(): Return the number of CPUs in set [whose size is setsize
     bytes].

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            __sched_cpucount at 0x31a20 (Ghidra image base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq (tools/ghidra-lifter) with
            --globalAddressing; see programs/__sched_cpucount_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = n (size), RSI = p (set); m = memory.  Precondition:
            n < 2^60 (so the count cannot wrap).
   Output:  At the RET (0x131a56): RAX = cpucount m p n, the sum over i < n of
            the number of set bits of p[i]; memory, RSP and RBX, RBP, R12-R15
            unchanged.
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.__sched_cpucount_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi.
Open Scope N.

Definition cpucount (m p n:N) : N := N.recursion 0 (fun i c => c + popcount (m Ⓑ[p ⊕ i])) n.

(* set bits among the low j *)
Definition lowbits (b j:N) : N := N.recursion 0 (fun i c => c + N.b2n (N.testbit b i)) j.

Lemma cpucount_succ: forall m p i, cpucount m p (i + 1) = cpucount m p i + popcount (m Ⓑ[p ⊕ i]).
Proof. intros. unfold cpucount. rewrite N.add_1_r.
  rewrite (N.recursion_succ eq 0 (fun i c => c + popcount (m Ⓑ[p ⊕ i])) eq_refl); [reflexivity|].
  intros x y -> a b ->. reflexivity.
Qed.

Lemma lowbits_succ: forall b j, lowbits b (j + 1) = lowbits b j + N.b2n (N.testbit b j).
Proof. intros. unfold lowbits. rewrite N.add_1_r.
  rewrite (N.recursion_succ eq 0 (fun i c => c + N.b2n (N.testbit b i)) eq_refl); [reflexivity|].
  intros x y -> a c ->. reflexivity.
Qed.

Lemma byte_check: forall f : N -> bool, forallb f (map N.of_nat (seq 0 256)) = true ->
  forall b, b < 256 -> f b = true.
Proof.
  intros f H b B. rewrite forallb_forall in H. apply H. apply in_map_iff.
  exists (N.to_nat b). split. apply N2Nat.id. apply in_seq. lia.
Qed.

Lemma lowbits_8: forall b, b < 256 -> lowbits b 8 = popcount b.
Proof.
  intros b B. apply N.eqb_eq.
  exact (byte_check (fun b => lowbits b 8 =? popcount b) ltac:(vm_compute; reflexivity) b B).
Qed.

Lemma lowbits_le: forall b j, lowbits b j <= j.
Proof.
  intros b j. induction j using N.peano_ind. reflexivity.
  rewrite <- N.add_1_r, lowbits_succ. destruct (N.testbit b j); cbn [N.b2n]; lia.
Qed.

Lemma popcount8: forall b, b < 256 -> popcount b <= 8.
Proof. intros b B. rewrite <- lowbits_8 by exact B. apply lowbits_le. Qed.

Lemma cpucount_le: forall m p n, cpucount m p n <= 8 * n.
Proof.
  intros m p n. induction n using N.peano_ind. reflexivity.
  rewrite <- N.add_1_r, cpucount_succ.
  pose proof (popcount8 (m Ⓑ[p ⊕ n]) (getmem_bound 64 LittleE 1 _ _)). lia.
Qed.

(* the inner loop's SAR/AND step extracts bit j *)
Lemma bit_step: forall b j, b < 256 -> j < 8 ->
  ashiftr 32 ((b >> 0) mod 2^32) ((j >> 0) mod 2^8 .& 31) mod 2 = N.b2n (N.testbit b j).
Proof.
  intros b j B J.
  pose proof (byte_check (fun b => forallb (fun j => ashiftr 32 ((b >> 0) mod 2^32) ((j >> 0) mod 2^8 .& 31) mod 2 =? N.b2n (N.testbit b j))
                                   (map N.of_nat (seq 0 8))) ltac:(vm_compute; reflexivity) b B) as H.
  cbv beta in H. rewrite forallb_forall in H. apply N.eqb_eq, H. apply in_map_iff.
  exists (N.to_nat j). split. apply N2Nat.id. apply in_seq. lia.
Qed.

Definition cc_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x131a56 => true
  | _ => false end | _ => false end.

Definition cc_invs (s0:store) (m p n:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0x131a20 => Some (st V_MEM64 = m /\ st R_RDI = n /\ st R_RSI = p /\ st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st)
  | 0x131a2c => Some (exists i, i <= n /\ st R_RSI = p ⊕ i /\ st R_R8 = p ⊕ n /\ st R_RAX = cpucount m p i /\
                      st V_MEM64 = m /\ st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st)
  | 0x131a40 => Some (exists i j, i < n /\ j < 8 /\ st R_RSI = p ⊕ i /\ st R_R8 = p ⊕ n /\ st R_RDI = m Ⓑ[p ⊕ i] /\
                      st R_RCX = j /\ st R_RAX = cpucount m p i + lowbits (m Ⓑ[p ⊕ i]) j /\
                      st V_MEM64 = m /\ st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st)
  | 0x131a56 => Some (st R_RAX = cpucount m p n /\ st V_MEM64 = m /\ st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st)
  | _ => None
  end | _ => None end.

Theorem __sched_cpucount_correct:
  forall prog s0 t st' x' m p n
         (CC: prog_subset __sched_cpucount_amd64 prog)
         (ENTRY: startof t (x',st') = (Addr 0x131a20, s0))
         (MDL: models x64typctx s0)
         (MEM: s0 V_MEM64 = m) (Nn: s0 R_RDI = n) (P: s0 R_RSI = p) (NB: n < 2^60),
  satisfies_all prog (cc_invs s0 m p n) cc_exit ((x',st')::t).
Proof.
  intros prog s0 t st' x' m p n CC ENTRY MDL MEM Nn P NB.
  assert (PB: p < 2^64) by (rewrite <- P; apply (MDL R_RSI 64); reflexivity).
  eapply satisfies_all_pmono with (p1:=__sched_cpucount_amd64); [exact CC| |].
    intros a s1 t1 EXIT NOCODE. unfold cc_invs.
    repeat first
    [ reflexivity | discriminate EXIT | discriminate NOCODE
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  intros [x1 s1] t1 START. rewrite ENTRY in START.
  clear - s0 m p n MDL MEM Nn P NB PB START.
  rename t1 into t. rename s1 into st'. rename x1 into x'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. x64_step. conj_tac. apply callee_saved_eq_refl.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply __sched_cpucount_amd64.welltyped. intro MDL1.
  clear - PRE MDL1 NB PB. rename t1 into t.
  change (2^60) with 1152921504606846976 in NB.
  destruct_inv 64 PRE.
  - destruct PRE as (MEM & Nn & P & RSP & CS). repeat x64_step.
    exists 0. split. apply N.le_0_l. rewrite N.add_0_r, N.mod_small by exact PB.
    split. first [assumption | reflexivity]. split. f_equal; lia. split. reflexivity. conj_tac.
  - destruct PRE as (i & IN & RSI & R8 & RAX & MEM & RSP & CS). repeat x64_step.
    all: rewrite N.mod_small in BC by (clear - IN NB; change (2^64) with 18446744073709551616; lia).
    + apply N.eqb_eq in BC. subst n. conj_tac.
    + apply N.eqb_neq in BC. exists i, 0. split. clear - IN BC; lia. split. reflexivity. split. reflexivity. split. reflexivity.
      split. symmetry. apply getmem_mod_l. split. reflexivity. split. symmetry. apply N.add_0_r. conj_tac.
  - destruct PRE as (i & j & IN & J8 & RSI & R8 & RDI & RCX & RAX & MEM & RSP & CS).
    assert (BB: m Ⓑ[p ⊕ i] < 256) by apply (getmem_bound 64 LittleE 1).
    repeat x64_step.
    all: rewrite <- (getmem_mod_l 64 LittleE 1 m (p + i)), bit_step by assumption.
    all: rewrite <- (N.add_assoc (cpucount m p i)), <- lowbits_succ.
    all: assert (LJ: lowbits (m Ⓑ[p ⊕ i]) (j + 1) <= j + 1) by apply lowbits_le.
    all: assert (LC: cpucount m p i <= 8 * i) by apply cpucount_le.
        all: assert (T: cpucount m p i + lowbits (m Ⓑ[p ⊕ i]) (j + 1) < 18446744073709551616) by (clear - LJ LC IN J8 NB; lia).
    all: change 18446744073709551616 with (2^64) in T.
    all: rewrite (N.mod_small _ _ T).
    + apply N.eqb_eq in BC. rewrite BC. exists (i + 1). split. clear - IN; lia.
      split. f_equal. clear; lia. split. exact R8.
      split. rewrite cpucount_succ. change (7 + 1) with 8. rewrite lowbits_8 by exact BB. reflexivity. conj_tac.
    + apply N.eqb_neq in BC. exists i, (j + 1). split. exact IN. split. clear - J8 BC; lia.
      split. exact RSI. split. exact R8. split. reflexivity. split. apply N.add_comm. split. reflexivity. conj_tac.
Qed.
