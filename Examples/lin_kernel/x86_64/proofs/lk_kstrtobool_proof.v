(* kstrtobool -- Parses a boolean from the first one or two characters of s
   (Linux 6.18.67, lib/kstrtox.c, x86_64)

   SEMANTICS
   ---------
   Parses a boolean from the first one or two characters of s. e E y Y t T 1 mean true; d D
   n N f F 0 mean false; o or O followed by n/N means true and by f/F means false. Anything
   else, or s == NULL, returns -EINVAL and leaves *res untouched.

   SPECIFICATION (see ../POSTCONDITIONS.md, "kstrtobool")
   ------------------------------------------------
   kbool c0 c1 transcribes the switch statement (Some 1, Some 0 or None). If s = 0 the
   result is -EINVAL (4294967274 in eax) and memory is unchanged. Otherwise, if kbool (m[s])
   (m[s+1]) = Some v, the byte at res is set to v and rax = 0; if it is None, rax =
   4294967274 and memory is unchanged. s[1] is only read when s[0] is o or O.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol kstrtobool at 0xffffffff81626c30 (136 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_kstrtobool_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   rdi = s, rsi = res, a pointer to bool. Output: rax; memory writes the byte at res only.
   Proof:
     No loops. The only invariants are the entry state and the postcondition at the five ret
     instructions. The character classes are decided by checking all 256 byte values.
   kstrtobool_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_kstrtobool_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset lk_scan lk_bitmap.
Open Scope N.

Theorem kstrtobool_nwc: forall s2 s1, lk_kstrtobool_amd64 s1 = lk_kstrtobool_amd64 s2.
Proof. reflexivity. Qed.

Theorem kstrtobool_welltyped: welltyped_prog x64typctx lk_kstrtobool_amd64.
Proof. exact welltyped. Qed.

Theorem kstrtobool_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_kstrtobool_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* the switch of lib/kstrtox.c kstrtobool: Some 1 for true, Some 0 for false, None for -EINVAL *)
Definition kbool (c0 c1:N) : option N :=
  if (c0 =? 101) || (c0 =? 69) || (c0 =? 121) || (c0 =? 89) || (c0 =? 116) || (c0 =? 84) || (c0 =? 49) then Some 1        (* e E y Y t T 1 *)
  else if (c0 =? 100) || (c0 =? 68) || (c0 =? 110) || (c0 =? 78) || (c0 =? 102) || (c0 =? 70) || (c0 =? 48) then Some 0   (* d D n N f F 0 *)
  else if (c0 =? 111) || (c0 =? 79) then                                                       (* o O *)
    (if (c1 =? 110) || (c1 =? 78) then Some 1 else if (c1 =? 102) || (c1 =? 70) then Some 0 else None)
  else None.

Definition kstrtobool_post (m:memory) s res (mem':memory) rax :=
  s = 0 /\ rax = 4294967274 /\ mem' = m \/
  s <> 0 /\ ((exists v, kbool (m Ⓑ[s]) (m Ⓑ[s + 1]) = Some v /\ rax = 0 /\ mem' = m [Ⓑ res := v]) \/
             kbool (m Ⓑ[s]) (m Ⓑ[s + 1]) = None /\ rax = 4294967274 /\ mem' = m).


Lemma byte_in c: c < 256 -> In c (map N.of_nat (seq 0 256)).
Proof.
  intros. apply in_map_iff. exists (N.to_nat c). split. apply N2Nat.id. apply in_seq. lia.
Qed.

Ltac kcase d KB :=
  first [ exfalso; match goal with H: _ |- _ => vm_compute in H; (discriminate H || exact (H eq_refl)) end
        | unfold kbool in KB; cbn in KB;
          repeat (match type of KB with context[d =? ?y] => destruct (N.eqb_spec d y) end; cbn in KB);
          first [ discriminate KB | injection KB as <-; reflexivity | exfalso; lia ] ].

Ltac kfin m s :=
  unfold kstrtobool_post; split; [|reflexivity];
  rewrite (N.add_comm s 1);
  set (c := m Ⓑ[s]) in *; set (d := m Ⓑ[1 + s]) in *;
  assert (HC: c < 256) by apply (getmem_bound 64 LittleE 1);
  clearbody c d;
  first [ left; split; [assumption|split; reflexivity]
        | right; split; [assumption|];
          destruct (kbool c d) as [v|] eqn:KB;
          [ first [ left; exists v; split; [reflexivity|split;[reflexivity|]];
                    match goal with |- _ [Ⓑ _ := ?w] = _ => enough (v = w) by (subst; reflexivity) end
                  | exfalso ]
          | first [ right; split; [reflexivity|split;reflexivity] | exfalso ] ];
          apply byte_in in HC; vm_compute in HC;
          repeat (destruct HC as [<-|HC]; [kcase d KB|]); destruct HC ].

Definition kstrtobool_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81626c7f | 0xffffffff81626c8f | 0xffffffff81626ca3 | 0xffffffff81626cad | 0xffffffff81626cb7 => true
  | _ => false
  end | _ => false end.

Definition kstrtobool_invs (m s res rsp:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0xffffffff81626c30 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSI = res /\ st R_RSP = rsp)
  | 0xffffffff81626c7f | 0xffffffff81626c8f | 0xffffffff81626ca3 | 0xffffffff81626cad | 0xffffffff81626cb7 =>
       Some (kstrtobool_post m s res (st V_MEM64) (st R_RAX) /\ st R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem kstrtobool_correct_lift:
  forall st t st' x' m s res rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81626c30,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (R: st R_RSI = res) (RSP: st R_RSP = rsp),
  satisfies_all lk_kstrtobool_amd64 (kstrtobool_invs m s res rsp) kstrtobool_exit ((x',st')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  destruct PRE as [MEM [S [R RSP]]].
  repeat x64_step; scan_subst; scan_bc.
  all: kfin m s.
Qed.

Theorem kstrtobool_correct:
  forall prog (SUB: lk_kstrtobool_amd64 ⊆2 prog)
         st t st' x' m s res rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81626c30,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (R: st R_RSI = res) (RSP: st R_RSP = rsp),
  satisfies_all prog (kstrtobool_invs m s res rsp) kstrtobool_exit ((x',st')::t).
Proof. intros. lift_to_prog lk_kstrtobool_amd64 kstrtobool_invs kstrtobool_correct_lift. Qed.
