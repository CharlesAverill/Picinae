(* mac_pton -- Parses a MAC address string
   (Linux 6.18.67, lib/net_utils.c:8, x86_64)

   SEMANTICS
   ---------
   Parses a MAC address string. mac_pton(s, mac) returns false if strnlen(s, 17) < 17. It
   then checks that s has the form xx:xx:xx:xx:xx:xx (six pairs of isxdigit bytes, separated
   by ':'), returning false without writing anything otherwise. Only then does it write
   mac[i] = hex_to_bin(s[3i]) << 4 | hex_to_bin(s[3i+1]) for i < 6 and return true. It calls
   strnlen once and hex_to_bin twelve times.

   SPECIFICATION (see ../POSTCONDITIONS.md, "mac_pton")
   ----------------------------------------------
   No kernel-doc. The source comment says the result is not dirtied unless the string is a
   valid MAC. Proved (mac_post): either mac_valid m s (grp_ok for all six groups), RAX = 1
   and mac[j] = 16*hex(s[3j]) + hex(s[3j+1]) for j < 6, with every other non-stack byte
   unchanged; or the string is not valid, RAX = 0 and only the stack changed. Composed with
   the strnlen and hex_to_bin proofs through call_leaf_ni over the three-way program
   mac_code.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol mac_pton at 0xffffffff81673350 (164 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_mac_pton_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   RDI = s, RSI = mac; result in RAX. Pre: s + 18 < 2^64, mac + 6 < 2^64, ctype_x m (the
   _D|_X bits 0x44 of _ctype mark exactly the hex digits); s[0,17), mac[0,6) and the 40
   bytes below rsp pairwise disjoint; _ctype disjoint from the stack. Callee-saved RBX, RBP,
   R12, R13 are restored.
   Proof:
     3350 entry; 3361 the CALL to strnlen; 3385 validation loop (group i); 33ca and 33d5 the
     two CALLs to hex_to_bin for byte i (conversion loop cutpoints); exits 33b9 and 33f3
     (the RETs).
   mac_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_mac_pton_amd64 lk_strnlen_amd64 lk_hex_to_bin_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List FunctionalExtensionality.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common amd64_cstring.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_compose lk_strnlen_proof lk_hex_to_bin_proof lk_skip_spaces_proof.
Open Scope N.


Definition mac_code := updateall2 (updateall2 lk_mac_pton_amd64 lk_strnlen_amd64) lk_hex_to_bin_amd64.

Lemma mac_disj2: forall s a, updateall2 lk_mac_pton_amd64 lk_strnlen_amd64 s a <> None -> lk_hex_to_bin_amd64 s a = None.
Proof.
  intros s a H. destruct (lk_hex_to_bin_amd64 s a) eqn:E; [|reflexivity]. exfalso. apply H. clear H. revert E.
  unfold lk_hex_to_bin_amd64.
  repeat first [ discriminate | match goal with |- context [match ?n with _ => _ end] => destruct n end ];
  intros; reflexivity.
Qed.

Lemma mac_sub_strnlen: prog_subset lk_strnlen_amd64 mac_code.
Proof. eapply prog_subset_trans. apply prog_subset_updateall2. apply cb_subset, mac_disj2. Qed.

Lemma mac_sub_htb: prog_subset lk_hex_to_bin_amd64 mac_code.
Proof. apply prog_subset_updateall2. Qed.

Theorem mac_nwc: forall s2 s1, mac_code s1 = mac_code s2.
Proof. reflexivity. Qed.

Theorem mac_welltyped: welltyped_prog x64typctx mac_code.
Proof.
  apply cb_welltyped; [apply cb_welltyped; [exact lk_mac_pton_amd64.welltyped | exact strnlen_welltyped] | exact hex_to_bin_welltyped].
Qed.

Theorem mac_preserves_callee_saved:
  forall v, In v [R_R14; R_R15] ->
  forall_endstates mac_code (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* isxdigit: '0'-'9', 'a'-'f', 'A'-'F' *)
Definition is_xdigit (b:N) := ((48 <=? b) && (b <=? 57)) || ((97 <=? b) && (b <=? 102)) || ((65 <=? b) && (b <=? 70)).
(* the _D|_X bits (0x44) of _ctype[b] mark exactly the hex digits (lib/ctype.c) *)
Definition ctype_x (m:memory) := forall b, b < 256 -> (N.land (m Ⓑ[ctype_tab + b]) 68 =? 0) = negb (is_xdigit b).

(* group i of "xx:xx:xx:xx:xx:xx": two hex digits, then ':' unless it is the last group *)
Definition grp_ok (m:memory) s i := is_xdigit (m Ⓑ[s + 3*i]) = true /\ is_xdigit (m Ⓑ[s + (3*i+1)]) = true /\
  (i < 5 -> m Ⓑ[s + (3*i+2)] = 58).
Definition mac_valid (m:memory) s := forall i, i < 6 -> grp_ok m s i.

(* byte i of the result *)
Definition mv (m:memory) s i := 16 * hex_to_bin_spec (m Ⓑ[s + 3*i]) + hex_to_bin_spec (m Ⓑ[s + (3*i+1)]).

Section Spec.
Variables (m:memory) (s mac rsp r13 r12 rbp rbx:N).

Definition Mpush := m [Ⓠ rsp ⊖ 8 := r13] [Ⓠ rsp ⊖ 16 := r12] [Ⓠ rsp ⊖ 24 := rbp] [Ⓠ rsp ⊖ 32 := rbx].
Definition Mv := Mpush [Ⓠ rsp ⊖ 40 := 0xffffffff81673366].

(* memory during the conversion loop: bytes mac[0, i) written, all else but the stack as in m *)
Definition MP (M:memory) i :=
  (forall j, j < i -> M Ⓑ[mac + j] = mv m s j) /\
  (forall a, ~ overlap 64 a 1 mac i -> ~ overlap 64 a 1 (rsp ⊖ 40) 40 -> M Ⓑ[a] = m Ⓑ[a]) /\
  M Ⓠ[rsp ⊖ 8] = r13 /\ M Ⓠ[rsp ⊖ 16] = r12 /\ M Ⓠ[rsp ⊖ 24] = rbp /\ M Ⓠ[rsp ⊖ 32] = rbx.

(* mac_pton(s, mac): true and mac[0..6) written iff s starts with a valid MAC address *)
Definition mac_post (mem:memory) rax :=
  (mac_valid m s /\ rax = 1 /\ (forall j, j < 6 -> mem Ⓑ[mac + j] = mv m s j) /\
     (forall a, ~ overlap 64 a 1 mac 6 -> ~ overlap 64 a 1 (rsp ⊖ 40) 40 -> mem Ⓑ[a] = m Ⓑ[a])) \/
  (~ mac_valid m s /\ rax = 0 /\ (forall a, ~ overlap 64 a 1 (rsp ⊖ 40) 40 -> mem Ⓑ[a] = m Ⓑ[a])).
End Spec.

Ltac bools := repeat match goal with
  | H: (_ <? _) = true |- _ => apply N.ltb_lt in H | H: (_ <? _) = false |- _ => apply N.ltb_ge in H
  | H: (_ <=? _) = true |- _ => apply N.leb_le in H | H: (_ <=? _) = false |- _ => apply N.leb_gt in H
  | H: (_ =? _) = true |- _ => apply N.eqb_eq in H | H: (_ =? _) = false |- _ => apply N.eqb_neq in H end.

Lemma nov_pre: forall p n q k j, ~ overlap 64 p n q k -> j < n -> ~ overlap 64 (p + j) 1 q k.
Proof.
  intros p n q k j NO J [x [y [X [Y E]]]]. apply NO. exists (j+x), y. split. lia. split. exact Y.
  rewrite <- E. f_equal. lia.
Qed.

Lemma nov_shrink: forall a la b lb n, ~ overlap 64 a la b lb -> n <= lb -> ~ overlap 64 a la b n.
Proof. intros a la b lb n NO H [i [j [I [J E]]]]. apply NO. exists i, j. split. exact I. split. lia. exact E. Qed.

Lemma nov_sub_r: forall a la b lb o n, ~ overlap 64 a la b lb -> o + n <= lb -> ~ overlap 64 a la (b ⊕ o) n.
Proof.
  intros a la b lb o n NO H [i [j [I [J E]]]]. apply NO. exists i, (o+j). split. exact I. split. lia.
  rewrite E. rewrite N.add_mod_idemp_l by discriminate. f_equal. lia.
Qed.

Lemma nov_stk: forall a la rsp o, rsp < 2^64 -> 8 <= o <= 40 -> ~ overlap 64 a la (rsp ⊖ 40) 40 -> ~ overlap 64 a la (rsp ⊖ o) 8.
Proof.
  intros a la rsp o RB O NO. replace (rsp ⊖ o) with ((rsp ⊖ 40) ⊕ (40 - o)) by (clear - RB O; mlia).
  apply nov_sub_r with (lb:=40). exact NO. lia.
Qed.

Lemma nov_ij: forall p n i j, p + n < 2^64 -> i < n -> j < n -> i <> j -> ~ overlap 64 (p + i) 1 (p + j) 1.
Proof.
  intros p n i j PB I J NE [x [y [X [Y E]]]]. apply NE. assert (x = 0) by lia. assert (y = 0) by lia. subst x y.
  rewrite !N.add_0_r in E. rewrite !N.mod_small in E by lia. lia.
Qed.

Lemma ov_split: forall a p i, ~ overlap 64 a 1 p (i+1) -> ~ overlap 64 a 1 p i /\ ~ overlap 64 a 1 (p + i) 1.
Proof.
  intros a p i NO. split; intros [x [y [X [Y E]]]]; apply NO.
  exists x, y. split. exact X. split. lia. exact E.
  assert (y = 0) by lia. subst y. exists x, i. split. exact X. split. lia. rewrite E. f_equal. lia.
Qed.

Lemma nov_ct: forall a n b, ~ overlap 64 ctype_tab 256 a n -> b < 256 -> ~ overlap 64 (ctype_tab + b) 1 a n.
Proof.
  intros a n b NO B [i [k [I [K E]]]]. apply NO. exists (b+i), k. split. lia. split. exact K.
  rewrite <- E. f_equal. lia.
Qed.

Lemma ctxb: forall (M:memory) a, ctype_x M -> (N.land (M Ⓑ[msub 64 (M Ⓑ[a]) 2112322016]) 68 =? 0) = negb (is_xdigit (M Ⓑ[a])).
Proof. intros M a CT. rewrite ct_addr. apply CT, (getmem_bound _ _ 1 _ _). Qed.

Lemma lt16: forall a, a < 16 -> a = 0 \/ a = 1 \/ a = 2 \/ a = 3 \/ a = 4 \/ a = 5 \/ a = 6 \/ a = 7 \/ a = 8 \/
  a = 9 \/ a = 10 \/ a = 11 \/ a = 12 \/ a = 13 \/ a = 14 \/ a = 15.
Proof. intros. lia. Qed.

Lemma hex16: forall b, is_xdigit b = true -> hex_to_bin_spec b < 16.
Proof.
  intros b X. unfold is_xdigit in X. unfold hex_to_bin_spec.
  destruct (48 <=? b) eqn:A; destruct (b <=? 57) eqn:B; simpl in *;
  destruct (97 <=? b) eqn:C; destruct (b <=? 102) eqn:D; simpl in *;
  destruct (65 <=? b) eqn:E; destruct (b <=? 70) eqn:F; simpl in *; bools; try discriminate; lia.
Qed.

Lemma nz_xd: forall b, is_xdigit b = true -> b <> 0.
Proof. intros b X Z. subst b. discriminate X. Qed.

Lemma valid_nz: forall m s, mac_valid m s -> forall j, j < 17 -> m Ⓑ[s + j] <> 0.
Proof.
  intros m s V j J Z. pose proof (N.div_mod j 3 ltac:(discriminate)) as DM.
  assert (Q: j / 3 < 6) by (apply N.div_lt_upper_bound; lia).
  assert (R: j mod 3 < 3) by (apply N.mod_lt; discriminate).
  destruct (V (j/3) Q) as [A [B C]].
  assert (j mod 3 = 0 \/ j mod 3 = 1 \/ j mod 3 = 2) as [R0|[R1|R2]] by lia.
  - replace (s + 3 * (j/3)) with (s + j) in A by lia. exact (nz_xd _ A Z).
  - replace (s + (3 * (j/3) + 1)) with (s + j) in B by lia. exact (nz_xd _ B Z).
  - replace (s + (3 * (j/3) + 2)) with (s + j) in C by lia. rewrite Z in C. discriminate C. lia.
Qed.

Lemma mv_lt: forall m s i, mac_valid m s -> i < 6 -> mv m s i < 256.
Proof.
  intros m s i V I. destruct (V i I) as [A [B _]]. apply hex16 in A, B. unfold mv. lia.
Qed.

Lemma comb: forall a b, a < 16 -> b < 16 -> N.lor (N.shiftl a 4) b = 16 * a + b.
Proof. intros a b A B. apply lt16 in A. apply lt16 in B. intuition (subst; reflexivity). Qed.

Ltac sp_simpl := repeat match goal with
  | H: negb _ = true |- _ => apply Bool.negb_true_iff in H
  | H: negb _ = false |- _ => apply Bool.negb_false_iff in H end.

Definition mac_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff816733b9 | 0xffffffff816733f3 => true
  | _ => false
  end | _ => false end.

Definition mac_invs (m s mac rsp rbx rbp r12 r13:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0xffffffff81673350 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSI = mac /\ st R_RSP = rsp /\
                            st R_RBX = rbx /\ st R_RBP = rbp /\ st R_R12 = r12 /\ st R_R13 = r13)
  | 0xffffffff81673361 => Some (st V_MEM64 = Mpush m rsp r13 r12 rbp rbx /\ st R_RDI = s /\ st R_RSI = 17 /\
                            st R_R12 = s /\ st R_R13 = mac /\ st R_RSP = rsp ⊖ 32)
  | 0xffffffff81673385 => Some (st V_MEM64 = Mv m rsp r13 r12 rbp rbx /\ st R_R12 = s /\ st R_RBP = s /\
                            st R_R13 = mac /\ st R_RSP = rsp ⊖ 32 /\
                            exists i, i <= 5 /\ st R_RAX = s ⊕ (3*i) /\ st R_RDX = i /\
                              (forall j, j < i -> grp_ok m s j) /\ is_xdigit (m Ⓑ[s + 3*i]) = true)
  | 0xffffffff816733ca => Some (st R_R12 = s ⊕ 18 /\ st R_RSP = rsp ⊖ 32 /\ mac_valid m s /\
                            exists i, i < 6 /\ st R_RBP = s ⊕ (3*i+3) /\ st R_R13 = mac ⊕ (i+1) /\
                              st R_RDI = m Ⓑ[s + 3*i] /\ MP m s mac rsp r13 r12 rbp rbx (st V_MEM64) i)
  | 0xffffffff816733d5 => Some (st R_R12 = s ⊕ 18 /\ st R_RSP = rsp ⊖ 32 /\ mac_valid m s /\
                            exists i, i < 6 /\ st R_RBP = s ⊕ (3*i+3) /\ st R_R13 = mac ⊕ (i+1) /\
                              st R_RBX = hex_to_bin_spec (m Ⓑ[s + 3*i]) /\
                              st R_RDI = m Ⓑ[s + (3*i+1)] /\ MP m s mac rsp r13 r12 rbp rbx (st V_MEM64) i)
  | 0xffffffff816733b9 | 0xffffffff816733f3 =>
      Some (mac_post m s mac rsp (st V_MEM64) (st R_RAX) /\ st R_RSP = rsp /\
            st R_RBX = rbx /\ st R_RBP = rbp /\ st R_R12 = r12 /\ st R_R13 = r13)
  | _ => None
  end | _ => None end.

Theorem mac_correct_lift:
  forall st t st' x' m s mac rsp rbx rbp r12 r13
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81673350,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (RDI: st R_RDI = s) (RSI: st R_RSI = mac) (RSP: st R_RSP = rsp)
         (RBX: st R_RBX = rbx) (RBP: st R_RBP = rbp) (R12: st R_R12 = r12) (R13: st R_R13 = r13)
         (SB: s + 18 < 2^64) (MB: mac + 6 < 2^64) (CX: ctype_x m)
         (NSM: ~ overlap 64 s 17 mac 6) (NSS: ~ overlap 64 s 17 (rsp ⊖ 40) 40)
         (NMS: ~ overlap 64 mac 6 (rsp ⊖ 40) 40) (NCK: ~ overlap 64 ctype_tab 256 (rsp ⊖ 40) 40),
  satisfies_all mac_code (mac_invs m s mac rsp rbx rbp r12 r13) mac_exit ((x',st')::t).
Proof.
  intros.
  assert (RB: rsp < 2^64) by (rewrite <- RSP; apply (MDL R_RSP 64); reflexivity).
  assert (R13B: r13 < 2^64) by (rewrite <- R13; apply (MDL R_R13 64); reflexivity).
  assert (R12B: r12 < 2^64) by (rewrite <- R12; apply (MDL R_R12 64); reflexivity).
  assert (RBPB: rbp < 2^64) by (rewrite <- RBP; apply (MDL R_RBP 64); reflexivity).
  assert (RBXB: rbx < 2^64) by (rewrite <- RBX; apply (MDL R_RBX 64); reflexivity).
  assert (NSj: forall j, j < 17 -> ~ overlap 64 (s + j) 1 (rsp ⊖ 40) 40) by (intros; apply nov_pre with (n:=17); assumption).
  assert (NS0: ~ overlap 64 s 1 (rsp ⊖ 40) 40) by (rewrite <- (N.add_0_r s); apply NSj; lia).
  assert (VB: forall a, ~ overlap 64 a 1 (rsp ⊖ 40) 40 -> Mv m rsp r13 r12 rbp rbx Ⓑ[a] = m Ⓑ[a]).
  { intros a NO. unfold Mv, Mpush.
    rewrite !getmem_noverlap by (apply nov_stk; [assumption|lia|assumption]). reflexivity. }
  assert (VCX: ctype_x (Mv m rsp r13 r12 rbp rbx)).
  { intros b B. rewrite VB. apply CX, B. apply nov_ct; assumption. }
  assert (VSL: Mv m rsp r13 r12 rbp rbx Ⓠ[rsp ⊖ 8] = r13 /\ Mv m rsp r13 r12 rbp rbx Ⓠ[rsp ⊖ 16] = r12 /\
               Mv m rsp r13 r12 rbp rbx Ⓠ[rsp ⊖ 24] = rbp /\ Mv m rsp r13 r12 rbp rbx Ⓠ[rsp ⊖ 32] = rbx).
  { unfold Mv, Mpush. repeat split;
    repeat first [ rewrite getmem_setmem by lia; apply N.mod_small; assumption
                 | rewrite getmem_noverlap by (intros [a [b [A [B E]]]]; clear - A B E RB; mlia) ]. }
  assert (VSL': Mv m rsp r13 r12 rbp rbx Ⓠ[8 + (rsp ⊖ 40)] = rbx /\ Mv m rsp r13 r12 rbp rbx Ⓠ[16 + (rsp ⊖ 40)] = rbp /\
                Mv m rsp r13 r12 rbp rbx Ⓠ[24 + (rsp ⊖ 40)] = r12 /\ Mv m rsp r13 r12 rbp rbx Ⓠ[32 + (rsp ⊖ 40)] = r13).
  { destruct VSL as [V8 [V16 [V24 V32]]].
    split; [|split; [|split]];
    [ rewrite <- (getmem_mod_l _ _ _ _ (8 + (rsp ⊖ 40))); replace ((8 + (rsp ⊖ 40)) mod 2^64) with (rsp ⊖ 32) by (clear - RB; mlia); exact V32
    | rewrite <- (getmem_mod_l _ _ _ _ (16 + (rsp ⊖ 40))); replace ((16 + (rsp ⊖ 40)) mod 2^64) with (rsp ⊖ 24) by (clear - RB; mlia); exact V24
    | rewrite <- (getmem_mod_l _ _ _ _ (24 + (rsp ⊖ 40))); replace ((24 + (rsp ⊖ 40)) mod 2^64) with (rsp ⊖ 16) by (clear - RB; mlia); exact V16
    | rewrite <- (getmem_mod_l _ _ _ _ (32 + (rsp ⊖ 40))); replace ((32 + (rsp ⊖ 40)) mod 2^64) with (rsp ⊖ 8) by (clear - RB; mlia); exact V8 ]. }
  assert (MPsl: forall M i, MP m s mac rsp r13 r12 rbp rbx M i ->
                 M Ⓠ[8 + (rsp ⊖ 40)] = rbx /\ M Ⓠ[16 + (rsp ⊖ 40)] = rbp /\ M Ⓠ[24 + (rsp ⊖ 40)] = r12 /\ M Ⓠ[32 + (rsp ⊖ 40)] = r13).
  { intros M i [_ [_ [V8 [V16 [V24 V32]]]]].
    split; [|split; [|split]];
    [ rewrite <- (getmem_mod_l _ _ _ _ (8 + (rsp ⊖ 40))); replace ((8 + (rsp ⊖ 40)) mod 2^64) with (rsp ⊖ 32) by (clear - RB; mlia); exact V32
    | rewrite <- (getmem_mod_l _ _ _ _ (16 + (rsp ⊖ 40))); replace ((16 + (rsp ⊖ 40)) mod 2^64) with (rsp ⊖ 24) by (clear - RB; mlia); exact V24
    | rewrite <- (getmem_mod_l _ _ _ _ (24 + (rsp ⊖ 40))); replace ((24 + (rsp ⊖ 40)) mod 2^64) with (rsp ⊖ 16) by (clear - RB; mlia); exact V16
    | rewrite <- (getmem_mod_l _ _ _ _ (32 + (rsp ⊖ 40))); replace ((32 + (rsp ⊖ 40)) mod 2^64) with (rsp ⊖ 8) by (clear - RB; mlia); exact V8 ]. }
  assert (MPstk: forall M i v, i <= 6 -> MP m s mac rsp r13 r12 rbp rbx M i -> MP m s mac rsp r13 r12 rbp rbx (M [Ⓠ rsp ⊖ 40 := v]) i).
  { intros M i v I [A [B [C1 [C2 [C3 C4]]]]]. split; [|split; [|split; [|split; [|split]]]].
    - intros j J. rewrite getmem_noverlap. apply A, J. apply nov_shrink with (lb:=40). apply nov_pre with (n:=6). exact NMS. lia. lia.
    - intros a N1 N2. rewrite getmem_noverlap. apply B; assumption. apply nov_shrink with (lb:=40). exact N2. lia.
    - rewrite getmem_noverlap. exact C1. intros [a [b [A' [B' E]]]]; clear - A' B' E RB; mlia.
    - rewrite getmem_noverlap. exact C2. intros [a [b [A' [B' E]]]]; clear - A' B' E RB; mlia.
    - rewrite getmem_noverlap. exact C3. intros [a [b [A' [B' E]]]]; clear - A' B' E RB; mlia.
    - rewrite getmem_noverlap. exact C4. intros [a [b [A' [B' E]]]]; clear - A' B' E RB; mlia. }
  assert (MPs: forall M i j, MP m s mac rsp r13 r12 rbp rbx M i -> i <= 6 -> j < 17 -> M Ⓑ[s + j] = m Ⓑ[s + j]).
  { intros M i j [_ [B _]] I J. apply B; [|apply NSj, J]. intro H. apply NSM. destruct H as [x [y [X [Y E]]]].
    exists (j+x), y. split. lia. split. lia. rewrite <- E. f_equal. lia. }
  assert (MP0: MP m s mac rsp r13 r12 rbp rbx (Mv m rsp r13 r12 rbp rbx) 0).
  { split; [intros j J; lia|split; [intros a _ N2; apply VB, N2|exact VSL]]. }
  assert (MPw: forall M i, mac_valid m s -> i < 6 -> MP m s mac rsp r13 r12 rbp rbx M i ->
                 MP m s mac rsp r13 r12 rbp rbx (M [Ⓑ mac + i := mv m s i]) (i+1)).
  { intros M i V I [A [B [C1 [C2 [C3 C4]]]]]. split; [|split; [|split; [|split; [|split]]]].
    - intros j J. destruct (N.eq_dec j i) as [->|NE].
      rewrite getmem_setmem by lia. apply N.mod_small. apply mv_lt; assumption.
      rewrite getmem_noverlap. apply A. lia. apply nov_ij with (n:=6); lia.
    - intros a N1 N2. apply ov_split in N1. destruct N1 as [N1 N3]. rewrite getmem_noverlap by exact N3. apply B; assumption.
    - rewrite getmem_noverlap. exact C1. intro H. apply overlap_symmetry in H. revert H.
      apply nov_stk; [assumption|lia|]. intro H. apply NMS. destruct H as [x [y [X [Y E]]]]. exists (i+x), y. split. lia. split. exact Y. rewrite <- E. f_equal. lia.
    - rewrite getmem_noverlap. exact C2. intro H. apply overlap_symmetry in H. revert H.
      apply nov_stk; [assumption|lia|]. intro H. apply NMS. destruct H as [x [y [X [Y E]]]]. exists (i+x), y. split. lia. split. exact Y. rewrite <- E. f_equal. lia.
    - rewrite getmem_noverlap. exact C3. intro H. apply overlap_symmetry in H. revert H.
      apply nov_stk; [assumption|lia|]. intro H. apply NMS. destruct H as [x [y [X [Y E]]]]. exists (i+x), y. split. lia. split. exact Y. rewrite <- E. f_equal. lia.
    - rewrite getmem_noverlap. exact C4. intro H. apply overlap_symmetry in H. revert H.
      apply nov_stk; [assumption|lia|]. intro H. apply NMS. destruct H as [x [y [X [Y E]]]]. exists (i+x), y. split. lia. split. exact Y. rewrite <- E. f_equal. lia. }
  apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply mac_welltyped. intro MDL1.
  clear - PRE MDL1 SB MB CX NSM NSS NMS NCK RB R13B R12B RBPB RBXB NSj NS0 VB VCX VSL VSL' MPsl MPstk MPs MP0 MPw. rename t1 into t.
  destruct_inv 64 PRE.
  { destruct PRE as [MEM [RDI [RSI [RSP [RBX [RBP [R12 R13]]]]]]].
    repeat x64_step. split; [unfold Mpush; reflexivity|repeat split]. }
  { destruct PRE as [MEM [RDI [RSI [R12 [R13 RSP]]]]].
    x64_step.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s3 := S) end.
    apply (models_after_steps _ _ _ _ _ s3 nil _ s1 _ MDL1 mac_welltyped). intro MDL3.
    assert (S3M: s3 V_MEM64 = Mv m rsp r13 r12 rbp rbx).
    { unfold s3. repeat first [rewrite update_updated | rewrite update_frame by discriminate]. try rewrite MEM. try unfold Mv.
      f_equal; try (rewrite ?RSP; mlia). }
    assert (S3R: s3 R_RSP = rsp ⊖ 40).
    { unfold s3. repeat first [rewrite update_updated | rewrite update_frame by discriminate]; try (rewrite ?RSP; mlia). }
    assert (S3R12: s3 R_R12 = s) by (unfold s3; rewrite !update_frame by discriminate; exact R12).
    assert (S3R13: s3 R_R13 = mac) by (unfold s3; rewrite !update_frame by discriminate; exact R13).
    eapply (call_leaf_ni mac_code lk_strnlen_amd64 _ _
              (frame_invs [V_MEM64; R_R12; R_R13] s3 (strnlen_invs (s3 V_MEM64) s 17 (s3 R_RSP))) strnlen_exit).
    - exact mac_sub_strnlen.
    - intros x st t' EXIT NOCODE. unfold frame_invs.
      assert (G: strnlen_invs (s3 V_MEM64) s 17 (s3 R_RSP) ((Addr x,st)::t') = None).
      { unfold strnlen_invs. unfold lk_strnlen_amd64 in NOCODE.
        repeat first
        [ reflexivity | discriminate EXIT | discriminate NOCODE
        | match goal with |- context [match ?n with _ => _ end] => destruct n end ]. }
      rewrite G. reflexivity.
    - apply satisfies_all_frame.
      + intros v IN'. repeat destruct IN' as [<-|IN']; [prove_noassign..|destruct IN'].
      + intros t' [x'' s''] START. eapply strnlen_correct_lift. exact START. exact MDL3. reflexivity. exact RDI. exact RSI. reflexivity.
    - intros x st t' NC. unfold mac_invs, mac_exit. unfold lk_strnlen_amd64 in NC.
      repeat first
      [ split | reflexivity | (exfalso; apply NC; reflexivity)
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    - intros [[x|i'] st] t'; reflexivity.
    - intros [[x|i'] st] t'; reflexivity.
    - intros x st t' X. unfold strnlen_exit in X. addr_cases X; discriminate.
    - split; reflexivity.
    - intros. split; reflexivity.
    - intros a' s' t2 ENTRY' UT PRE.
      unfold get_postcondition in PRE.
      destruct (strnlen_exit _) eqn:EX; [|destruct PRE].
      unfold strnlen_exit in EX. addr_cases EX.
      all: simpl in PRE; destruct PRE as [[RAX' RSP'] FR].
      all: pose proof (FR V_MEM64 (or_introl eq_refl)) as MEM';
           pose proof (FR R_R12 (or_intror (or_introl eq_refl))) as R12';
           pose proof (FR R_R13 (or_intror (or_intror (or_introl eq_refl)))) as R13'; clear FR.
      all: rewrite S3R12 in R12'; rewrite S3R13 in R13'.
      all: assert (RA: s3 V_MEM64 Ⓠ[s3 R_RSP] = 0xffffffff81673366)
             by (rewrite S3M, S3R; try unfold Mv; rewrite getmem_setmem by lia; reflexivity).
      all: x64_step; rewrite ?RA; repeat x64_step.
      all: rewrite ?S3M, ?S3R in *.
      all: rewrite ?ctxb in * by exact VCX.
      all: sp_simpl.
      all: rewrite ?(VB s) in * by exact NS0.
      all: rewrite N.mod_small in BC by (apply N.le_lt_trans with 17; [apply RAX'|reflexivity]).
      all: bools.
      all: first
      [ solve [ split; [right; split; [ intro V; destruct RAX' as [L [NZ [E|E]]]; [lia|];
                                        apply (valid_nz m s V (s' R_RAX)); [lia|];
                                        rewrite (N.mod_small (s + s' R_RAX)) in E by lia; rewrite VB in E by (apply NSj; lia); exact E
                                      | split; [reflexivity|exact VB]]
                      | split; [clear - RB; mlia|exact VSL']] ]
      | solve [ split; [right; split; [ intro V; destruct (V 0 ltac:(lia)) as [X _]; rewrite N.mul_0_r, N.add_0_r in X; congruence
                                      | split; [reflexivity|exact VB]]
                      | split; [clear - RB; mlia|exact VSL']] ]
      | solve [ split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [assumption|]; split; [clear - RB; mlia|];
                exists 0; split; [lia|]; split; [rewrite N.mul_0_r, N.add_0_r, N.mod_small by lia; reflexivity|];
                split; [reflexivity|]; split; [intros j J; lia | rewrite N.mul_0_r, N.add_0_r; exact BC0] ] ]. }
  { destruct PRE as [MEM [R12 [RBP [R13 [RSP [i [IL [RAX [RDX [GO XD]]]]]]]]]].
    repeat x64_step.
    all: try replace (1 + s + 3*i) with (s + (3*i+1)) in * by lia.
    all: try replace (2 + s + 3*i) with (s + (3*i+2)) in * by lia.
    all: try replace (3 + s + 3*i) with (s + (3*i+3)) in * by lia.
    all: rewrite ?ctxb in * by exact VCX.
    all: sp_simpl.
    all: rewrite ?VB in * by (apply NSj; lia).
    all: bools.
    all: try rewrite N.mod_small in BC0 by lia.
    all: try (destruct VSL as [V8 [V16 [V24 V32]]]).
    all: try first
    [ (* s[3i+1] not a hex digit *)
      solve [ split; [right; split; [intro V; destruct (V i ltac:(lia)) as [_ [X _]]; congruence | split; [reflexivity|exact VB]]
                    | repeat split; assumption ] ]
    | (* ':' missing *)
      solve [ split; [right; split; [intro V; destruct (V i ltac:(lia)) as [_ [_ X]]; apply BC1, X; lia | split; [reflexivity|exact VB]]
                    | repeat split; assumption ] ]
    | (* s[3i+3] not a hex digit *)
      solve [ split; [right; split; [intro V; destruct (V (i+1) ltac:(lia)) as [X _];
                                     replace (s + 3*(i+1)) with (s + (3*i+3)) in X by lia; congruence | split; [reflexivity|exact VB]]
                    | repeat split; assumption ] ]
    | (* next group *)
      solve [ split; [reflexivity|]; split; [assumption|]; split; [assumption|]; split; [assumption|]; split; [assumption|];
              exists (i+1); split; [lia|]; split; [f_equal; lia|]; split; [apply N.mod_small; lia|];
              split; [ intros j J; destruct (N.eq_dec j i) as [->|NE]; [split; [exact XD|split; [exact BC|intro; exact BC1]] | apply GO; lia]
                     | replace (s + 3*(i+1)) with (s + (3*i+3)) by lia; exact BC2 ] ]
    | (* all six groups checked: start converting *)
      solve [ subst i; split; [reflexivity|]; split; [assumption|];
              split; [ intros j J; destruct (N.eq_dec j 5) as [->|NE]; [split; [exact XD|split; [exact BC|intro; lia]] | apply GO; lia] |];
              exists 0; split; [lia|]; split; [f_equal; lia|]; split; [f_equal; lia|];
              split; [rewrite VB by exact NS0; f_equal; lia | exact MP0] ] ].
    1: { rewrite BC0 in XD, BC, GO. split; [reflexivity|]. split; [assumption|]. split.
         { intros j J; destruct (N.eq_dec j 5) as [->|NE]; [split; [exact XD|split; [exact BC|intro; lia]] | apply GO; lia]. }
         exists 0. split; [lia|]. split; [f_equal; lia|]. split; [f_equal; lia|].
         split; [rewrite VB by exact NS0; f_equal; lia | exact MP0]. }
    1: { split; [reflexivity|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
         exists (i+1). split; [lia|]. split; [f_equal; lia|]. split; [rewrite N.mod_small by lia; lia|].
         split; [ intros j J; destruct (N.eq_dec j i) as [->|NE]; [split; [exact XD|split; [exact BC|intro; exact BC1]] | apply GO; lia]
                | replace (s + 3*(i+1)) with (s + (3*i+3)) by lia; exact BC2 ]. }
  }

  { destruct PRE as [R12 [RSP [VAL [i [IL [RBP [R13 [RDI MPi]]]]]]]].
    x64_step.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s3 := S) end.
    apply (models_after_steps _ _ _ _ _ s3 nil _ s1 _ MDL1 mac_welltyped). intro MDL3.
    assert (S3M: s3 V_MEM64 = s1 V_MEM64 [Ⓠ rsp ⊖ 40 := 0xffffffff816733cf]).
    { unfold s3. repeat first [rewrite update_updated | rewrite update_frame by discriminate]. try rewrite MEM. try unfold Mv.
      f_equal; try (rewrite ?RSP; mlia). }
    assert (S3R: s3 R_RSP = rsp ⊖ 40).
    { unfold s3. repeat first [rewrite update_updated | rewrite update_frame by discriminate]; try (rewrite ?RSP; mlia). }
    assert (S3RBP: s3 R_RBP = s ⊕ (3*i+3)) by (unfold s3; rewrite !update_frame by discriminate; exact RBP).
    assert (S3R12: s3 R_R12 = s ⊕ 18) by (unfold s3; rewrite !update_frame by discriminate; exact R12).
    assert (S3R13: s3 R_R13 = mac ⊕ (i+1)) by (unfold s3; rewrite !update_frame by discriminate; exact R13).
    assert (MP3: MP m s mac rsp r13 r12 rbp rbx (s3 V_MEM64) i) by (rewrite S3M; apply MPstk; [lia|exact MPi]).
    assert (BB: forall k, m Ⓑ[k] < 2^32) by (intro k; eapply N.lt_le_trans; [apply (getmem_bound _ _ 1)|discriminate]).
    eapply (call_leaf_ni mac_code lk_hex_to_bin_amd64 _ _
              (frame_invs [V_MEM64; R_RBX; R_RBP; R_R12; R_R13] s3 (hex_to_bin_invs (m Ⓑ[s + 3*i]) (s3 R_RSP))) hex_to_bin_exit).
    - exact mac_sub_htb.
    - intros x st t' EXIT NOCODE. unfold frame_invs.
      assert (G: hex_to_bin_invs (m Ⓑ[s + 3*i]) (s3 R_RSP) ((Addr x,st)::t') = None).
      { unfold hex_to_bin_invs. unfold lk_hex_to_bin_amd64 in NOCODE.
        repeat first
        [ reflexivity | discriminate EXIT | discriminate NOCODE
        | match goal with |- context [match ?n with _ => _ end] => destruct n end ]. }
      rewrite G. reflexivity.
    - apply satisfies_all_frame.
      + intros v IN'. repeat destruct IN' as [<-|IN']; [prove_noassign..|destruct IN'].
      + intros t' [x'' s''] START. eapply hex_to_bin_correct_lift. exact START. exact MDL3. unfold s3; rewrite !update_frame by discriminate; rewrite RDI. apply N.mod_small, BB. apply (getmem_bound _ _ 1). reflexivity.
    - intros x st t' NC. unfold mac_invs, mac_exit. unfold lk_hex_to_bin_amd64 in NC.
      repeat first
      [ split | reflexivity | (exfalso; apply NC; reflexivity)
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    - intros [[x|i'] st] t'; reflexivity.
    - intros [[x|i'] st] t'; reflexivity.
    - intros x st t' X. unfold hex_to_bin_exit in X. addr_cases X; discriminate.
    - split; reflexivity.
    - intros. split; reflexivity.
    - intros a' s' t2 ENTRY' UT PRE.
      unfold get_postcondition in PRE.
      destruct (hex_to_bin_exit _) eqn:EX; [|destruct PRE].
      unfold hex_to_bin_exit in EX. addr_cases EX.
      all: cbv beta iota zeta delta [frame_invs hex_to_bin_invs] in PRE; destruct PRE as [[RAX' RSP'] FR].
      all: pose proof (FR V_MEM64 (or_introl eq_refl)) as MEM';
           pose proof (FR R_RBX (or_intror (or_introl eq_refl))) as RBX';
           pose proof (FR R_RBP (or_intror (or_intror (or_introl eq_refl)))) as RBP';
           pose proof (FR R_R12 (or_intror (or_intror (or_intror (or_introl eq_refl))))) as R12';
           pose proof (FR R_R13 (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl)))))) as R13'; clear FR.
      all: rewrite S3RBP in RBP'; rewrite S3R12 in R12'; rewrite S3R13 in R13'.
      all: assert (RA: s3 V_MEM64 Ⓠ[s3 R_RSP] = 0xffffffff816733cf)
             by (rewrite S3M, S3R; try unfold Mv; rewrite getmem_setmem by lia; reflexivity).
      all: x64_step; rewrite ?RA; repeat x64_step.
      all: rewrite ?S3M, ?S3R in *.
      all: rewrite ?R12', ?R13', ?RAX'.
      all: split; [first [reflexivity | rewrite N.add_comm; reflexivity]|].
      all: split; [clear - RB; mlia|].
      all: split; [exact VAL|].
      all: exists i. all: split; [exact IL|].
      all: split; [f_equal; lia|].
      all: split; [reflexivity|].
      all: split; [apply N.mod_small; destruct (VAL i IL) as [X _]; apply hex16 in X; lia|].
      all: split; [ replace (1 + s + 3*i) with (s + (3*i+1)) by lia; eapply (MPs _ i); [apply MPstk; [lia|exact MPi] | lia | lia]
                  | apply MPstk; [lia|exact MPi] ]. }
  { destruct PRE as [R12 [RSP [VAL [i [IL [RBP [R13 [RBX [RDI MPi]]]]]]]]].
    x64_step.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s3 := S) end.
    apply (models_after_steps _ _ _ _ _ s3 nil _ s1 _ MDL1 mac_welltyped). intro MDL3.
    assert (S3M: s3 V_MEM64 = s1 V_MEM64 [Ⓠ rsp ⊖ 40 := 0xffffffff816733da]).
    { unfold s3. repeat first [rewrite update_updated | rewrite update_frame by discriminate]. try rewrite MEM. try unfold Mv.
      f_equal; try (rewrite ?RSP; mlia). }
    assert (S3R: s3 R_RSP = rsp ⊖ 40).
    { unfold s3. repeat first [rewrite update_updated | rewrite update_frame by discriminate]; try (rewrite ?RSP; mlia). }
    assert (S3RBP: s3 R_RBP = s ⊕ (3*i+3)) by (unfold s3; rewrite !update_frame by discriminate; exact RBP).
    assert (S3R12: s3 R_R12 = s ⊕ 18) by (unfold s3; rewrite !update_frame by discriminate; exact R12).
    assert (S3R13: s3 R_R13 = mac ⊕ (i+1)) by (unfold s3; rewrite !update_frame by discriminate; exact R13).
    assert (MP3: MP m s mac rsp r13 r12 rbp rbx (s3 V_MEM64) i) by (rewrite S3M; apply MPstk; [lia|exact MPi]).
    assert (BB: forall k, m Ⓑ[k] < 2^32) by (intro k; eapply N.lt_le_trans; [apply (getmem_bound _ _ 1)|discriminate]).
    assert (S3RBX: s3 R_RBX = hex_to_bin_spec (m Ⓑ[s + 3*i])) by (unfold s3; rewrite !update_frame by discriminate; exact RBX).
    eapply (call_leaf_ni mac_code lk_hex_to_bin_amd64 _ _
              (frame_invs [V_MEM64; R_RBX; R_RBP; R_R12; R_R13] s3 (hex_to_bin_invs (m Ⓑ[s + (3*i+1)]) (s3 R_RSP))) hex_to_bin_exit).
    - exact mac_sub_htb.
    - intros x st t' EXIT NOCODE. unfold frame_invs.
      assert (G: hex_to_bin_invs (m Ⓑ[s + (3*i+1)]) (s3 R_RSP) ((Addr x,st)::t') = None).
      { unfold hex_to_bin_invs. unfold lk_hex_to_bin_amd64 in NOCODE.
        repeat first
        [ reflexivity | discriminate EXIT | discriminate NOCODE
        | match goal with |- context [match ?n with _ => _ end] => destruct n end ]. }
      rewrite G. reflexivity.
    - apply satisfies_all_frame.
      + intros v IN'. repeat destruct IN' as [<-|IN']; [prove_noassign..|destruct IN'].
      + intros t' [x'' s''] START. eapply hex_to_bin_correct_lift. exact START. exact MDL3. unfold s3; rewrite !update_frame by discriminate; rewrite RDI. apply N.mod_small, BB. apply (getmem_bound _ _ 1). reflexivity.
    - intros x st t' NC. unfold mac_invs, mac_exit. unfold lk_hex_to_bin_amd64 in NC.
      repeat first
      [ split | reflexivity | (exfalso; apply NC; reflexivity)
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    - intros [[x|i'] st] t'; reflexivity.
    - intros [[x|i'] st] t'; reflexivity.
    - intros x st t' X. unfold hex_to_bin_exit in X. addr_cases X; discriminate.
    - split; reflexivity.
    - intros. split; reflexivity.
    - intros a' s' t2 ENTRY' UT PRE.
      unfold get_postcondition in PRE.
      destruct (hex_to_bin_exit _) eqn:EX; [|destruct PRE].
      unfold hex_to_bin_exit in EX. addr_cases EX.
      all: cbv beta iota zeta delta [frame_invs hex_to_bin_invs] in PRE; destruct PRE as [[RAX' RSP'] FR].
      all: pose proof (FR V_MEM64 (or_introl eq_refl)) as MEM';
           pose proof (FR R_RBX (or_intror (or_introl eq_refl))) as RBX';
           pose proof (FR R_RBP (or_intror (or_intror (or_introl eq_refl)))) as RBP';
           pose proof (FR R_R12 (or_intror (or_intror (or_intror (or_introl eq_refl))))) as R12';
           pose proof (FR R_R13 (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl)))))) as R13'; clear FR.
      all: rewrite S3RBP in RBP'; rewrite S3R12 in R12'; rewrite S3R13 in R13'.
      all: rewrite S3RBX in RBX'.
      all: assert (RA: s3 V_MEM64 Ⓠ[s3 R_RSP] = 0xffffffff816733da)
             by (rewrite S3M, S3R; try unfold Mv; rewrite getmem_setmem by lia; reflexivity).
      all: x64_step; rewrite ?RA; repeat x64_step.
      all: rewrite ?S3M, ?S3R in *.
      all: rewrite ?R12', ?R13', ?RAX', ?RBX' in *.
      all: assert (H1: hex_to_bin_spec (m Ⓑ[s + 3*i]) < 16) by (destruct (VAL i IL) as [X _]; apply hex16, X).
      all: assert (H2: hex_to_bin_spec (m Ⓑ[s + (3*i+1)]) < 16) by (destruct (VAL i IL) as [_ [X _]]; apply hex16, X).
      all: assert (CV: N.lor (N.shiftl (hex_to_bin_spec (m Ⓑ[s + 3*i])) 4) (hex_to_bin_spec (m Ⓑ[s + (3*i+1)])) = mv m s i)
             by (unfold mv; apply comb; assumption).
      all: rewrite ?CV in *.
      all: pose proof (MPw _ i VAL IL (MPstk _ i 0xffffffff816733da ltac:(lia) MPi)) as MPn.
      all: pose proof (MPsl _ _ MPn) as SL.
      all: bools.
      all: try rewrite N.mod_small in BC by lia.
      all: try first
      [ solve [ assert (I5: i = 5) by lia; destruct MPn as [A [B _]];
                split; [ left; split; [exact VAL|]; split; [reflexivity|];
                         split; [intros j J; apply A; lia | intros a N1 N2; apply B; [replace (i+1) with 6 by lia; exact N1 | exact N2]]
                       | split; [clear - RB; mlia | exact SL]] ] ].
      all: split; [reflexivity|]. all: split; [clear - RB; mlia|]. all: split; [exact VAL|].
      all: exists (i+1). all: split; [lia|]. all: split; [f_equal; lia|]. all: split; [f_equal; lia|].
      all: split; [ replace (3 + s + 3*i) with (s + 3*(i+1)) by lia; eapply (MPs _ (i+1)); [exact MPn | lia | lia] | exact MPn ]. }
Qed.

Theorem mac_correct:
  forall prog (SUB: mac_code ⊆2 prog)
         st t st' x' m s mac rsp rbx rbp r12 r13
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81673350,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (RDI: st R_RDI = s) (RSI: st R_RSI = mac) (RSP: st R_RSP = rsp)
         (RBX: st R_RBX = rbx) (RBP: st R_RBP = rbp) (R12: st R_R12 = r12) (R13: st R_R13 = r13)
         (SB: s + 18 < 2^64) (MB: mac + 6 < 2^64) (CX: ctype_x m)
         (NSM: ~ overlap 64 s 17 mac 6) (NSS: ~ overlap 64 s 17 (rsp ⊖ 40) 40)
         (NMS: ~ overlap 64 mac 6 (rsp ⊖ 40) 40) (NCK: ~ overlap 64 ctype_tab 256 (rsp ⊖ 40) 40),
  satisfies_all prog (mac_invs m s mac rsp rbx rbp r12 r13) mac_exit ((x',st')::t).
Proof. intros. lift_to_prog mac_code mac_invs mac_correct_lift. Qed.
