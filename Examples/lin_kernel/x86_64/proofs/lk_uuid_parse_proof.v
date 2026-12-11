(* uuid_parse -- Parse a UUID string
   (Linux 6.18.67, lib/uuid.c, x86_64)

   SEMANTICS
   ---------
   Parse a UUID string. uuid_parse(uuid, u) (lib/uuid.c:129) is __uuid_parse(uuid, u->b,
   uuid_index) (:105, compiled as __uuid_parse.part.0 and reached by a tail jump). It
   returns -EINVAL if uuid_is_valid(uuid) fails (:88). Otherwise, for i = 0..15, it sets
   b[uuid_index[i]] = hex_to_bin(uuid[si[i]]) << 4 | hex_to_bin(uuid[si[i]+1]) and returns
   0. si = {0,2,4,6,9,11,14,16,19,21,24,26,28,30,32,34} and uuid_index is the identity
   (:22). The proof composes four lifted functions: uuid_parse, uuid_is_valid,
   __uuid_parse.part.0 and hex_to_bin.

   SPECIFICATION (see ../POSTCONDITIONS.md, "uuid_parse")
   ------------------------------------------------
   uu_post: if the first 36 bytes of s form a valid UUID (uuid_pref m s 36: hex digits, with
   '-' at offsets 8, 13, 18, 23), then RAX = 0 and out[idx j] = uv m s j = 16*hex(s[si j]) +
   hex(s[si j + 1]) for j < 16, and every other byte outside out[0,16) and the 56-byte stack
   area below rsp is unchanged. Otherwise RAX = 0xffffffea (-EINVAL as a zero-extended u32)
   and only the stack area changed.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol uuid_parse at 0xffffffff8161af20 (33 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_uuid_parse_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: RDI = s, RSI = out, RSP = rsp, callee-saved registers rbx..r15, memory m.
   Preconditions: s + 36 and out + 16 do not wrap; _ctype marks exactly the hex digits with
   _D|_X (ctype_x); the si and uuid_index tables at 0xffffffff82059880 (32 bytes) hold their
   source values (tabs_ok); s[0,36), out[0,16), the ctype table and the tables pairwise do
   not overlap where it matters (see uu_correct). Output at both RETs (0xffffffff8161af40
   invalid, 0xffffffff8161aeb7 valid): uu_post, RSP = rsp, and RBX, RBP, R12-R15 restored.
   Proof:
     Invariants: at the uuid_is_valid call 0xffffffff8161af23 (entry state). At the two
     hex_to_bin calls 0xffffffff8161ae7c / ae89: RSP = rsp-48, R15 = j < 16, R14 = si j, RBX
     = first hex value (second call), and MP (bytes out[idx k] for k < j written, frame
     unchanged, six saved registers in their stack slots).
   uu_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_uuid_parse_amd64 lk_uuid_is_valid_amd64 lk___uuid_parse_part_0_amd64 lk_hex_to_bin_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_compose lk_hex_to_bin_proof lk_uuid_is_valid_proof lk_mac_pton_proof.
Open Scope N.

Definition uu1 := updateall2 lk_uuid_parse_amd64 lk_uuid_is_valid_amd64.
Definition uu2 := updateall2 uu1 lk___uuid_parse_part_0_amd64.
Definition uu_code := updateall2 uu2 lk_hex_to_bin_amd64.

Lemma uu_disj1: forall s a, uu1 s a <> None -> lk___uuid_parse_part_0_amd64 s a = None.
Proof.
  intros s a H. destruct (lk___uuid_parse_part_0_amd64 s a) eqn:E; [|reflexivity]. exfalso. apply H. clear H. revert E.
  unfold lk___uuid_parse_part_0_amd64.
  repeat first [ discriminate | match goal with |- context [match ?n with _ => _ end] => destruct n end ];
  intros; reflexivity.
Qed.

Lemma uu_disj2: forall s a, uu2 s a <> None -> lk_hex_to_bin_amd64 s a = None.
Proof.
  intros s a H. destruct (lk_hex_to_bin_amd64 s a) eqn:E; [|reflexivity]. exfalso. apply H. clear H. revert E.
  unfold lk_hex_to_bin_amd64.
  repeat first [ discriminate | match goal with |- context [match ?n with _ => _ end] => destruct n end ];
  intros; reflexivity.
Qed.

Lemma uu_sub_valid: prog_subset lk_uuid_is_valid_amd64 uu_code.
Proof.
  eapply prog_subset_trans. apply prog_subset_updateall2.
  eapply prog_subset_trans. apply cb_subset, uu_disj1. apply cb_subset, uu_disj2.
Qed.

Lemma uu_sub_p0: prog_subset lk___uuid_parse_part_0_amd64 uu_code.
Proof. eapply prog_subset_trans. apply prog_subset_updateall2. apply cb_subset, uu_disj2. Qed.

Lemma uu_sub_htb: prog_subset lk_hex_to_bin_amd64 uu_code.
Proof. apply prog_subset_updateall2. Qed.

Theorem uu_nwc: forall s2 s1, uu_code s1 = uu_code s2.
Proof. reflexivity. Qed.

Theorem uu_welltyped: welltyped_prog x64typctx uu_code.
Proof.
  apply cb_welltyped; [apply cb_welltyped; [apply cb_welltyped|]|].
  exact lk_uuid_parse_amd64.welltyped. exact uuid_is_valid_welltyped.
  exact lk___uuid_parse_part_0_amd64.welltyped. exact hex_to_bin_welltyped.
Qed.

(* lib/uuid.c: si[] gives the string offset of each of the 16 bytes; uuid_index[] is the identity *)
Definition si_tab := 0xffffffff82059880.
Definition idx_tab := 0xffffffff82059890.
Definition sio (j:N) :=
  match j with 0 => 0 | 1 => 2 | 2 => 4 | 3 => 6 | 4 => 9 | 5 => 11 | 6 => 14 | 7 => 16
  | 8 => 19 | 9 => 21 | 10 => 24 | 11 => 26 | 12 => 28 | 13 => 30 | 14 => 32 | _ => 34 end.
Definition idx (j:N) := j.
Lemma idx_lt: forall j, j < 16 -> idx j < 16.
Proof. intros. unfold idx. lia. Qed.
Lemma idx_inj: forall j k, j < 16 -> k < 16 -> j <> k -> idx j <> idx k.
Proof. intros. unfold idx. lia. Qed.

Definition tabs_ok (m:memory) := forall j, j < 16 -> m Ⓑ[si_tab + j] = sio j /\ m Ⓑ[idx_tab + j] = idx j.

(* byte j of the result: the two hex digits at string offset si[j] *)
Definition uv (m:memory) s j := 16 * hex_to_bin_spec (m Ⓑ[s + sio j]) + hex_to_bin_spec (m Ⓑ[s + (sio j + 1)]).

Section Spec.
Variables (m:memory) (s out rsp rbx rbp r12 r13 r14 r15:N).

Definition M1 := m [Ⓠ rsp ⊖ 8 := 0xffffffff8161af28].

(* memory during the conversion loop *)
Definition MP (M:memory) j :=
  (forall k, k < j -> M Ⓑ[out + idx k] = uv m s k) /\
  (forall a, ~ overlap 64 a 1 out 16 -> ~ overlap 64 a 1 (rsp ⊖ 56) 56 -> M Ⓑ[a] = m Ⓑ[a]) /\
  M Ⓠ[rsp ⊖ 8] = r15 /\ M Ⓠ[rsp ⊖ 16] = r14 /\ M Ⓠ[rsp ⊖ 24] = r13 /\ M Ⓠ[rsp ⊖ 32] = r12 /\
  M Ⓠ[rsp ⊖ 40] = rbp /\ M Ⓠ[rsp ⊖ 48] = rbx.

Definition uu_post (mem:memory) rax :=
  (uuid_pref m s 36 /\ rax = 0 /\ (forall j, j < 16 -> mem Ⓑ[out + idx j] = uv m s j) /\
     (forall a, ~ overlap 64 a 1 out 16 -> ~ overlap 64 a 1 (rsp ⊖ 56) 56 -> mem Ⓑ[a] = m Ⓑ[a])) \/
  (~ uuid_pref m s 36 /\ rax = 0xffffffea /\ (forall a, ~ overlap 64 a 1 (rsp ⊖ 56) 56 -> mem Ⓑ[a] = m Ⓑ[a])).
End Spec.

Definition Mp (m:memory) rsp r15 r14 r13 r12 rbp rbx :=
  M1 m rsp [Ⓠ rsp ⊖ 8 := r15] [Ⓠ rsp ⊖ 16 := r14] [Ⓠ rsp ⊖ 24 := r13] [Ⓠ rsp ⊖ 32 := r12]
           [Ⓠ rsp ⊖ 40 := rbp] [Ⓠ rsp ⊖ 48 := rbx].

Lemma mm: forall r a b, a + b < 2^64 -> (r ⊖ a) ⊖ b = r ⊖ (a + b).
Proof.
  intros r a b H. unfold msub. rewrite N.add_mod_idemp_l by discriminate.
  rewrite (N.mod_small a), (N.mod_small b), (N.mod_small (a+b)) by lia.
  replace (r + (2^64 - a) + (2^64 - b)) with ((r + (2^64 - (a+b))) + 1*2^64) by lia.
  apply N.mod_add. discriminate.
Qed.

Lemma nov56: forall a la rsp o, rsp < 2^64 -> 8 <= o <= 56 -> ~ overlap 64 a la (rsp ⊖ 56) 56 -> ~ overlap 64 a la (rsp ⊖ o) 8.
Proof.
  intros a la rsp o RB O NO. replace (rsp ⊖ o) with ((rsp ⊖ 56) ⊕ (56 - o)) by (clear - RB O; mlia).
  apply nov_sub_r with (lb:=56). exact NO. lia.
Qed.

Lemma M1B: forall m rsp a, rsp < 2^64 -> ~ overlap 64 a 1 (rsp ⊖ 56) 56 -> M1 m rsp Ⓑ[a] = m Ⓑ[a].
Proof. intros. unfold M1. rewrite getmem_noverlap. reflexivity. apply nov56; [assumption|lia|assumption]. Qed.

Lemma ug_M1: forall m rsp s i, rsp < 2^64 -> s + 36 < 2^64 -> ~ overlap 64 s 36 (rsp ⊖ 56) 56 ->
  ~ overlap 64 ctype_tab 256 (rsp ⊖ 56) 56 -> i < 36 -> uuid_good (M1 m rsp) s i = uuid_good m s i.
Proof.
  intros m rsp s i RB SB NS NC I. unfold uuid_good, kxdigit.
  rewrite (N.mod_small (s + i)) by lia.
  rewrite (M1B m rsp (s + i)) by (first [assumption | apply nov_pre with (n:=36); assumption]).
  rewrite (M1B m rsp (ctype_tab + _)) by (first [assumption | apply nov_ct; [assumption|apply (getmem_bound _ _ 1)]]).
  reflexivity.
Qed.

Lemma up_M1: forall m rsp s k, rsp < 2^64 -> s + 36 < 2^64 -> ~ overlap 64 s 36 (rsp ⊖ 56) 56 ->
  ~ overlap 64 ctype_tab 256 (rsp ⊖ 56) 56 -> k <= 36 -> (uuid_pref (M1 m rsp) s k <-> uuid_pref m s k).
Proof.
  intros m rsp s k RB SB NS NC K. unfold uuid_pref. split; intros H i I.
  rewrite <- (ug_M1 m rsp) by (assumption || lia). apply H, I.
  rewrite ug_M1 by (assumption || lia). apply H, I.
Qed.

Lemma sio_ok: forall j, j < 16 -> sio j + 1 < 36 /\
  ~ (sio j = 8 \/ sio j = 13 \/ sio j = 18 \/ sio j = 23) /\
  ~ (sio j + 1 = 8 \/ sio j + 1 = 13 \/ sio j + 1 = 18 \/ sio j + 1 = 23).
Proof. intros j J. apply lt16 in J. intuition (subst; cbn [sio] in *; lia). Qed.

Lemma ug_nd: forall m s i, ~ (i = 8 \/ i = 13 \/ i = 18 \/ i = 23) -> uuid_good m s i = kxdigit m (m Ⓑ[s ⊕ i]).
Proof.
  intros m s i H. unfold uuid_good.
  destruct (N.eqb_spec i 8), (N.eqb_spec i 13), (N.eqb_spec i 18), (N.eqb_spec i 23); try (exfalso; tauto). reflexivity.
Qed.

Lemma kx_xd: forall m b, ctype_x m -> b < 256 -> kxdigit m b = is_xdigit b.
Proof.
  intros m b CT B. unfold kxdigit. pose proof (CT b B) as H.
  unfold lk_skip_spaces_proof.ctype_tab, lk_uuid_is_valid_proof.ctype_tab in *. rewrite H. apply Bool.negb_involutive.
Qed.

Lemma xd_at: forall m s j, uuid_pref m s 36 -> ctype_x m -> s + 36 < 2^64 -> j < 16 ->
  is_xdigit (m Ⓑ[s + sio j]) = true /\ is_xdigit (m Ⓑ[s + (sio j + 1)]) = true.
Proof.
  intros m s j PF CT SB J. destruct (sio_ok j J) as [L [N1 N2]]. split.
  - pose proof (PF (sio j) ltac:(lia)) as G. rewrite ug_nd in G by exact N1.
    rewrite N.mod_small in G by lia. rewrite kx_xd in G by (assumption || apply (getmem_bound _ _ 1)). exact G.
  - pose proof (PF (sio j + 1) ltac:(lia)) as G. rewrite ug_nd in G by exact N2.
    rewrite N.mod_small in G by lia. rewrite kx_xd in G by (assumption || apply (getmem_bound _ _ 1)). exact G.
Qed.

Lemma uv_lt: forall m s j, uuid_pref m s 36 -> ctype_x m -> s + 36 < 2^64 -> j < 16 -> uv m s j < 256.
Proof. intros m s j PF CT SB J. destruct (xd_at m s j PF CT SB J) as [A B]. apply hex16 in A, B. unfold uv. lia. Qed.

Lemma ov_sub1: forall a p n i, ~ overlap 64 a 1 p n -> i < n -> ~ overlap 64 a 1 (p + i) 1.
Proof.
  intros a p n i NO I [x [y [X [Y E]]]]. apply NO. exists x, (i+y). split. exact X. split. lia.
  rewrite E. f_equal. lia.
Qed.


Definition uu_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff8161af40 | 0xffffffff8161aeb7 => true
  | _ => false
  end | _ => false end.

Definition uu_invs (m s out rsp rbx rbp r12 r13 r14 r15:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0xffffffff8161af20 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSI = out /\ st R_RSP = rsp /\
       st R_RBX = rbx /\ st R_RBP = rbp /\ st R_R12 = r12 /\ st R_R13 = r13 /\ st R_R14 = r14 /\ st R_R15 = r15)
  | 0xffffffff8161af23 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_R8 = out /\ st R_RSP = rsp /\
       st R_RBX = rbx /\ st R_RBP = rbp /\ st R_R12 = r12 /\ st R_R13 = r13 /\ st R_R14 = r14 /\ st R_R15 = r15)
  | 0xffffffff8161ae7c => Some (st R_RSP = rsp ⊖ 48 /\ st R_R13 = out /\ st R_R12 = idx_tab /\ st R_RBP = s /\
       uuid_pref m s 36 /\ exists j, j < 16 /\ st R_R15 = j /\ st R_R14 = sio j /\ st R_RDI = m Ⓑ[s + sio j] /\
       MP m s out rsp rbx rbp r12 r13 r14 r15 (st V_MEM64) j)
  | 0xffffffff8161ae89 => Some (st R_RSP = rsp ⊖ 48 /\ st R_R13 = out /\ st R_R12 = idx_tab /\ st R_RBP = s /\
       uuid_pref m s 36 /\ exists j, j < 16 /\ st R_R15 = j /\ st R_R14 = sio j /\
       st R_RBX = hex_to_bin_spec (m Ⓑ[s + sio j]) /\ st R_RDI = m Ⓑ[s + (sio j + 1)] /\
       MP m s out rsp rbx rbp r12 r13 r14 r15 (st V_MEM64) j)
  | 0xffffffff8161af40 | 0xffffffff8161aeb7 =>
      Some (uu_post m s out rsp (st V_MEM64) (st R_RAX) /\ st R_RSP = rsp /\
            st R_RBX = rbx /\ st R_RBP = rbp /\ st R_R12 = r12 /\ st R_R13 = r13 /\ st R_R14 = r14 /\ st R_R15 = r15)
  | _ => None
  end | _ => None end.

Theorem uu_correct_lift:
  forall st t st' x' m s out rsp rbx rbp r12 r13 r14 r15
         (ENTRY: startof t (x',st') = (Addr 0xffffffff8161af20,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (RDI: st R_RDI = s) (RSI: st R_RSI = out) (RSP: st R_RSP = rsp)
         (RBX: st R_RBX = rbx) (RBP: st R_RBP = rbp) (R12: st R_R12 = r12) (R13: st R_R13 = r13)
         (R14: st R_R14 = r14) (R15: st R_R15 = r15)
         (SB: s + 36 < 2^64) (OB: out + 16 < 2^64) (CX: ctype_x m) (TB: tabs_ok m)
         (NSO: ~ overlap 64 s 36 out 16) (NSS: ~ overlap 64 s 36 (rsp ⊖ 56) 56)
         (NOS: ~ overlap 64 out 16 (rsp ⊖ 56) 56) (NCK: ~ overlap 64 ctype_tab 256 (rsp ⊖ 56) 56)
         (NTO: ~ overlap 64 si_tab 32 out 16) (NTS: ~ overlap 64 si_tab 32 (rsp ⊖ 56) 56),
  satisfies_all uu_code (uu_invs m s out rsp rbx rbp r12 r13 r14 r15) uu_exit ((x',st')::t).
Proof.
  intros.
  assert (RB: rsp < 2^64) by (rewrite <- RSP; apply (MDL R_RSP 64); reflexivity).
  assert (R15B: r15 < 2^64) by (rewrite <- R15; apply (MDL R_R15 64); reflexivity).
  assert (R14B: r14 < 2^64) by (rewrite <- R14; apply (MDL R_R14 64); reflexivity).
  assert (R13B: r13 < 2^64) by (rewrite <- R13; apply (MDL R_R13 64); reflexivity).
  assert (R12B: r12 < 2^64) by (rewrite <- R12; apply (MDL R_R12 64); reflexivity).
  assert (RBPB: rbp < 2^64) by (rewrite <- RBP; apply (MDL R_RBP 64); reflexivity).
  assert (RBXB: rbx < 2^64) by (rewrite <- RBX; apply (MDL R_RBX 64); reflexivity).
  assert (MP0: MP m s out rsp rbx rbp r12 r13 r14 r15 (Mp m rsp r15 r14 r13 r12 rbp rbx) 0).
  { split; [intros k K; lia|split].
    - intros a N1 N2. unfold Mp, M1. rewrite !getmem_noverlap by (apply nov56; [assumption|lia|assumption]). reflexivity.
    - unfold Mp, M1. repeat split;
      repeat first [ rewrite getmem_setmem by lia; apply N.mod_small; assumption
                   | rewrite getmem_noverlap by (intros [a [b [A [B E]]]]; clear - A B E RB; mlia) ]. }
  assert (MPstk: forall M j v, j <= 16 -> MP m s out rsp rbx rbp r12 r13 r14 r15 M j ->
                   MP m s out rsp rbx rbp r12 r13 r14 r15 (M [Ⓠ rsp ⊖ 56 := v]) j).
  { intros M j v J [A [B [C1 [C2 [C3 [C4 [C5 C6]]]]]]]. split; [|split; [|repeat split]].
    - intros k K. rewrite getmem_noverlap. apply A, K. apply nov_shrink with (lb:=56). apply nov_pre with (n:=16). exact NOS. apply idx_lt; lia. lia.
    - intros a N1 N2. rewrite getmem_noverlap. apply B; assumption. apply nov_shrink with (lb:=56). exact N2. lia.
    - rewrite getmem_noverlap. exact C1. intros [a [b [A' [B' E]]]]; clear - A' B' E RB; mlia.
    - rewrite getmem_noverlap. exact C2. intros [a [b [A' [B' E]]]]; clear - A' B' E RB; mlia.
    - rewrite getmem_noverlap. exact C3. intros [a [b [A' [B' E]]]]; clear - A' B' E RB; mlia.
    - rewrite getmem_noverlap. exact C4. intros [a [b [A' [B' E]]]]; clear - A' B' E RB; mlia.
    - rewrite getmem_noverlap. exact C5. intros [a [b [A' [B' E]]]]; clear - A' B' E RB; mlia.
    - rewrite getmem_noverlap. exact C6. intros [a [b [A' [B' E]]]]; clear - A' B' E RB; mlia. }
  assert (MPs: forall M j x, MP m s out rsp rbx rbp r12 r13 r14 r15 M j -> x < 36 -> M Ⓑ[s + x] = m Ⓑ[s + x]).
  { intros M j x [_ [B _]] X. apply B; [|apply nov_pre with (n:=36); assumption]. intro H. apply NSO. destruct H as [x0 [y [X0 [Y E]]]].
    exists (x+x0), y. split. lia. split. lia. rewrite <- E. f_equal. lia. }
  assert (MPt: forall M j x, MP m s out rsp rbx rbp r12 r13 r14 r15 M j -> x < 32 -> M Ⓑ[si_tab + x] = m Ⓑ[si_tab + x]).
  { intros M j x [_ [B _]] X. apply B; [|apply nov_pre with (n:=32); assumption]. intro H. apply NTO. destruct H as [x0 [y [X0 [Y E]]]].
    exists (x+x0), y. split. lia. split. lia. rewrite <- E. f_equal. lia. }
  assert (MPw: forall M j, uuid_pref m s 36 -> j < 16 -> MP m s out rsp rbx rbp r12 r13 r14 r15 M j ->
                 MP m s out rsp rbx rbp r12 r13 r14 r15 (M [Ⓑ out + idx j := uv m s j]) (j+1)).
  { intros M j PF J [A [B [C1 [C2 [C3 [C4 [C5 C6]]]]]]]. split; [|split; [|repeat split]].
    - intros k K. destruct (N.eq_dec k j) as [->|NE].
      rewrite getmem_setmem by lia. apply N.mod_small. apply uv_lt; assumption.
      rewrite getmem_noverlap. apply A. lia. apply nov_ij with (n:=16); [lia|apply idx_lt; lia|apply idx_lt; lia|apply idx_inj; lia].
    - intros a N1 N2. rewrite getmem_noverlap. apply B; assumption. apply ov_sub1 with (n:=16). exact N1. apply idx_lt; lia.
    - rewrite getmem_noverlap. exact C1. intro H. apply overlap_symmetry in H. revert H. apply nov56; [assumption|lia|]. apply nov_pre with (n:=16). exact NOS. apply idx_lt; lia.
    - rewrite getmem_noverlap. exact C2. intro H. apply overlap_symmetry in H. revert H. apply nov56; [assumption|lia|]. apply nov_pre with (n:=16). exact NOS. apply idx_lt; lia.
    - rewrite getmem_noverlap. exact C3. intro H. apply overlap_symmetry in H. revert H. apply nov56; [assumption|lia|]. apply nov_pre with (n:=16). exact NOS. apply idx_lt; lia.
    - rewrite getmem_noverlap. exact C4. intro H. apply overlap_symmetry in H. revert H. apply nov56; [assumption|lia|]. apply nov_pre with (n:=16). exact NOS. apply idx_lt; lia.
    - rewrite getmem_noverlap. exact C5. intro H. apply overlap_symmetry in H. revert H. apply nov56; [assumption|lia|]. apply nov_pre with (n:=16). exact NOS. apply idx_lt; lia.
    - rewrite getmem_noverlap. exact C6. intro H. apply overlap_symmetry in H. revert H. apply nov56; [assumption|lia|]. apply nov_pre with (n:=16). exact NOS. apply idx_lt; lia. }
  apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply uu_welltyped. intro MDL1.
  clear - PRE MDL1 SB OB CX TB NSO NSS NOS NCK NTO NTS RB MP0 MPstk MPs MPt MPw R15B R14B R13B R12B RBPB RBXB. rename t1 into t.
  destruct_inv 64 PRE.
  { (* ae7c: call hex_to_bin (first digit) *)
    destruct PRE as [RSP [R13 [R12 [RBP [PF [j [J [R15 [R14 [RDI MPj]]]]]]]]]].
    x64_step.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s3 := S) end.
    apply (models_after_steps _ _ _ _ _ s3 nil _ s1 _ MDL1 uu_welltyped). intro MDL3.
    assert (S3M: s3 V_MEM64 = s1 V_MEM64 [Ⓠ rsp ⊖ 56 := 0xffffffff8161ae81]).
    { unfold s3. repeat first [rewrite update_updated | rewrite update_frame by discriminate].
      f_equal; try (rewrite ?RSP; mlia). }
    assert (S3R: s3 R_RSP = rsp ⊖ 56).
    { unfold s3. repeat first [rewrite update_updated | rewrite update_frame by discriminate]; try (rewrite ?RSP; mlia). }
    assert (S3V: s3 R_RBP = s /\ s3 R_R12 = idx_tab /\ s3 R_R13 = out /\ s3 R_R14 = sio j /\ s3 R_R15 = j)
      by (unfold s3; rewrite !update_frame by discriminate; repeat split; assumption).
    destruct S3V as [S3BP [S312 [S313 [S314 S315]]]].
    assert (MP3: MP m s out rsp rbx rbp r12 r13 r14 r15 (s3 V_MEM64) j) by (rewrite S3M; apply MPstk; [lia|exact MPj]).
    assert (BB: forall k, m Ⓑ[k] < 2^32) by (intro k; eapply N.lt_le_trans; [apply (getmem_bound _ _ 1)|discriminate]).
    destruct (xd_at m s j PF CX SB J) as [XD1 XD2].
    eapply (call_leaf_ni uu_code lk_hex_to_bin_amd64 _ _
              (frame_invs [V_MEM64; R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] s3 (hex_to_bin_invs (m Ⓑ[s + sio j]) (s3 R_RSP))) hex_to_bin_exit).
    - exact uu_sub_htb.
    - intros x st t' EXIT NOCODE. unfold frame_invs.
      assert (G: hex_to_bin_invs (m Ⓑ[s + sio j]) (s3 R_RSP) ((Addr x,st)::t') = None).
      { unfold hex_to_bin_invs. unfold lk_hex_to_bin_amd64 in NOCODE.
        repeat first
        [ reflexivity | discriminate EXIT | discriminate NOCODE
        | match goal with |- context [match ?n with _ => _ end] => destruct n end ]. }
      rewrite G. reflexivity.
    - apply satisfies_all_frame.
      + intros v IN'. repeat destruct IN' as [<-|IN']; [prove_noassign..|destruct IN'].
      + intros t' [x'' s''] START. eapply hex_to_bin_correct_lift. exact START. exact MDL3.
        unfold s3; rewrite !update_frame by discriminate; rewrite RDI. apply N.mod_small, BB. apply (getmem_bound _ _ 1). reflexivity.
    - intros x st t' NC. unfold uu_invs, uu_exit. unfold lk_hex_to_bin_amd64 in NC.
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
      all: pose proof (FR V_MEM64 ltac:(simpl; tauto)) as MEM'; pose proof (FR R_RBX ltac:(simpl; tauto)) as RBX';
           pose proof (FR R_RBP ltac:(simpl; tauto)) as RBP'; pose proof (FR R_R12 ltac:(simpl; tauto)) as R12';
           pose proof (FR R_R13 ltac:(simpl; tauto)) as R13'; pose proof (FR R_R14 ltac:(simpl; tauto)) as R14';
           pose proof (FR R_R15 ltac:(simpl; tauto)) as R15'; clear FR.
      all: assert (RA: s3 V_MEM64 Ⓠ[s3 R_RSP] = 0xffffffff8161ae81)
             by (rewrite S3M, S3R; rewrite getmem_setmem by lia; reflexivity).
      all: x64_step; rewrite ?RA; repeat x64_step.
      all: rewrite ?RBX', ?RBP', ?R12', ?R13', ?R14', ?R15', ?MEM' in *.
      all: rewrite ?S3M, ?S3R, ?S3BP, ?S312, ?S313, ?S314, ?S315 in *.
      all: rewrite ?RAX' in *.
      all: split; [clear - RB; mlia|]. all: repeat (split; [reflexivity|]). all: split; [exact PF|].
      all: exists j. all: split; [exact J|]. all: split; [reflexivity|]. all: split; [reflexivity|].
      all: split; [apply N.mod_small; apply hex16 in XD1; lia|].
      all: split; [ replace (1 + s + sio j) with (s + (sio j + 1)) by lia; apply (MPs _ j);
                    [apply MPstk; [lia|exact MPj] | destruct (sio_ok j J); lia]
                  | apply MPstk; [lia|exact MPj] ]. }
  { (* ae89: call hex_to_bin (second digit) *)
    destruct PRE as [RSP [R13 [R12 [RBP [PF [j [J [R15 [R14 [RBX [RDI MPj]]]]]]]]]]].
    x64_step.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s3 := S) end.
    apply (models_after_steps _ _ _ _ _ s3 nil _ s1 _ MDL1 uu_welltyped). intro MDL3.
    assert (S3M: s3 V_MEM64 = s1 V_MEM64 [Ⓠ rsp ⊖ 56 := 0xffffffff8161ae8e]).
    { unfold s3. repeat first [rewrite update_updated | rewrite update_frame by discriminate].
      f_equal; try (rewrite ?RSP; mlia). }
    assert (S3R: s3 R_RSP = rsp ⊖ 56).
    { unfold s3. repeat first [rewrite update_updated | rewrite update_frame by discriminate]; try (rewrite ?RSP; mlia). }
    assert (S3V: s3 R_RBP = s /\ s3 R_R12 = idx_tab /\ s3 R_R13 = out /\ s3 R_R14 = sio j /\ s3 R_R15 = j /\ s3 R_RBX = hex_to_bin_spec (m Ⓑ[s + sio j]))
      by (unfold s3; rewrite !update_frame by discriminate; repeat split; assumption).
    destruct S3V as [S3BP [S312 [S313 [S314 [S315 S3BX]]]]].
    assert (MP3: MP m s out rsp rbx rbp r12 r13 r14 r15 (s3 V_MEM64) j) by (rewrite S3M; apply MPstk; [lia|exact MPj]).
    assert (BB: forall k, m Ⓑ[k] < 2^32) by (intro k; eapply N.lt_le_trans; [apply (getmem_bound _ _ 1)|discriminate]).
    destruct (xd_at m s j PF CX SB J) as [XD1 XD2].
    eapply (call_leaf_ni uu_code lk_hex_to_bin_amd64 _ _
              (frame_invs [V_MEM64; R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] s3 (hex_to_bin_invs (m Ⓑ[s + (sio j + 1)]) (s3 R_RSP))) hex_to_bin_exit).
    - exact uu_sub_htb.
    - intros x st t' EXIT NOCODE. unfold frame_invs.
      assert (G: hex_to_bin_invs (m Ⓑ[s + (sio j + 1)]) (s3 R_RSP) ((Addr x,st)::t') = None).
      { unfold hex_to_bin_invs. unfold lk_hex_to_bin_amd64 in NOCODE.
        repeat first
        [ reflexivity | discriminate EXIT | discriminate NOCODE
        | match goal with |- context [match ?n with _ => _ end] => destruct n end ]. }
      rewrite G. reflexivity.
    - apply satisfies_all_frame.
      + intros v IN'. repeat destruct IN' as [<-|IN']; [prove_noassign..|destruct IN'].
      + intros t' [x'' s''] START. eapply hex_to_bin_correct_lift. exact START. exact MDL3.
        unfold s3; rewrite !update_frame by discriminate; rewrite RDI. apply N.mod_small, BB. apply (getmem_bound _ _ 1). reflexivity.
    - intros x st t' NC. unfold uu_invs, uu_exit. unfold lk_hex_to_bin_amd64 in NC.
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
      all: pose proof (FR V_MEM64 ltac:(simpl; tauto)) as MEM'; pose proof (FR R_RBX ltac:(simpl; tauto)) as RBX';
           pose proof (FR R_RBP ltac:(simpl; tauto)) as RBP'; pose proof (FR R_R12 ltac:(simpl; tauto)) as R12';
           pose proof (FR R_R13 ltac:(simpl; tauto)) as R13'; pose proof (FR R_R14 ltac:(simpl; tauto)) as R14';
           pose proof (FR R_R15 ltac:(simpl; tauto)) as R15'; clear FR.
      all: assert (RA: s3 V_MEM64 Ⓠ[s3 R_RSP] = 0xffffffff8161ae8e)
             by (rewrite S3M, S3R; rewrite getmem_setmem by lia; reflexivity).
      all: x64_step; rewrite ?RA; repeat x64_step.
      all: rewrite ?RBX', ?RBP', ?R12', ?R13', ?R14', ?R15', ?MEM' in *.
      all: rewrite ?S3M, ?S3R, ?S3BP, ?S312, ?S313, ?S314, ?S315, ?S3BX in *.
      all: rewrite ?RAX' in *.
      all: set (M2 := s1 V_MEM64 [Ⓠ rsp ⊖ 56 := 0xffffffff8161ae8e]) in *.
      all: assert (MP2: MP m s out rsp rbx rbp r12 r13 r14 r15 M2 j) by (apply MPstk; [lia|exact MPj]).
      all: assert (IX: M2 Ⓑ[idx_tab + j] = idx j)
             by (replace (idx_tab + j) with (si_tab + (16 + j)) by (unfold idx_tab, si_tab; lia);
                 rewrite (MPt _ j) by (exact MP2 || lia);
                 replace (si_tab + (16 + j)) with (idx_tab + j) by (unfold idx_tab, si_tab; lia); apply TB, J).
      all: rewrite IX.
      all: assert (CV: hex_to_bin_spec (m Ⓑ[s + sio j]) << 4 .| hex_to_bin_spec (m Ⓑ[s + (sio j + 1)]) = uv m s j)
             by (unfold uv; apply comb; apply hex16; assumption).
      all: rewrite CV.
      all: pose proof (MPw M2 j PF J MP2) as MP4E.
      all: pose proof MP4E as [A3 [B3 [C1 [C2 [C3 [C4 [C5 C6]]]]]]].
      all: bools.
      + (* last byte: return *)
        split; [left; split; [exact PF|]; split; [reflexivity|]; split; [intros k K; apply A3; lia | exact B3]|].
        split; [clear - RB; mlia|].
        split; [rewrite <- (getmem_mod_l _ _ _ _ (8 + (rsp ⊖ 56))); replace ((8 + (rsp ⊖ 56)) mod 2^64) with (rsp ⊖ 48) by (clear - RB; mlia); exact C6|].
        split; [rewrite <- (getmem_mod_l _ _ _ _ (16 + (rsp ⊖ 56))); replace ((16 + (rsp ⊖ 56)) mod 2^64) with (rsp ⊖ 40) by (clear - RB; mlia); exact C5|].
        split; [rewrite <- (getmem_mod_l _ _ _ _ (24 + (rsp ⊖ 56))); replace ((24 + (rsp ⊖ 56)) mod 2^64) with (rsp ⊖ 32) by (clear - RB; mlia); exact C4|].
        split; [rewrite <- (getmem_mod_l _ _ _ _ (32 + (rsp ⊖ 56))); replace ((32 + (rsp ⊖ 56)) mod 2^64) with (rsp ⊖ 24) by (clear - RB; mlia); exact C3|].
        split; [rewrite <- (getmem_mod_l _ _ _ _ (40 + (rsp ⊖ 56))); replace ((40 + (rsp ⊖ 56)) mod 2^64) with (rsp ⊖ 16) by (clear - RB; mlia); exact C2|].
        rewrite <- (getmem_mod_l _ _ _ _ (48 + (rsp ⊖ 56))); replace ((48 + (rsp ⊖ 56)) mod 2^64) with (rsp ⊖ 8) by (clear - RB; mlia); exact C1.
      + (* next byte *)
        assert (SX: (M2 [Ⓑ out + idx j := uv m s j]) Ⓑ[j ⊖ 2113562495] = sio (j+1)).
        { rewrite <- getmem_mod_l. replace ((j ⊖ 2113562495) mod 2^64) with (si_tab + (j+1)).
          rewrite (MPt _ (j+1)) by (exact MP4E || lia). apply TB. lia.
          unfold msub, si_tab. rewrite N.mod_mod by discriminate. try rewrite (N.mod_small j) by lia.
          try rewrite (N.mod_small 2113562495) by reflexivity. rewrite N.mod_small; [lia|]. change (2^64) with 18446744073709551616. lia. }
        rewrite SX.
        split; [clear - RB; mlia|]. repeat (split; [reflexivity|]). split; [exact PF|].
        exists (j+1). split; [lia|]. split; [rewrite N.add_comm; apply N.mod_small; lia|]. split; [reflexivity|].
        split; [apply (MPs _ (j+1)); [exact MP4E | destruct (sio_ok (j+1) ltac:(lia)); lia] | exact MP4E]. }
  { destruct PRE as [MEM [RDI [RSI [RSP [RBX [RBP [R12 [R13 [R14 R15]]]]]]]]].
    repeat x64_step. repeat split; first [reflexivity|assumption]. }
  { (* af23: call uuid_is_valid *)
    destruct PRE as [MEM [RDI [R8 [RSP [RBX [RBP [R12 [R13 [R14 R15]]]]]]]]].
    x64_step.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s3 := S) end.
    apply (models_after_steps _ _ _ _ _ s3 nil _ s1 _ MDL1 uu_welltyped). intro MDL3.
    assert (S3M: s3 V_MEM64 = M1 m rsp).
    { unfold s3. repeat first [rewrite update_updated | rewrite update_frame by discriminate]. try rewrite MEM. try unfold M1.
      f_equal; try (rewrite ?RSP; mlia). }
    assert (S3R: s3 R_RSP = rsp ⊖ 8).
    { unfold s3. repeat first [rewrite update_updated | rewrite update_frame by discriminate]; try (rewrite ?RSP; mlia). }
    assert (S3RDI: s3 R_RDI = s) by (unfold s3; rewrite !update_frame by discriminate; exact RDI).
    eapply (call_leaf_ni uu_code lk_uuid_is_valid_amd64 _ _
              (frame_invs [V_MEM64; R_RDI; R_R8; R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] s3
                 (uuid_is_valid_invs (s3 V_MEM64) s (s3 R_RSP))) uuid_is_valid_exit).
    - exact uu_sub_valid.
    - intros x st t' EXIT NOCODE. unfold frame_invs.
      assert (G: uuid_is_valid_invs (s3 V_MEM64) s (s3 R_RSP) ((Addr x,st)::t') = None).
      { unfold uuid_is_valid_invs. unfold lk_uuid_is_valid_amd64 in NOCODE.
        repeat first
        [ reflexivity | discriminate EXIT | discriminate NOCODE
        | match goal with |- context [match ?n with _ => _ end] => destruct n end ]. }
      rewrite G. reflexivity.
    - apply satisfies_all_frame.
      + intros v IN'. repeat destruct IN' as [<-|IN']; [prove_noassign..|destruct IN'].
      + intros t' [x'' s''] START. eapply uuid_is_valid_correct_lift. exact START. exact MDL3. reflexivity. exact S3RDI. reflexivity.
    - intros x st t' NC. unfold uu_invs, uu_exit. unfold lk_uuid_is_valid_amd64 in NC.
      repeat first
      [ split | reflexivity | (exfalso; apply NC; reflexivity)
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    - intros [[x|i'] st] t'; reflexivity.
    - intros [[x|i'] st] t'; reflexivity.
    - intros x st t' X. unfold uuid_is_valid_exit in X. addr_cases X; discriminate.
    - split; reflexivity.
    - intros. split; reflexivity.
    - intros a' s' t2 ENTRY' UT PRE.
      unfold get_postcondition in PRE.
      destruct (uuid_is_valid_exit _) eqn:EX; [|destruct PRE].
      unfold uuid_is_valid_exit in EX. addr_cases EX.
      all: cbv beta iota zeta delta [frame_invs uuid_is_valid_invs] in PRE; destruct PRE as [[POST RSP'] FR].
      all: pose proof (FR V_MEM64 ltac:(simpl; tauto)) as MEM'; pose proof (FR R_R8 ltac:(simpl; tauto)) as R8'; pose proof (FR R_RDI ltac:(simpl; tauto)) as RDI';
           pose proof (FR R_RBX ltac:(simpl; tauto)) as RBX'; pose proof (FR R_RBP ltac:(simpl; tauto)) as RBP';
           pose proof (FR R_R12 ltac:(simpl; tauto)) as R12'; pose proof (FR R_R13 ltac:(simpl; tauto)) as R13';
           pose proof (FR R_R14 ltac:(simpl; tauto)) as R14'; pose proof (FR R_R15 ltac:(simpl; tauto)) as R15'; clear FR.
      all: assert (RA: s3 V_MEM64 Ⓠ[s3 R_RSP] = 0xffffffff8161af28)
             by (rewrite S3M, S3R; unfold M1; rewrite getmem_setmem by lia; reflexivity).
      all: x64_step; rewrite ?RA; repeat x64_step.
      all: assert (S3V: s3 R_RBX = rbx /\ s3 R_RBP = rbp /\ s3 R_R12 = r12 /\ s3 R_R13 = r13 /\ s3 R_R14 = r14 /\ s3 R_R15 = r15 /\ s3 R_R8 = out)
             by (unfold s3; rewrite !update_frame by discriminate; repeat split; assumption).
      all: destruct S3V as [S3BX [S3BP [S312 [S313 [S314 [S315 S38]]]]]].
      all: rewrite ?RBX', ?RBP', ?R12', ?R13', ?R14', ?R15', ?R8', ?RDI', ?S3RDI in *.
      all: rewrite ?S3M, ?S3R, ?S3BX, ?S3BP, ?S312, ?S313, ?S314, ?S315, ?S38 in *.
      all: rewrite ?mm by lia.
      all: change (8+8) with 16; change (8+16) with 24; change (8+24) with 32; change (8+32) with 40; change (8+40) with 48.
      all: try (assert (EQM: M1 m rsp [Ⓠ rsp ⊖ 8 := r15] [Ⓠ rsp ⊖ 16 := r14] [Ⓠ rsp ⊖ 24 := r13] [Ⓠ rsp ⊖ 32 := r12]
                     [Ⓠ rsp ⊖ 40 := rbp] [Ⓠ rsp ⊖ 48 := rbx] = Mp m rsp r15 r14 r13 r12 rbp rbx) by reflexivity;
                rewrite EQM).
      + (* invalid *)
        destruct POST as [[RAX1 _]|[RAX0 [i [I [PF G]]]]]. rewrite RAX1 in BC; discriminate BC.
        split; [right; split; [|split; [reflexivity|]] | split; [clear - RB; mlia|repeat split]].
        intro H. rewrite ug_M1 in G by (assumption || lia). rewrite H in G by lia. discriminate G.
        intros a NO. apply M1B; assumption.
      + (* valid *)
        destruct POST as [[RAX1 PF]|[RAX0 _]]; [|rewrite RAX0 in BC; discriminate BC].
        apply up_M1 in PF; try (assumption || lia).
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact PF|].
        exists 0. split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [|exact MP0].
        destruct MP0 as [_ [FRM _]]. cbn [sio]. rewrite N.add_0_r. apply FRM.
        rewrite <- (N.add_0_r s). apply nov_pre with (n:=36). exact NSO. lia.
        rewrite <- (N.add_0_r s). apply nov_pre with (n:=36). exact NSS. lia.
      + destruct POST as [[RAX1 _]|[RAX0 [i [I [PF G]]]]]. rewrite RAX1 in BC; discriminate BC.
        split; [right; split; [|split; [reflexivity|]] | split; [clear - RB; mlia|repeat split]].
        intro H. rewrite ug_M1 in G by (assumption || lia). rewrite H in G by lia. discriminate G.
        intros a NO. apply M1B; assumption.
      + destruct POST as [[RAX1 PF]|[RAX0 _]]; [|rewrite RAX0 in BC; discriminate BC].
        apply up_M1 in PF; try (assumption || lia).
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact PF|].
        exists 0. split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [|exact MP0].
        destruct MP0 as [_ [FRM _]]. cbn [sio]. rewrite N.add_0_r. apply FRM.
        rewrite <- (N.add_0_r s). apply nov_pre with (n:=36). exact NSO. lia.
        rewrite <- (N.add_0_r s). apply nov_pre with (n:=36). exact NSS. lia. }
Qed.

Theorem uu_correct:
  forall prog (SUB: uu_code ⊆2 prog)
         st t st' x' m s out rsp rbx rbp r12 r13 r14 r15
         (ENTRY: startof t (x',st') = (Addr 0xffffffff8161af20,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (RDI: st R_RDI = s) (RSI: st R_RSI = out) (RSP: st R_RSP = rsp)
         (RBX: st R_RBX = rbx) (RBP: st R_RBP = rbp) (R12: st R_R12 = r12) (R13: st R_R13 = r13)
         (R14: st R_R14 = r14) (R15: st R_R15 = r15)
         (SB: s + 36 < 2^64) (OB: out + 16 < 2^64) (CX: ctype_x m) (TB: tabs_ok m)
         (NSO: ~ overlap 64 s 36 out 16) (NSS: ~ overlap 64 s 36 (rsp ⊖ 56) 56)
         (NOS: ~ overlap 64 out 16 (rsp ⊖ 56) 56) (NCK: ~ overlap 64 ctype_tab 256 (rsp ⊖ 56) 56)
         (NTO: ~ overlap 64 si_tab 32 out 16) (NTS: ~ overlap 64 si_tab 32 (rsp ⊖ 56) 56),
  satisfies_all prog (uu_invs m s out rsp rbx rbp r12 r13 r14 r15) uu_exit ((x',st')::t).
Proof. intros. lift_to_prog uu_code uu_invs uu_correct_lift. Qed.
