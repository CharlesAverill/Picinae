(* ucs2_strscpy -- Copies a NUL-terminated UCS-2 string of at most count 16-bit characters into dst
   (Linux 6.18.67, lib/ucs2_string.c, x86_64)

   SEMANTICS
   ---------
   Copies a NUL-terminated UCS-2 string of at most count 16-bit characters into dst. Returns
   the number of characters copied (excluding the NUL), or -E2BIG if count is 0 or the
   source does not fit, in which case dst is truncated and NUL-terminated.

   SPECIFICATION (see ../POSTCONDITIONS.md, "ucs2_strscpy")
   --------------------------------------------------
   n = 0: rax = -E2BIG and memory is unchanged. Otherwise, if the first NUL character of src
   is at index K < n, then rax = K and bytes 0 .. 2K+1 of dst equal those of src (memi,
   lk_copy.v), with all other memory unchanged. If src has no NUL in its first n characters,
   then rax = -E2BIG and memory is the copy of 2n bytes followed by a 16-bit 0 stored at dst
   + 2(n-1). Preconditions: n <= 0x3fffffff, so the WARN_ON path (ud2) is not taken, and
   dst[0, 2n) does not overlap src[0, 2n).

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol ucs2_strscpy at 0xffffffff81675090 (76 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_ucs2_strscpy_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   rdi = dst, rsi = src, rdx = count. Output: rax.
   Proof:
     Loop head 0xffffffff816750ab: k < n characters copied, all nonzero, and memory equals
     memi with 2k bytes copied.
   ucs2_strscpy_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_ucs2_strscpy_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset lk_scan lk_bitmap lk_swar lk_copy.
Open Scope N.

Theorem ucs2_strscpy_nwc: forall s2 s1, lk_ucs2_strscpy_amd64 s1 = lk_ucs2_strscpy_amd64 s2.
Proof. reflexivity. Qed.

Theorem ucs2_strscpy_welltyped: welltyped_prog x64typctx lk_ucs2_strscpy_amd64.
Proof. exact welltyped. Qed.

Theorem ucs2_strscpy_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_ucs2_strscpy_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition E2BIG := 18446744073709551609.

(* the first k 16-bit characters of s are nonzero *)
Definition nz2 (m:memory) s k := forall j, j < k -> m Ⓦ[s + 2*j] <> 0.

Lemma half_byte: forall (m:memory) p j, j < 2 -> m Ⓑ[p + j] = xbits (m Ⓦ[p]) (8*j) (8*j+8).
Proof.
  intros. assert (E := getmem_setmem_xbits 64 LittleE 1 j (1-j) m p (m Ⓦ[p]) ltac:(lia)).
  replace (j+1+(1-j)) with 2 in E by lia. rewrite setmem_getmem in E. rewrite E. f_equal; lia.
Qed.

Lemma cp_word: forall mem m d s i v, memi mem m d s i -> i + 2 < 2^64 -> v = m Ⓦ[s + i] ->
  memi (mem [Ⓦ d + i := v]) m d s (i + 2).
Proof.
  intros mem m d s i v MI IL V a. rewrite byte_setmem_cases by lia. rewrite MI, msub_add_distr. unfold cp.
  pose proof (msub_lt a d). set (t := msub 64 a d) in *.
  destruct (N.ltb_spec (msub 64 t i) 2) as [W|W].
    apply (proj1 (msub_window t i 2 ltac:(lia) ltac:(assumption) ltac:(lia))) in W.
    replace (msub 64 t i) with (t - i) by (rewrite msub_sub by lia; symmetry; apply N.mod_small; lia).
    replace (t <? i + 2) with true by (symmetry; apply N.ltb_lt; lia). subst v.
    rewrite <- half_byte by lia. f_equal. lia.
  assert (~ (i <= t < i + 2)) by (intro X; apply (msub_window t i 2) in X; lia).
  destruct (N.ltb_spec t i), (N.ltb_spec t (i+2)); try reflexivity; lia.
Qed.

Lemma src_read2: forall mem m d s n i j, memi mem m d s i -> i <= n -> ~ overlap 64 d n s n -> j + 2 <= n ->
  mem Ⓦ[s + j] = m Ⓦ[s + j].
Proof.
  intros mem m d s n i j MI IN NO J. apply getmem_frame_mem. intros a' A.
  rewrite <- !(getmem_1 _ LittleE).
  assert (E: a' mod 2^64 = (s + (j + msub 64 a' (s + j))) mod 2^64) by mlia.
  rewrite <- (getmem_mod_l _ _ _ mem a'), <- (getmem_mod_l _ _ _ m a'), E, !getmem_mod_l.
  apply (src_read mem m d s n i); try assumption. lia.
Qed.

Definition ucs2_strscpy_post (m:memory) d s n (mem':memory) rax :=
  (n = 0 /\ rax = E2BIG /\ mem' = m) \/
  (exists K, K < n /\ nz2 m s K /\ m Ⓦ[s + 2*K] = 0 /\ rax = K /\ memi mem' m d s (2*K+2)) \/
  (0 < n /\ nz2 m s n /\ rax = E2BIG /\ exists mem1, memi mem1 m d s (2*n) /\ mem' = mem1 [Ⓦ d + 2*(n-1) := 0]).

Definition ucs2_strscpy_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff816750b8 | 0xffffffff816750c7 | 0xffffffff816750d3 | 0xffffffff816750db => true
  | _ => false
  end | _ => false end.

Definition ucs2_strscpy_invs (m d s n rsp:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0xffffffff81675090 => Some (st V_MEM64 = m /\ st R_RDI = d /\ st R_RSI = s /\ st R_RDX = n /\ st R_RSP = rsp)
  | 0xffffffff816750ab => Some (st R_RDI = d /\ st R_RSI = s /\ st R_RDX = n /\ st R_RSP = rsp /\
                            exists k, k < n /\ st R_RAX = k /\ nz2 m s k /\ memi (st V_MEM64) m d s (2*k))
  | 0xffffffff816750b8 | 0xffffffff816750c7 | 0xffffffff816750d3 | 0xffffffff816750db =>
       Some (ucs2_strscpy_post m d s n (st V_MEM64) (st R_RAX) /\ st R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem ucs2_strscpy_correct_lift:
  forall st t st' x' m d s n rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81675090,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (D: st R_RDI = d) (S: st R_RSI = s) (N: st R_RDX = n) (RSP: st R_RSP = rsp)
         (NL: n <= 1073741823) (NO: ~ overlap 64 d (2*n) s (2*n)),
  satisfies_all lk_ucs2_strscpy_amd64 (ucs2_strscpy_invs m d s n rsp) ucs2_strscpy_exit ((x',st')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 NL NO. rename t1 into t.
  destruct_inv 64 PRE.
  { destruct PRE as [MEM [D [S [N RSP]]]].
    repeat x64_step; scan_subst; scan_bc.
    split; [|reflexivity]. left. split. assumption. split; reflexivity.
    exfalso. destruct (N.ltb_spec n 1073741823), (N.eqb_spec n 1073741823); try (vm_compute in BC0; discriminate); lia.
    split. reflexivity. split. reflexivity. split. reflexivity. split. reflexivity.
      exists 0. split. lia. split. reflexivity. split. intros j J. lia. change (2*0) with 0. apply memi_0. reflexivity. }
  { destruct PRE as [D [S [N [RSP [k [K [AX [NZ MI]]]]]]]].
    assert (RD: forall mem, memi mem m d s (2*k) -> mem Ⓦ[s + k*2] = m Ⓦ[s + k*2]).
      intros mem MI'. apply (src_read2 mem m d s (2*n) (2*k)); try assumption; lia.
    assert (STEP := cp_word _ m d s (2*k) _ MI ltac:(lia) eq_refl).
    repeat x64_step; scan_subst; scan_bc; rewrite (RD _ MI) in *; rewrite (N.mul_comm k 2) in *.
    (* NUL copied *)
    split; [|reflexivity]. right. left. exists k. split. assumption. split. assumption. split. assumption.
      split. reflexivity. exact STEP.
    (* count reached *)
    rewrite msub_sub, N.mod_small in BC0 by lia.
      split; [|reflexivity]. right. right. split. lia. split.
        intros j J. destruct (N.lt_ge_cases j k). apply NZ; assumption. replace j with k by lia. assumption.
      split. reflexivity. eexists. split. replace (2*n) with (2*k+2) by lia. exact STEP.
      assert (AE: (d ⊖ 2 + (1 + k) * 2) mod 2^64 = (d + 2*(n-1)) mod 2^64) by mlia.
      rewrite <- (setmem_mod_l _ _ _ _ (d ⊖ 2 + (1+k)*2)), AE, setmem_mod_l. reflexivity.
    (* next character *)
    assert (KN: k + 1 < n). rewrite msub_sub, N.mod_small in BC0 by lia. lia.
      split. reflexivity. split. reflexivity. split. reflexivity. split. reflexivity.
      exists (k+1). split. assumption. split. rewrite N.add_comm. apply N.mod_small. lia. split.
        intros j J. destruct (N.lt_ge_cases j k). apply NZ; assumption. replace j with k by lia. assumption.
      replace (2*(k+1)) with (2*k+2) by lia. exact STEP. }
Qed.

Theorem ucs2_strscpy_correct:
  forall prog (SUB: lk_ucs2_strscpy_amd64 ⊆2 prog)
         st t st' x' m d s n rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81675090,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (D: st R_RDI = d) (S: st R_RSI = s) (N: st R_RDX = n) (RSP: st R_RSP = rsp)
         (NL: n <= 1073741823) (NO: ~ overlap 64 d (2*n) s (2*n)),
  satisfies_all prog (ucs2_strscpy_invs m d s n rsp) ucs2_strscpy_exit ((x',st')::t).
Proof. intros. lift_to_prog lk_ucs2_strscpy_amd64 ucs2_strscpy_invs ucs2_strscpy_correct_lift. Qed.
