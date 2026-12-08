(* ns_get32 ns_put16 ns_put32 -- network-order (big-endian) loads and stores
   (musl x86_64, C)

   SEMANTICS
   ---------
   musl's src/network/ns_parse.c:

       unsigned long ns_get32(const unsigned char *cp)
       { return cp[0]<<24 | cp[1]<<16 | cp[2]<<8 | cp[3]; }
       void ns_put16(unsigned s, unsigned char *cp)
       { *cp++ = s>>8; *cp++ = s; }
       void ns_put32(unsigned long l, unsigned char *cp)
       { *cp++ = l>>24; *cp++ = l>>16; *cp++ = l>>8; *cp++ = l; }

   compiled to a dword load + BSWAP (decomposed by the lifter into masks and
   shifts of overlapping little-endian loads), ROL AX,8 + a word store, and
   BSWAP + a dword store.  The lemmas get32_be, put16_be, put32_be identify
   these with Picinae's big-endian getmem/setmem (BigE); get32_be by bit
   blasting the dword (revbytes), the stores byte by byte (setmem_succ).

   SPECIFICATION (resolver helpers; RFC 1035 network byte order)
   -------------------------------------------------------------
     ns_get32 reads the 32-bit big-endian value at cp; ns_put16 / ns_put32
     write s (low 16 bits) / l (low 32 bits) at cp in big-endian order.

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            ns_get32 at 0x5ab40, ns_put16 at 0x5ab47, ns_put32 at 0x5ab51
            (Ghidra image base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq (tools/ghidra-lifter) with
            --globalAddressing; see programs/ns_{get32,put16,put32}_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   ns_get32: RDI = cp.  ns_put16/ns_put32: RDI = s/l, RSI = cp.
            m = memory.  No precondition.
   Output:  At the RET: ns_get32: RAX = getmem 64 BigE 4 m cp, memory
            unchanged; ns_put16: memory = setmem 64 BigE 2 m cp s;
            ns_put32: memory = setmem 64 BigE 4 m cp l.  RSP and RBX, RBP,
            R12-R15 unchanged.
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.ns_get32_amd64 CoqEtTu.programs.ns_put16_amd64 CoqEtTu.programs.ns_put32_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia Bool.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi.
Open Scope N.

Lemma setbyte_mod8: forall m a n w, setbyte m a n w = setbyte m a (n mod 2^8) w.
Proof. intros. unfold setbyte. rewrite N.mod_mod by discriminate. reflexivity. Qed.

Lemma put16_be: forall (m:memory) a v,
  m [Ⓦa := v << 8 .| v mod 2^16 >> 8] = setmem 64 BigE 2 m a v.
Proof.
  intros. rewrite (setmem_succ 64 LittleE 1), (setmem_succ 64 BigE 1), !setmem_1.
  rewrite (setbyte_mod8 _ a), (setbyte_mod8 _ a (v >> 1*8)).
  rewrite (setbyte_mod8 _ (N.succ a)), (setbyte_mod8 _ (N.succ a) (v mod 2^(1*8))).
  replace ((v << 8 .| v mod 2^16 >> 8) mod 2^8) with ((v >> 1*8) mod 2^8) by (bitblast_upto 8).
  replace (((v << 8 .| v mod 2^16 >> 8) >> 8) mod 2^8) with ((v mod 2^(1*8)) mod 2^8) by (bitblast_upto 8).
  reflexivity.
Qed.

Definition bsw32 (v:N) := (v .& 4278190080) >> 24 .| (v .& 16711680) >> 8 .| (v .& 65280) << 8 .| v << 24.

Lemma setbyte_cong: forall m m' a n n' w, m = m' -> n mod 2^8 = n' mod 2^8 -> setbyte m a n w = setbyte m' a n' w.
Proof. intros m m' a n n' w E N. subst m'. rewrite (setbyte_mod8 m a n), N, <- setbyte_mod8. reflexivity. Qed.

Lemma put32_be: forall (m:memory) a v, m [Ⓓa := bsw32 v] = setmem 64 BigE 4 m a v.
Proof.
  intros. rewrite (setmem_succ 64 LittleE 3), (setmem_succ 64 LittleE 2), (setmem_succ 64 LittleE 1).
  rewrite (setmem_succ 64 BigE 3), (setmem_succ 64 BigE 2), (setmem_succ 64 BigE 1), !setmem_1.
  unfold bsw32.
  repeat (apply setbyte_cong; [|bitblast_upto 8]).
  reflexivity.
Qed.

Lemma lowread: forall (m:memory) p k, k <= 4 -> getmem 64 LittleE k m p = (m Ⓓ[p]) mod 2^(k*8).
Proof.
  intros m p k K. replace 4 with (k + (4 - k)) by lia. rewrite getmem_split. unfold cbits.
  rewrite <- N.land_ones, N.land_lor_distr_l.
  rewrite N.land_ones, N.shiftl_mul_pow2, N.mod_mul by (apply N.pow_nonzero; discriminate).
  rewrite N.land_ones, N.mod_small by apply getmem_bound. reflexivity.
Qed.

Lemma get32_be: forall (m:memory) p,
  (m Ⓓ[p] .& 4278190080) >> 24 .| (getmem 64 LittleE 3 m p .& 16711680) >> 8
  .| (m Ⓦ[p] .& 65280) << 8 .| m Ⓑ[p] << 24 = getmem 64 BigE 4 m p.
Proof.
  intros. rewrite (lowread m p 3), (lowread m p 2), (lowread m p 1) by lia.
  rewrite (getmem_revbytes 64 BigE LittleE) by discriminate.
  rewrite <- (N.mod_small (m Ⓓ[p]) (2^32)) by apply getmem_bound.
  generalize (m Ⓓ[p]); intro x.
  bitblast_upto 32.
Qed.

Definition nb_exit (r:N) (t:trace) :=
  match t with (Addr a,_)::_ => a =? r | _ => false end.

(* post: RAX = fr m x y (when given) and memory = fm m x y *)
Definition nb_invs (e r:N) (fr:option (memory -> N -> N -> N)) (fm:memory -> N -> N -> memory)
           (s0:store) (m x y:N) (t:trace) :=
  match t with (Addr a,s)::_ =>
    if a =? e then Some (s V_MEM64 = m /\ s R_RDI = x /\ s R_RSI = y /\ s R_RSP = s0 R_RSP /\ callee_saved_eq s0 s)
    else if a =? r then
      Some (match fr with Some f => s R_RAX = f m x y | None => True end /\
            s V_MEM64 = fm m x y /\ s R_RSP = s0 R_RSP /\ callee_saved_eq s0 s)
    else None
  | _ => None end.

Ltac nb_tac wt :=
  intros prog s0 t s' x' m x y P ENTRY MDL MEM X Y;
  eapply satisfies_all_pmono; [exact P| |];
  [ intros a s1 t1 EXIT NOCODE; unfold nb_invs, nb_exit in *;
    repeat match goal with |- context [a =? ?e] => destruct (N.eqb_spec a e) as [->|_] end;
    first [discriminate NOCODE | discriminate EXIT | reflexivity]
  | ];
  intros [x1 s1] t1 START; rewrite ENTRY in START;
  apply prove_invs;
  [ simpl; rewrite START; x64_step; conj_tac; apply callee_saved_eq_refl
  | intros tt1 aa1 ss1 tt2 UT SPL PRE;
    erewrite startof_prefix in START; try eassumption;
    eapply models_at_invariant; try eassumption; [exact wt|]; intro MDL1;
    destruct_inv 64 PRE;
    destruct PRE as [MEM' [X' [Y' [RSP CS]]]];
    repeat x64_step; cbv beta iota ].

Theorem ns_get32_correct:
  forall prog s t s' x' m x y (P: prog_subset ns_get32_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x15ab40, s)) (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (X: s R_RDI = x) (Y: s R_RSI = y),
  satisfies_all prog (nb_invs 0x15ab40 0x15ab46 (Some (fun m x _ => getmem 64 BigE 4 m x)) (fun m _ _ => m) s m x y)
                (nb_exit 0x15ab46) ((x',s')::t).
Proof. nb_tac ns_get32_amd64.welltyped. split. rewrite <- get32_be. reflexivity. conj_tac. Qed.

Theorem ns_put16_correct:
  forall prog s t s' x' m x y (P: prog_subset ns_put16_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x15ab47, s)) (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (X: s R_RDI = x) (Y: s R_RSI = y),
  satisfies_all prog (nb_invs 0x15ab47 0x15ab50 None (fun m x y => setmem 64 BigE 2 m y x) s m x y)
                (nb_exit 0x15ab50) ((x',s')::t).
Proof. nb_tac ns_put16_amd64.welltyped. split. exact I. split. rewrite <- put16_be. reflexivity. conj_tac. Qed.

Theorem ns_put32_correct:
  forall prog s t s' x' m x y (P: prog_subset ns_put32_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x15ab51, s)) (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (X: s R_RDI = x) (Y: s R_RSI = y),
  satisfies_all prog (nb_invs 0x15ab51 0x15ab55 None (fun m x y => setmem 64 BigE 4 m y x) s m x y)
                (nb_exit 0x15ab55) ((x',s')::t).
Proof. nb_tac ns_put32_amd64.welltyped. split. exact I. split. rewrite <- put32_be. reflexivity. conj_tac. Qed.
