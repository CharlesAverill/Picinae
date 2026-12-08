(* A contract for calling malloc (reached through the PLT, so its code is
   whatever the dynamic linker binds; it is not part of the verified code).

   malloc_contract pc f keep s1: entered at f in state s1, the program pc
   leaves its code only by returning to the return address s1[RSP]; there RSP
   has gone up by 8, RBX, RBP, R12-R15 and DF are preserved, every byte in the
   caller-chosen set keep is unchanged, and RAX is either 0 or the start of a
   block of s1's RDI bytes that is disjoint from keep.  This is what a caller
   relies on from malloc: the allocator only touches memory it owns, and a
   returned block is fresh.  Callers take this as a hypothesis for the states
   they can pass.

   Model:   Written by Claude Opus 5.5 (claude-opus-5-5), an AI model by
            Anthropic, and machine-checked by Rocq. *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_compose CoqEtTu.lib.x64_callback.
Open Scope N.

Definition malloc_post (keep:N -> Prop) (s1 st:store) :=
  st R_RSP = s1 R_RSP ⊕ 8 /\ callee_saved_eq s1 st /\ st R_DF = s1 R_DF /\
  (forall a, keep a -> st V_MEM64 Ⓑ[a] = s1 V_MEM64 Ⓑ[a]) /\
  (st R_RAX = 0 \/ forall a, keep a -> ~ msub 64 a (st R_RAX) < s1 R_RDI).

Definition malloc_contract (pc:program) (f:N) (keep:N -> Prop) (s1:store) :=
  forall t xs', startof t xs' = (Addr f, s1) ->
  satisfies_all pc (ret_invs (cb_ret s1) (malloc_post keep s1)) (ret_exit (cb_ret s1)) (xs'::t).

(* 8-byte reads inside a kept window *)
Lemma keep_q: forall (M M':memory) base L j,
  (forall a, msub 64 a base < L -> M' Ⓑ[a] = M Ⓑ[a]) -> j + 8 <= L -> L < 2^62 ->
  M' Ⓠ[base ⊕ j] = M Ⓠ[base ⊕ j].
Proof.
  intros M M' base L j K J B. apply getmem_frame_mem. intros a' A'.
  rewrite <- !getmem_1 with (e:=LittleE). apply K.
  unfold msub in *. change (2^64) with 18446744073709551616 in *. lia.
Qed.
