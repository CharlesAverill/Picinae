(* i386 aggregate return: hidden result pointer is popped by RET 4. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common.
From Stdlib Require Import NArith.
Import X86Notations.
Open Scope N.
Definition i386_ret4:stmt:=
  Move R_EIP (Load (Var V_MEM32) (Var R_ESP) LittleE 4) $;
  Move R_ESP (BinOp OP_PLUS (Var R_ESP) (Word 4 32)) $;
  Move R_ESP (BinOp OP_PLUS (Var R_ESP) (Word 4 32)) $;
  Jmp (Var R_EIP).
Definition cdecl_sret_returned (s0:store) (value:N) (x:exit) (s:store):=
  x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)) /\
  s R_EAX=value /\ s R_ESP=(s0 R_ESP+8) mod 2^32 /\ s V_MEM32=s0 V_MEM32 /\
  s R_EBX=s0 R_EBX /\ s R_ESI=s0 R_ESI /\ s R_EDI=s0 R_EDI /\ s R_EBP=s0 R_EBP /\
  s A_READ=s0 A_READ /\ s A_WRITE=s0 A_WRITE.
Lemma cdecl_sret_ret_step:forall p ret s0 value s x s',
  p s ret=Some (3,i386_ret4) ->cdecl_leaf_post s0 value s ->can_step p ((x,s'),(Addr ret,s)) ->
  cdecl_sret_returned s0 value x s'.
Proof.
  intros p ret s0 value s x s' LOOK POST STEP. inversion STEP;subst.
  rewrite LOOK in LU. injection LU as SZ CODE. subst sz q.
  unfold i386_ret4 in XS. step_stmt XS. psimpl in XS.
  destruct XS as [[STORE JUMP] ACC]. rewrite STORE,JUMP.
  unfold cdecl_sret_returned. psimpl.
  unfold cdecl_leaf_post,cdecl_leaf_frame in POST.
  destruct POST as (AX & MEM & SP & BX & SI & DI & BP & RD & WR).
  rewrite AX,MEM,SP,BX,SI,DI,BP,RD,WR. repeat split;reflexivity.
Qed.
