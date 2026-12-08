(* Original-source memmove specification and directional overlap obligations. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_binary_call i386_memory i386_memory_copy i386_stack i386_stack4 i386_deep_stack.
From Picinae.coqettu.codex.x86 Require Import i386_forward_copy i386_reverse_copy.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition memory_move_reverse s0:=msub 32(cdecl_arg s0)(binary_arg2 s0)<memory_copy_count s0.
Definition memory_move_pre s0:=models x86typctx s0 /\s0 R_DF=0 /\
 ~overlap 32(msub 32(s0 R_ESP)8)12(cdecl_arg s0)(memory_copy_count s0) /\
 ~overlap 32(msub 32(s0 R_ESP)8)8(binary_arg2 s0)(memory_copy_count s0) /\
 (memory_move_reverse s0 ->cdecl_arg s0+memory_copy_count s0<=2^32 /\binary_arg2 s0+memory_copy_count s0<=2^32).
Definition memory_move_reverse_memory s0 j:=reverse_copy_bytes(s0 V_MEM32)(binary_arg2 s0)(cdecl_arg s0)(memory_copy_count s0)j(save_si_di_memory s0).
Definition memory_move_memory s0:=if memory_copy_count s0<=?msub 32(cdecl_arg s0)(binary_arg2 s0)
 then memory_copy_memory s0(memory_copy_count s0) else memory_move_reverse_memory s0(memory_copy_count s0).
Definition memory_move_reference s0:=s0[V_MEM32:=memory_move_memory s0].
Lemma memory_move_forward_pre:forall s0,memory_move_pre s0 ->memory_copy_count s0<=msub 32(cdecl_arg s0)(binary_arg2 s0) ->forward_copy_pre s0.
Proof. intros s0(MDL & DF & DEST & SOURCE & BOUNDS)SAFE;exact(conj MDL(conj DF(conj DEST(conj SOURCE SAFE)))). Qed.
Lemma copy_reverse_order:forall p q n,p<2^32 ->q<2^32 ->q+n<=2^32 ->msub 32 p q<n ->q<=p.
Proof.
 intros p q n PB QB QN BACK;destruct(N.le_gt_cases q p)as[LE|GT];[exact LE|].
 unfold msub in BACK;rewrite(N.mod_small q(2^32)QB),N.mod_small in BACK by(clear - PB QB GT;lia);clear - GT QN BACK;lia.
Qed.
Lemma memory_move_reverse_order:forall s0,memory_move_pre s0 ->memory_move_reverse s0 ->binary_arg2 s0<=cdecl_arg s0.
Proof.
 intros s0(_ & DF & DEST & SOURCE & BOUNDS)BACK;destruct(BOUNDS BACK)as[PN QN].
 apply(copy_reverse_order _ _ (memory_copy_count s0));first[unfold cdecl_arg,binary_arg2;apply getmem_bound|exact QN|exact BACK].
Qed.
Lemma memory_move_reverse_source:forall s0 j,memory_move_pre s0 ->memory_move_reverse s0 ->j<memory_copy_count s0 ->
 getmem 32 LittleE 1(memory_move_reverse_memory s0 j)(binary_arg2 s0+(memory_copy_count s0-(j+1)))=
 getmem 32 LittleE 1(s0 V_MEM32)(binary_arg2 s0+(memory_copy_count s0-(j+1))).
Proof.
 intros s0 j PRE BACK J;pose proof(memory_move_reverse_order s0 PRE BACK)as QP.
 destruct PRE as(MDL & DF & DEST & SOURCE & BOUNDS);destruct(BOUNDS BACK)as[PN QN].
 unfold memory_move_reverse_memory;rewrite reverse_copy_unread by assumption;unfold save_si_di_memory.
 rewrite !descending_stack_read with(total:=8)(n:=memory_copy_count s0)(off:=memory_copy_count s0-(j+1)) by(first[exact SOURCE|clear - J;lia]);reflexivity.
Qed.
Lemma memory_move_reverse_step:forall s0 j,
 setmem 32 LittleE 1(memory_move_reverse_memory s0 j)(cdecl_arg s0+(memory_copy_count s0-(j+1)))
 (getmem 32 LittleE 1(s0 V_MEM32)(binary_arg2 s0+(memory_copy_count s0-(j+1))))=memory_move_reverse_memory s0(j+1).
Proof. intros;unfold memory_move_reverse_memory;rewrite reverse_copy_succ;reflexivity. Qed.
Lemma memory_move_contents:forall s0,memory_copy_contents s0(memory_move_memory s0).
Proof.
 intro s0;unfold memory_move_memory;destruct(memory_copy_count s0<=?msub 32(cdecl_arg s0)(binary_arg2 s0)).
 - apply memory_copy_contents_result.
 - unfold memory_copy_contents,memory_move_reverse_memory;apply reverse_copy_result;pose proof(memory_copy_count_bound s0)as NB;clear - NB;lia.
Qed.
Lemma memory_move_reverse_frame:forall s0 j,j<=memory_copy_count s0 ->memory_region_frame(save_si_di_memory s0)(memory_move_reverse_memory s0 j)(cdecl_arg s0)(memory_copy_count s0).
Proof.
 intros s0 j J a count NO;unfold memory_move_reverse_memory;apply reverse_copy_tail_frame;[exact J|].
 eapply noverlap_shrink with(a1:=cdecl_arg s0)(len1:=memory_copy_count s0);[|exact NO].
 rewrite add_msub_l,N.mod_small by(pose proof(memory_copy_count_bound s0)as NB;clear - NB;lia);clear - J;lia.
Qed.
Lemma memory_move_reverse_saved_slot:forall s0 j depth,memory_move_pre s0 ->j<=memory_copy_count s0 ->depth<=8 ->
 getmem 32 LittleE 4(memory_move_reverse_memory s0 j)(msub 32(s0 R_ESP)depth)=getmem 32 LittleE 4(save_si_di_memory s0)(msub 32(s0 R_ESP)depth).
Proof.
 intros s0 j depth(_ & DF & DEST & SOURCE & BOUNDS)J DEP;apply memory_move_reverse_frame;[exact J|];apply noverlap_symmetry.
 eapply noverlap_shrink with(a1:=msub 32(s0 R_ESP)8)(len1:=12);[|exact DEST].
 rewrite stack_depth_difference,msub_sub by(clear - DEP;lia);rewrite N.mod_small by(clear - DEP;lia);clear - DEP;lia.
Qed.
Lemma memory_move_return_address:forall s0,memory_move_pre s0 ->getmem 32 LittleE 4(memory_move_memory s0)(s0 R_ESP)=getmem 32 LittleE 4(s0 V_MEM32)(s0 R_ESP).
Proof.
 intros s0 PRE;unfold memory_move_memory;destruct(memory_copy_count s0<=?msub 32(cdecl_arg s0)(binary_arg2 s0))eqn:FWD.
 - apply forward_copy_return_address;apply memory_move_forward_pre;[exact PRE|apply N.leb_le;exact FWD].
 - pose proof(memory_move_reverse_saved_slot s0(memory_copy_count s0)0 PRE ltac:(clear;lia)ltac:(clear;lia))as RA.
   rewrite msub_0_r,!getmem_mod_l in RA;pose proof(save_si_di_stack_word s0 0 ltac:(clear;lia))as OLD.
   rewrite N.add_0_l in OLD;rewrite OLD in RA;exact RA.
Qed.
