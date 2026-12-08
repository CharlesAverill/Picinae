(* stpcpy -- musl i386, required copying callee of non-leaf strcpy

   SEMANTICS / SPECIFICATION
   Copy the original source through its first NUL and return the destination
   terminator pointer. Source: local Linux man-pages6.9.1, stpcpy(3), paraphrased.
   Prove the actual alignment prefix, optimized word loop, byte tail and writes.

   PROVENANCE
   musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
   SHA256: 8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
   ELF0x2f380/global0x3f380, RET0x3f3f1, image base0x10000.
   Ghidra12.0 PUBLIC frozen strict typed lifter.
   Model: Written by Codex (OpenAI); checked by Rocq.

   INPUT / OUTPUT
   Destination/source at ESP+4/+8 and declared register widths. Every original
   nonzero source prefix's destination extent avoids the stack/argument window.
   Source word reads avoid saved stack words and preceding destination writes.
   No input length, stop witness, arbitrary count bound or alignment restriction.
   Execution supplies first NUL and copy length. Exact memory includes ESI/BX
   saves plus frozen-source byte copy and NUL, including optimized word stores.
   Preserve all callee-saved registers, permissions and original RA. Partial
   correctness in arbitrary containing programs; no termination/access claim.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import
  i386_common i386_stack i386_stack2 i386_strings i386_byte_copy i386_string_copy stpcpy_i386 i386_binary_call.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition stpcpy_frame (s0:store) (m:memory) (s:store):=
  s V_MEM32=m /\ s R_ESP=msub 32 (s0 R_ESP) 8 /\ s R_EDI=s0 R_EDI /\ s R_EBP=s0 R_EBP /\
  s A_READ=s0 A_READ /\ s A_WRITE=s0 A_WRITE.
Definition stpcpy_cursor (s0:store) (k:N) (s:store):=
  stpcpy_frame s0 (string_copy_memory s0 k) s /\ s R_EAX=(cdecl_arg s0+k) mod 2^32 /\
  s R_EDX=(binary_arg2 s0+k) mod 2^32 /\ nonzero_prefix (s0 V_MEM32) (binary_arg2 s0) k.
Definition stpcpy_post (s0 s:store):=exists k,first_nul (s0 V_MEM32) (binary_arg2 s0) k /\
  cdecl_leaf_frame (string_copy_reference s0 k) s /\ s R_EAX=(cdecl_arg s0+k) mod 2^32.
Definition stpcpy_invs (s0:store) (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
  | 0x3f380=>Some (s=s0)
  | 0x3f382=>Some (stpcpy_frame s0 (save_si_bx_memory s0) s)
  | 0x3f393 | 0x3f398 | 0x3f3c8 | 0x3f3e6=>Some (exists k,stpcpy_cursor s0 k s)
  | 0x3f3c0=>Some (exists k,stpcpy_cursor s0 k s /\
      s R_EBX=getmem 32 LittleE 4 (s0 V_MEM32) (binary_arg2 s0+k) /\
      zero_mask32 (getmem 32 LittleE 4 (s0 V_MEM32) (binary_arg2 s0+k))=0)
  | 0x3f3ef=>Some (exists k,stpcpy_frame s0 (string_copy_endmem s0 k) s /\
      s R_EAX=(cdecl_arg s0+k) mod 2^32 /\ first_nul (s0 V_MEM32) (binary_arg2 s0) k)
  | 0x3f3f1=>Some (stpcpy_post s0 s)
  | _=>None end | _=>None end.
Definition stpcpy_exit:=at_address 0x3f3f1.
Theorem stpcpy_correct_local:forall s0 (PRE0:string_copy_pre s0) t xs
  (ENTRY:startof t xs=(Addr 0x3f380,s0)),satisfies_all stpcpy_i386 (stpcpy_invs s0) stpcpy_exit (xs::t).
Proof.
  intros s0 PRE0 t xs ENTRY. apply prove_invs.
  - simpl. rewrite ENTRY. x86_step. reflexivity.
  - intros t1 a s t2 UT SPL PRE. clear - PRE PRE0. destruct_inv 32 PRE.
    + subst s. repeat x86_step. unfold stpcpy_frame,save_si_bx_memory. psimpl. repeat split;reflexivity.
    + unfold stpcpy_frame in PRE. destruct PRE as (MEM & SP & DI & BP & RD & WR).
      pose proof (getmem_bound 32 LittleE 4 (s0 V_MEM32) (4+s0 R_ESP)) as PBOUND.
      pose proof (getmem_bound 32 LittleE 4 (s0 V_MEM32) (8+s0 R_ESP)) as QBOUND.
      repeat x86_step.
      all: unfold stpcpy_cursor,stpcpy_frame;psimpl;elimstore;psimpl;rewrite !save_si_bx_stack_word by lia.
      all: exists 0;unfold string_copy_memory,copy_bytes;psimpl;unfold cdecl_arg,binary_arg2;
        rewrite !N.mod_small by assumption;repeat split;try reflexivity;try assumption;intros i I;lia.
    + destruct PRE as [k CUR]. unfold stpcpy_cursor,stpcpy_frame in CUR.
      destruct CUR as ((MEM & SP & DI & BP & RD & WR) & AX & DX & PREFIX).
      repeat x86_step.
      all: unfold stpcpy_cursor,stpcpy_frame;psimpl;elimstore;psimpl;exists k;repeat split;first[reflexivity|assumption].
    + destruct PRE as [k CUR]. unfold stpcpy_cursor,stpcpy_frame in CUR.
      destruct CUR as ((MEM & SP & DI & BP & RD & WR) & AX & DX & PREFIX).
      pose proof (string_copy_source_byte s0 k PRE0 PREFIX) as READ.
      pose proof (string_copy_bound s0 k PRE0 PREFIX) as BOUND.
      repeat x86_step.
      all: unfold stpcpy_cursor,stpcpy_frame;psimpl;elimstore;psimpl;rewrite READ in *.
      * apply N.eqb_eq in BC. exists k. split.
        -- unfold string_copy_endmem,copy_terminated. rewrite BC. repeat split;first[reflexivity|assumption].
        -- split;[reflexivity|]. split;[lia|]. split;assumption.
      * apply N.eqb_neq in BC. rewrite string_copy_step1.
        exists (k+1). repeat split;try reflexivity;try assumption;try (solve[f_equal;lia]).
        apply prefix_advance1;[exact PREFIX|rewrite getmem_mod_l;exact BC].
    + destruct PRE as [k [CUR [BX MASK]]]. unfold stpcpy_cursor,stpcpy_frame in CUR.
      destruct CUR as ((MEM & SP & DI & BP & RD & WR) & AX & DX & PREFIX).
      pose proof (getmem_bound 32 LittleE 4 (s0 V_MEM32) (binary_arg2 s0+k)) as WBOUND.
      repeat x86_step. unfold stpcpy_cursor,stpcpy_frame. psimpl;elimstore;psimpl.
      rewrite ?(N.mod_small _ _ WBOUND),string_copy_step4.
      exists (k+4). repeat split;try reflexivity;try assumption;try (solve[f_equal;lia]).
      apply prefix_advance4;[exact PREFIX|rewrite getmem_mod_l;exact MASK].
    + destruct PRE as [k CUR]. unfold stpcpy_cursor,stpcpy_frame in CUR.
      destruct CUR as ((MEM & SP & DI & BP & RD & WR) & AX & DX & PREFIX).
      pose proof (string_copy_source_word s0 k PRE0 PREFIX) as READ.
      repeat x86_step.
      all: unfold stpcpy_cursor,stpcpy_frame;psimpl;elimstore;psimpl;rewrite READ in *.
      * exists k. split;[repeat split;first[reflexivity|assumption]|]. split;[reflexivity|].
        unfold zero_mask32. psimpl. csimpl.
        pose proof BC as MASK.
        unfold N.lnot in MASK. cbn [N.ones] in MASK.
        rewrite (N.land_comm (_ ⊖ 16843009)) in MASK. exact MASK.
      * exists k. repeat split;first[reflexivity|assumption].
    + destruct PRE as [k CUR]. unfold stpcpy_cursor,stpcpy_frame in CUR.
      destruct CUR as ((MEM & SP & DI & BP & RD & WR) & AX & DX & PREFIX).
      pose proof (string_copy_source_byte s0 k PRE0 PREFIX) as READ.
      pose proof (string_copy_bound s0 k PRE0 PREFIX) as BOUND.
      repeat x86_step.
      all: unfold stpcpy_cursor,stpcpy_frame;psimpl;elimstore;psimpl;rewrite READ in *.
      * apply N.eqb_eq in BC. exists k. split.
        -- unfold string_copy_endmem,copy_terminated. rewrite BC. repeat split;first[reflexivity|assumption].
        -- split;[reflexivity|]. split;[lia|]. split;assumption.
      * apply N.eqb_neq in BC. rewrite string_copy_step1.
        exists (k+1). repeat split;try reflexivity;try assumption;try (solve[f_equal;lia]).
        apply prefix_advance1;[exact PREFIX|rewrite getmem_mod_l;exact BC].
    + destruct PRE as [k [F [AX FIRST]]]. unfold stpcpy_frame in F.
      destruct F as (MEM & SP & DI & BP & RD & WR).
      pose proof ((proj1 PRE0) R_ESP 32 eq_refl) as SPBOUND.
      pose proof ((proj1 PRE0) R_EBX 32 eq_refl) as BXBOUND.
      pose proof ((proj1 PRE0) R_ESI 32 eq_refl) as SIBOUND.
      repeat x86_step. unfold stpcpy_post,cdecl_leaf_frame,string_copy_reference. psimpl;elimstore;psimpl.
      rewrite !string_copy_saved_slot by (first[exact PRE0|exact (proj1 (proj2 FIRST))|lia]).
      rewrite saved_si_bx_load_bx,saved_si_bx_load_si by assumption.
      rewrite N.mod_small by exact SPBOUND. exists k. split;[exact FIRST|]. split;[repeat split;first[reflexivity|assumption]|exact AX].
Qed.
Theorem stpcpy_correct:forall prog (EXT:prog_subset stpcpy_i386 prog) s0 (PRE0:string_copy_pre s0) t xs
  (ENTRY:startof t xs=(Addr 0x3f380,s0)),satisfies_all prog (stpcpy_invs s0) stpcpy_exit (xs::t).
Proof.
  intros prog EXT s0 PRE0 t xs ENTRY. eapply satisfies_all_pmono;[exact EXT| |].
  - intros a s tl EX NO. unfold stpcpy_invs,stpcpy_i386 in *.
    destruct a as [|a];[reflexivity|].
    repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
  - intros xs' t' START. apply stpcpy_correct_local;[exact PRE0|]. rewrite START. exact ENTRY.
Qed.
Theorem stpcpy_returns:forall prog (EXT:prog_subset stpcpy_i386 prog) s0 (PRE0:string_copy_pre s0) t s x s'
  (ENTRY:startof t (Addr 0x3f3f1,s)=(Addr 0x3f380,s0))
  (XP:exec_prog prog ((x,s')::(Addr 0x3f3f1,s)::t)) (UT:unterminated stpcpy_exit t),
  exists k,first_nul (s0 V_MEM32) (binary_arg2 s0) k /\ string_copy_contents s0 k (s' V_MEM32) /\
    cdecl_returned (string_copy_reference s0 k) ((cdecl_arg s0+k) mod 2^32) x s' /\
    x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
  intros prog EXT s0 PRE0 t s x s' ENTRY XP UT.
  pose proof (stpcpy_correct prog EXT s0 PRE0 t (Addr 0x3f3f1,s) ENTRY) as SA.
  pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as INV.
  change (stpcpy_post s0 s) in INV. destruct INV as [k [FIRST [FRAME AX]]].
  assert (RETURN:cdecl_returned (string_copy_reference s0 k) (s R_EAX) x s').
  { eapply cdecl_ret_step with (p:=prog) (ret:=0x3f3f1) (s:=s).
    - apply EXT. reflexivity.
    - exact (conj eq_refl FRAME).
    - exact (exec_prog_final _ _ _ _ XP). }
  rewrite AX in RETURN. exists k. split;[exact FIRST|]. split.
  - rewrite (proj1 (proj2 (proj2 (proj2 RETURN)))). change (string_copy_contents s0 k (string_copy_endmem s0 k)).
    apply string_copy_contents_endmem;[exact PRE0|exact (proj1 (proj2 FIRST))].
  - split;[exact RETURN|]. pose proof (proj1 RETURN) as ADDRESS.
    change (x=Addr (getmem 32 LittleE 4 (string_copy_endmem s0 k) (s0 R_ESP))) in ADDRESS.
    rewrite string_copy_return_address in ADDRESS by (first[exact PRE0|exact (proj1 (proj2 FIRST))]). exact ADDRESS.
Qed.
