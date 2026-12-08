(* Binary-search intervals and actual caller/callback cut states. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import bsearch_i386 i386_array_search i386_array_callback bsearch_memory bsearch_world.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition bsearch_body s0 order:=array_comparator bsearch_i386 (search_comparator s0) (cdecl_arg s0)
 (search_element s0) (search_count s0) (bsearch_data s0) (bsearch_callback_protected s0) order.
Definition bsearch_callback_code s0 order (body:bsearch_body s0 order):=comparator_code _ _ _ _ _ _ _ _ body.
Definition bsearch_linked s0 order body:=updateall2 bsearch_i386 (bsearch_callback_code s0 order body).
Lemma bsearch_linked_caller:forall s0 order body,prog_subset bsearch_i386 (bsearch_linked s0 order body).
Proof.
 intros s0 order body s a insn H;unfold bsearch_linked,updateall2,updateall.
 destruct (bsearch_callback_code s0 order body s a) as [[n q]|] eqn:C;[|exact H].
 pose proof (comparator_disjoint _ _ _ _ _ _ _ _ body a s ltac:(unfold bsearch_callback_code in C;rewrite C;discriminate)) as NO.
 rewrite H in NO;discriminate.
Qed.
Lemma bsearch_linked_callback:forall s0 order body,prog_subset (bsearch_callback_code s0 order body) (bsearch_linked s0 order body).
Proof. intros s0 order body s a insn H;unfold bsearch_linked,updateall2,updateall;rewrite H;reflexivity. Qed.
Lemma bsearch_linked_welltyped:forall s0 order body,welltyped_prog x86typctx (bsearch_linked s0 order body).
Proof.
 intros s0 order body s a;unfold bsearch_linked,updateall2,updateall.
 destruct (bsearch_callback_code s0 order body s a) as [[n q]|] eqn:C.
 - pose proof (comparator_welltyped _ _ _ _ _ _ _ _ body s a) as WT;unfold bsearch_callback_code in C;rewrite C in WT;exact WT.
 - apply bsearch_i386.welltyped.
Qed.
Definition bsearch_registers s0 count depth s:=s R_ESP=msub 32 (s0 R_ESP) depth /\s R_EBX=count /\s R_EDI=search_width s0 /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=s0 R_DF.
Definition bsearch_running s0 lo count depth s:=bsearch_world s0 lo (s V_MEM32) /\bsearch_registers s0 count depth s.
Definition bsearch_loop s0 order s:=exists lo count,binary_range order (search_count s0) lo count /\bsearch_running s0 lo count 28 s.
Definition bsearch_nonempty s0 order s:=exists lo count,binary_range order (search_count s0) lo count /\0<count /\bsearch_running s0 lo count 28 s.
Definition bsearch_candidate s0 order s:=exists lo count,binary_range order (search_count s0) lo count /\0<count /\
 bsearch_running s0 lo count 36 s /\s R_ESI=count/2 /\s R_EDX=search_element s0 (lo+count/2).
Definition bsearch_push1 s0 i seed:=setmem 32 LittleE 4 seed (msub 32 (s0 R_ESP) 40) (search_element s0 i).
Definition bsearch_push2 s0 i seed:=setmem 32 LittleE 4 (bsearch_push1 s0 i seed) (msub 32 (s0 R_ESP) 44) (cdecl_arg s0).
Definition bsearch_call_memory s0 i seed:=setmem 32 LittleE 4 (bsearch_push2 s0 i seed) (msub 32 (s0 R_ESP) 48) 0x750a5.
Definition bsearch_call_frame s0 lo count seed depth s:=
 s V_MEM32=bsearch_call_memory s0 (lo+count/2) seed /\bsearch_registers s0 count depth s /\
 s R_ESI=count/2 /\s R_EBP=search_element s0 (lo+count/2).
Definition bsearch_callsite s0 order s:=exists lo count seed,
 binary_range order (search_count s0) lo count /\0<count /\bsearch_world s0 lo seed /\
 s V_MEM32=bsearch_push2 s0 (lo+count/2) seed /\bsearch_registers s0 count 44 s /\
 s R_ESI=count/2 /\s R_EBP=search_element s0 (lo+count/2).
Definition bsearch_compared s0 order s:=exists lo count value,
 binary_range order (search_count s0) lo count /\0<count /\bsearch_running s0 lo count 44 s /\
 s R_ESI=count/2 /\s R_EBP=search_element s0 (lo+count/2) /\s R_EAX=value /\comparison_word (order (lo+count/2)) value.
Definition bsearch_left s0 order s:=exists lo count,
 binary_range order (search_count s0) lo (count/2) /\bsearch_running s0 lo count 28 s /\s R_ESI=count/2.
Definition bsearch_right s0 order s:=exists lo count,
 binary_range order (search_count s0) (lo+count/2+1) (count-count/2-1) /\0<count /\
 bsearch_running s0 lo count 28 s /\s R_ESI=count/2 /\s R_EBP=search_element s0 (lo+count/2).
Definition bsearch_empty s0 order s:=exists lo,binary_range order (search_count s0) lo 0 /\bsearch_running s0 lo 0 28 s.
Definition bsearch_restore s0 order s:=exists lo value,lo<=search_count s0 /\
 array_search_result order (search_count s0) (binary_arg2 s0) (search_width s0) value /\
 bsearch_world s0 lo (s V_MEM32) /\s R_ESP=msub 32 (s0 R_ESP) 28 /\s R_EBP=value /\
 s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=s0 R_DF.
Definition bsearch_post s0 order s:=exists lo value,lo<=search_count s0 /\
 array_search_result order (search_count s0) (binary_arg2 s0) (search_width s0) value /\
 bsearch_world s0 lo (s V_MEM32) /\cdecl_leaf_post (s0[V_MEM32:=s V_MEM32]) value s /\s R_DF=s0 R_DF.
Definition bsearch_invs s0 order (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
 |0x75073=>Some (s=s0)
 |0x7507a=>Some (s V_MEM32=bsearch_m4 s0 /\s R_ESP=msub 32 (s0 R_ESP) 28 /\s A_READ=s0 A_READ /\s A_WRITE=s0 A_WRITE /\s R_DF=s0 R_DF)
 |0x75086=>Some (bsearch_loop s0 order s)
 |0x7508a=>Some (bsearch_nonempty s0 order s)
 |0x7509a=>Some (bsearch_candidate s0 order s)
 |0x750a1=>Some (bsearch_callsite s0 order s)
 |0x750a5=>Some (bsearch_compared s0 order s)
 |0x75084=>Some (bsearch_left s0 order s)
 |0x750ae=>Some (bsearch_right s0 order s)
 |0x750bd=>Some (bsearch_empty s0 order s)
 |0x750bf=>Some (bsearch_restore s0 order s)
 |0x750c8=>Some (bsearch_post s0 order s)
 |_=>None end|_=>None end.
Definition bsearch_exit:=at_address 0x750c8.
