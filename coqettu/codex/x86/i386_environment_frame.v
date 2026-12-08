(* Stable original environment data outside a nested-call stack frame. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_bits i386_memory i386_byte_fill i386_stack4 i386_deep_stack i386_strings i386_byte_search i386_search_arith i386_bounded_copy_wrapper i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import i386_environment.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Definition environment_window s0:=msub 32 (s0 R_ESP) 96.
Definition environment_got_cell:N:=0xb4fd8.
Definition environment_global s0:=getmem 32 LittleE 4 (s0 V_MEM32) environment_got_cell.
Definition environment_vector s0:=getmem 32 LittleE 4 (s0 V_MEM32) (environment_global s0).
Definition environment_input_avoids s0 p len:=~overlap 32 (environment_window s0) 96 p len.
Definition getenv_pre s0:=models x86typctx s0 /\
 environment_input_avoids s0 environment_got_cell 4 /\environment_input_avoids s0 (environment_global s0) 4 /\
 (forall k,nonzero_prefix (s0 V_MEM32) (cdecl_arg s0) k ->environment_input_avoids s0 (cdecl_arg s0+k) 4) /\
 (forall j,environment_vector s0<>0 ->environment_vector_prefix (s0 V_MEM32) (environment_vector s0) j ->
  environment_input_avoids s0 (environment_vector s0+4*j) 4) /\
 (forall j,environment_vector s0<>0 ->environment_vector_prefix (s0 V_MEM32) (environment_vector s0) j ->
  environment_entry (s0 V_MEM32) (environment_vector s0) j<>0 ->forall k,
  nonzero_prefix (s0 V_MEM32) (environment_entry (s0 V_MEM32) (environment_vector s0) j) k ->
  environment_input_avoids s0 (environment_entry (s0 V_MEM32) (environment_vector s0) j+k) 1).
Definition environment_memory_frame s0 m:=memory_region_frame (s0 V_MEM32) m (environment_window s0) 96.
Lemma environment_frame_read:forall s0 m p len,environment_memory_frame s0 m ->environment_input_avoids s0 p len ->
 getmem 32 LittleE len m p=getmem 32 LittleE len (s0 V_MEM32) p.
Proof. intros s0 m p len FRAME NO;apply FRAME;exact NO. Qed.
Lemma environment_name_byte_avoids:forall s0 k,getenv_pre s0 ->nonzero_prefix (s0 V_MEM32) (cdecl_arg s0) k ->
 environment_input_avoids s0 (cdecl_arg s0+k) 1.
Proof.
 intros s0 k (_ & _ & _ & SAFE & _) PREFIX.
 apply noverlap_symmetry;eapply noverlap_shrink;[|apply noverlap_symmetry;apply SAFE;exact PREFIX].
 rewrite msub_diag;lia.
Qed.
Lemma environment_name_prefix_back:forall s0 m k,getenv_pre s0 ->environment_memory_frame s0 m ->
 nonzero_prefix m (cdecl_arg s0) k ->nonzero_prefix (s0 V_MEM32) (cdecl_arg s0) k.
Proof.
 intros s0 m k PRE FRAME PREFIX;unfold nonzero_prefix in *.
 eapply conditional_prefix_transfer;[|exact PREFIX].
 intros j J;apply environment_frame_read;[exact FRAME|apply environment_name_byte_avoids;assumption].
Qed.
Lemma environment_name_read:forall s0 m k,getenv_pre s0 ->environment_memory_frame s0 m ->
 nonzero_prefix m (cdecl_arg s0) k ->
 getmem 32 LittleE 1 m (cdecl_arg s0+k)=getmem 32 LittleE 1 (s0 V_MEM32) (cdecl_arg s0+k).
Proof.
 intros s0 m k PRE FRAME PREFIX;apply environment_frame_read;[exact FRAME|].
 apply environment_name_byte_avoids;[exact PRE|eapply environment_name_prefix_back;eassumption].
Qed.
Lemma environment_stack_store_frame:forall s0 m depth value,4<=depth ->depth<=96 ->
 environment_memory_frame s0 m ->environment_memory_frame s0 (setmem 32 LittleE 4 m (msub 32 (s0 R_ESP) depth) value).
Proof.
 intros s0 m depth value LO HI OLD;unfold environment_memory_frame in *.
 assert (ADDR:msub 32 (s0 R_ESP) depth=(environment_window s0+(96-depth)) mod 2^32).
 { unfold environment_window;replace 96 with (depth+(96-depth)) at 1 by (clear - HI;lia).
   rewrite msub_add_distr,msub_add,N.mod_small by apply msub_lt;reflexivity. }
 rewrite ADDR,setmem_mod_l;apply byte_fill_frame_store;[clear - LO HI;lia|exact OLD].
Qed.
Lemma environment_saved4_frame:forall s0,environment_memory_frame s0 (save4_registers s0).
Proof.
 intro s0;unfold save4_registers;repeat (apply environment_stack_store_frame;[lia|lia|]);intros a len NO;reflexivity.
Qed.
Lemma environment_globals_read:forall s0 m,getenv_pre s0 ->environment_memory_frame s0 m ->
 getmem 32 LittleE 4 m environment_got_cell=environment_global s0 /\
 getmem 32 LittleE 4 m (environment_global s0)=environment_vector s0.
Proof.
 intros s0 m (_ & GOT & GLOBAL & _) FRAME;split;apply environment_frame_read;assumption.
Qed.
Lemma environment_vector_prefix_back:forall s0 m j,getenv_pre s0 ->environment_memory_frame s0 m ->environment_vector s0<>0 ->
 environment_vector_prefix m (environment_vector s0) j ->environment_vector_prefix (s0 V_MEM32) (environment_vector s0) j.
Proof.
 intros s0 m j (_ & _ & _ & _ & TABLE & _) FRAME NV PREFIX;unfold environment_vector_prefix,environment_entry in *.
 eapply conditional_prefix_transfer;[|exact PREFIX]. intros i I;apply environment_frame_read;[exact FRAME|apply TABLE;assumption].
Qed.
Lemma environment_entry_read:forall s0 m j,getenv_pre s0 ->environment_memory_frame s0 m ->environment_vector s0<>0 ->
 environment_vector_prefix m (environment_vector s0) j ->
 environment_entry m (environment_vector s0) j=environment_entry (s0 V_MEM32) (environment_vector s0) j.
Proof.
 intros s0 m j PRE FRAME NV PREFIX;unfold environment_entry;apply environment_frame_read;[exact FRAME|].
 destruct PRE as (MDL & GOT & GLOBAL & NAME & TABLE & STRINGS);apply TABLE;[exact NV|].
 eapply environment_vector_prefix_back;[repeat split;eassumption|exact FRAME|exact NV|exact PREFIX].
Qed.
Lemma environment_value_prefix_back:forall s0 m j k,getenv_pre s0 ->environment_memory_frame s0 m ->environment_vector s0<>0 ->
 environment_vector_prefix (s0 V_MEM32) (environment_vector s0) j ->
 environment_entry (s0 V_MEM32) (environment_vector s0) j<>0 ->
 nonzero_prefix m (environment_entry (s0 V_MEM32) (environment_vector s0) j) k ->
 nonzero_prefix (s0 V_MEM32) (environment_entry (s0 V_MEM32) (environment_vector s0) j) k.
Proof.
 intros s0 m j k (_ & _ & _ & _ & _ & STRINGS) FRAME NV PREFIX NZ VALUES;unfold nonzero_prefix in *.
 eapply conditional_prefix_transfer;[|exact VALUES]. intros i I;apply environment_frame_read;[exact FRAME|apply STRINGS;assumption].
Qed.
Lemma environment_value_read:forall s0 m j k,getenv_pre s0 ->environment_memory_frame s0 m ->environment_vector s0<>0 ->
 environment_vector_prefix (s0 V_MEM32) (environment_vector s0) j ->
 environment_entry (s0 V_MEM32) (environment_vector s0) j<>0 ->
 nonzero_prefix m (environment_entry (s0 V_MEM32) (environment_vector s0) j) k ->
 getmem 32 LittleE 1 m (environment_entry (s0 V_MEM32) (environment_vector s0) j+k)=
 getmem 32 LittleE 1 (s0 V_MEM32) (environment_entry (s0 V_MEM32) (environment_vector s0) j+k).
Proof.
 intros s0 m j k PRE FRAME NV PREFIX NZ VALUES;apply environment_frame_read;[exact FRAME|].
 pose proof (environment_value_prefix_back s0 m j k PRE FRAME NV PREFIX NZ VALUES) as ORIGINAL.
 destruct PRE as (_ & _ & _ & _ & _ & STRINGS);apply STRINGS;assumption.
Qed.
Lemma environment_name_stop_transport:forall s0 m n,getenv_pre s0 ->environment_memory_frame s0 m ->
 environment_name_stop m (cdecl_arg s0) n ->environment_name_stop (s0 V_MEM32) (cdecl_arg s0) n.
Proof.
 intros s0 m n PRE FRAME (PREFIX & MATCH & STOP).
 pose proof (environment_name_prefix_back s0 m n PRE FRAME PREFIX) as ORIGINAL.
 split;[exact ORIGINAL|]. split.
 - intros i I;rewrite <-(environment_name_read s0 m i PRE FRAME);[apply MATCH;exact I|].
   intros k K;apply PREFIX;clear - K I;lia.
 - rewrite (environment_name_read s0 m n PRE FRAME PREFIX) in STOP;exact STOP.
Qed.
