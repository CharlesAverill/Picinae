(* Exact cut points for the musl signed32 decimal loop. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_strings i386_bits.
From Picinae.coqettu.codex.x86 Require Import i386_decimal i386_decimal32 atol_i386.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Definition atol_invs s0 (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
 |0x3ece0=>Some (s=s0)
 |0x3ece1=>Some (decimal32_frame s0 s)
 |0x3ecf3=>Some (decimal32_spaces s0 s)
 |0x3ed05=>Some (decimal32_sign s0 s)
 |0x3ed19=>Some (decimal32_start s0 s)
 |0x3ed20=>Some (decimal32_consume s0 s)
 |0x3ed2a=>Some (decimal32_head s0 s)
 |0x3ed35=>Some (decimal32_finish s0 s)
 |0x3ed3b=>Some (decimal32_prepop s0 s)
 |0x3ed3c=>Some (decimal32_post s0 s)
 |_=>None end|_=>None end.
Definition atol_exit:=at_address 0x3ed3c.
