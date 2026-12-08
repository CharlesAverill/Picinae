(* Exact cut points for the musl signed32 decimal loop. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_strings i386_bits.
From Picinae.coqettu.codex.x86 Require Import i386_decimal i386_decimal64 atoll_i386.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Definition atoll_invs s0 (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
 |0x30d80=>Some (s=s0)
 |0x30d84=>Some (decimal64_frame s0 s)
 |0x30d93=>Some (decimal64_spaces s0 s)
 |0x30da5=>Some (decimal64_sign s0 s)
 |0x30db9=>Some (decimal64_start s0 s)
 |0x30dc0=>Some (decimal64_consume s0 s)
 |0x30ddf=>Some (decimal64_head s0 s)
 |0x30dea=>Some (decimal64_finish s0 s)
 |0x30df5=>Some (decimal64_prepop s0 s)
 |0x30dfd=>Some (decimal64_post s0 s)
 |_=>None end|_=>None end.
Definition atoll_exit:=at_address 0x30dfd.
