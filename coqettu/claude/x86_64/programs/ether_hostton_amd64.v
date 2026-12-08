(* Automatically generated with pcode2coq
arch: amd64
file: ld-musl-x86_64.so.1
SHA256: cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
function: ether_hostton
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition ether_hostton_amd64 : program := fun _ a => match a with

(* 0x00158975: MOV EAX,0xffffffff *)
(*    1411445: MOV EAX,0xffffffff *)
| 0x158975 => Some (5,
	Move R_RAX (Word 0xffffffff 64)
)

(* 0x0015897a: RET *)
(*    1411450: RET *)
| 0x15897a => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog x64typctx ether_hostton_amd64.
Proof. Picinae_typecheck. Qed.
