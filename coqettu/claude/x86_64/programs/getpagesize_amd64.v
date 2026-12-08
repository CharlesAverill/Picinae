(* Automatically generated with pcode2coq
arch: amd64
file: ld-musl-x86_64.so.1
SHA256: cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
function: getpagesize
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition getpagesize_amd64 : program := fun _ a => match a with

(* 0x00143994: MOV EAX,0x1000 *)
(*    1325460: MOV EAX,0x1000 *)
| 0x143994 => Some (5,
	Move R_RAX (Word 0x1000 64)
)

(* 0x00143999: RET *)
(*    1325465: RET *)
| 0x143999 => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx getpagesize_amd64.
Proof. Picinae_typecheck. Qed.
