(* Automatically generated with pcode2coq
arch: amd64
file: ld-musl-x86_64.so.1
SHA256: cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
function: setprotoent
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition setprotoent_amd64 : program := fun _ a => match a with

(* 0x0015af55: MOV dword ptr [0x001a7000],0x0 *)
(*    1421141: MOV dword ptr [0x001a7000],0x0 *)
| 0x15af55 => Some (10,
	Move V_MEM64 (Store (Var V_MEM64) (Word 0x1a7000 64) (Cast CAST_UNSIGNED 32 (Word 0x0 32)) LittleE 4)
)

(* 0x0015af5f: RET *)
(*    1421151: RET *)
| 0x15af5f => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *               Static Memory Hypotheses                  *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog x64typctx setprotoent_amd64.
Proof. Picinae_typecheck. Qed.
