(* Automatically generated with pcode2coq
arch: amd64
file: libc.so.6
SHA256: 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
function: htonl
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition htonl_amd64 : program := fun _ a => match a with

(* 0x0024b4a0: ENDBR64 *)
(*    2405536: ENDBR64 *)
| 0x24b4a0 => Some (4,
	Nop
)

(* 0x0024b4a4: MOV EAX,EDI *)
(*    2405540: MOV EAX,EDI *)
| 0x24b4a4 => Some (2,
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Extract 31 0 (Var R_RDI))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0024b4a6: BSWAP EAX *)
(*    2405542: BSWAP EAX *)
| 0x24b4a6 => Some (2,
	Move (V_TEMP 0x6a200) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff000000 32)) $;
	Move (V_TEMP 0x6a400) (BinOp OP_RSHIFT (Var (V_TEMP 0x6a200)) (Word 0x18 32)) $;
	Move (V_TEMP 0x6a500) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff0000 32)) $;
	Move (V_TEMP 0x6a600) (BinOp OP_RSHIFT (Var (V_TEMP 0x6a500)) (Word 0x8 32)) $;
	Move (V_TEMP 0x6a400) (BinOp OP_OR (Var (V_TEMP 0x6a400)) (Var (V_TEMP 0x6a600))) $;
	Move (V_TEMP 0x6a800) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff00 32)) $;
	Move (V_TEMP 0x6a900) (BinOp OP_LSHIFT (Var (V_TEMP 0x6a800)) (Word 0x8 32)) $;
	Move (V_TEMP 0x6a400) (BinOp OP_OR (Var (V_TEMP 0x6a400)) (Var (V_TEMP 0x6a900))) $;
	Move (V_TEMP 0x6ab00) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x6ac00) (BinOp OP_LSHIFT (Var (V_TEMP 0x6ab00)) (Word 0x18 32)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_OR (Var (V_TEMP 0x6a400)) (Var (V_TEMP 0x6ac00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0024b4a8: RET *)
(*    2405544: RET *)
| 0x24b4a8 => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx htonl_amd64.
Proof. Picinae_typecheck. Qed.
