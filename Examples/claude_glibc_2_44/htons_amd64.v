(* Automatically generated with pcode2coq
arch: amd64
file: libc.so.6
SHA256: 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
function: htons
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition htons_amd64 : program := fun _ a => match a with

(* 0x0024b4b0: ENDBR64 *)
(*    2405552: ENDBR64 *)
| 0x24b4b0 => Some (4,
	Nop
)

(* 0x0024b4b4: MOV EAX,EDI *)
(*    2405556: MOV EAX,EDI *)
| 0x24b4b4 => Some (2,
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Extract 31 0 (Var R_RDI))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0024b4b6: ROL AX,0x8 *)
(*    2405558: ROL AX,0x8 *)
| 0x24b4b6 => Some (4,
	Move (V_TEMP 0xcad00) (BinOp OP_AND (Word 0x8 32) (Word 0xf 32)) $;
	Move (V_TEMP 0xcae00) (Ite (BinOp OP_LT (Var (V_TEMP 0xcad00)) (Word 16 32)) (BinOp OP_LSHIFT (Extract 15 0 (Var R_RAX)) (Cast CAST_LOW 16 (Var (V_TEMP 0xcad00)))) (BinOp OP_LSHIFT (Extract 15 0 (Var R_RAX)) (Word 16 16))) $;
	Move (V_TEMP 0xcaf00) (BinOp OP_MINUS (Word 0x10 32) (Var (V_TEMP 0xcad00))) $;
	Move (V_TEMP 0xcb000) (Ite (BinOp OP_LT (Var (V_TEMP 0xcaf00)) (Word 16 32)) (BinOp OP_RSHIFT (Extract 15 0 (Var R_RAX)) (Cast CAST_LOW 16 (Var (V_TEMP 0xcaf00)))) (BinOp OP_RSHIFT (Extract 15 0 (Var R_RAX)) (Word 16 16))) $;
	Move R_RAX (Concat (Extract 63 16 (Var R_RAX)) (BinOp OP_OR (Var (V_TEMP 0xcae00)) (Var (V_TEMP 0xcb000)))) $;
	Move (V_TEMP 0xcb200) (BinOp OP_AND (Word 0x8 8) (Word 0x1f 8)) $;
	Move (V_TEMP 0x5a600) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xcb200)) (Word 0x0 8))) $;
	Move (V_TEMP 0x5a700) (BinOp OP_AND (Extract 15 0 (Var R_RAX)) (Word 0x1 16)) $;
	Move (V_TEMP 0x5a900) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5a700)) (Word 0x0 16))) $;
	Move (V_TEMP 0x5aa00) (BinOp OP_XOR (Var (V_TEMP 0x5a600)) (Word 1 8)) $;
	Move (V_TEMP 0x5ab00) (BinOp OP_AND (Var (V_TEMP 0x5aa00)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5ac00) (BinOp OP_AND (Var (V_TEMP 0x5a600)) (Var (V_TEMP 0x5a900))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5ab00)) (Var (V_TEMP 0x5ac00)))) $;
	Move (V_TEMP 0x5af00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xcb200)) (Word 0x1 8))) $;
	Move (V_TEMP 0x5b000) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 15 0 (Var R_RAX)) (Word 0x0 16))) $;
	Move (V_TEMP 0x5b200) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Var (V_TEMP 0x5b000))) $;
	Move (V_TEMP 0x5b300) (BinOp OP_XOR (Var (V_TEMP 0x5af00)) (Word 1 8)) $;
	Move (V_TEMP 0x5b400) (BinOp OP_AND (Var (V_TEMP 0x5b300)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5b500) (BinOp OP_AND (Var (V_TEMP 0x5af00)) (Var (V_TEMP 0x5b200))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5b400)) (Var (V_TEMP 0x5b500))))
)

(* 0x0024b4ba: RET *)
(*    2405562: RET *)
| 0x24b4ba => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx htons_amd64.
Proof. Picinae_typecheck. Qed.
