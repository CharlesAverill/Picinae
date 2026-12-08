(* Automatically generated with pcode2coq
arch: amd64
file: libc.so.6
SHA256: 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
function: srand48_r
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition srand48_r_amd64 : program := fun _ a => match a with

(* 0x0014c870: ENDBR64 *)
(*    1362032: ENDBR64 *)
| 0x14c870 => Some (4,
	Nop
)

(* 0x0014c874: MOV EAX,0x330e *)
(*    1362036: MOV EAX,0x330e *)
| 0x14c874 => Some (5,
	Move R_RAX (Word 0x330e 64)
)

(* 0x0014c879: MOV dword ptr [RSI + 0x2],EDI *)
(*    1362041: MOV dword ptr [RSI + 0x2],EDI *)
| 0x14c879 => Some (3,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x2 64)) $;
	Move (V_TEMP 0xd400) (Extract 31 0 (Var R_RDI)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd400)) LittleE 4)
)

(* 0x0014c87c: MOV word ptr [RSI],AX *)
(*    1362044: MOV word ptr [RSI],AX *)
| 0x14c87c => Some (3,
	Move (V_TEMP 0xd300) (Extract 15 0 (Var R_RAX)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSI) (Var (V_TEMP 0xd300)) LittleE 2)
)

(* 0x0014c87f: MOV RAX,0x5deece66d *)
(*    1362047: MOV RAX,0x5deece66d *)
| 0x14c87f => Some (10,
	Move R_RAX (Word 0x5deece66d 64)
)

(* 0x0014c889: MOV qword ptr [RSI + 0x10],RAX *)
(*    1362057: MOV qword ptr [RSI + 0x10],RAX *)
| 0x14c889 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x10 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0x0014c88d: XOR EAX,EAX *)
(*    1362061: XOR EAX,EAX *)
| 0x14c88d => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_XOR (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RAX)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0014c88f: MOV dword ptr [RSI + 0xc],0x1000b *)
(*    1362063: MOV dword ptr [RSI + 0xc],0x1000b *)
| 0x14c88f => Some (7,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0xc 64)) $;
	Move (V_TEMP 0xd400) (Word 0x1000b 32) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd400)) LittleE 4)
)

(* 0x0014c896: RET *)
(*    1362070: RET *)
| 0x14c896 => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx srand48_r_amd64.
Proof. Picinae_typecheck. Qed.
