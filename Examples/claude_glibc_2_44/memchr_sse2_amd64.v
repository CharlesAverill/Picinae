(* Automatically generated with pcode2coq
arch: amd64
file: libc.so.6
SHA256: 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
function: FUN_001c1760
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition memchr_sse2_amd64 : program := fun _ a => match a with

(* 0x001c1760: ENDBR64 *)
(*    1840992: ENDBR64 *)
| 0x1c1760 => Some (4,
	Nop
)

(* 0x001c1764: MOVD XMM1,ESI *)
(*    1840996: MOVD XMM1,ESI *)
| 0x1c1764 => Some (4,
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Cast CAST_UNSIGNED 128 (Extract 31 0 (Var R_RSI))))
)

(* 0x001c1768: MOV ECX,EDI *)
(*    1841000: MOV ECX,EDI *)
| 0x1c1768 => Some (2,
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Extract 31 0 (Var R_RDI))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x001c176a: PUNPCKLBW XMM1,XMM1 *)
(*    1841002: PUNPCKLBW XMM1,XMM1 *)
| 0x1c176a => Some (4,
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Concat (Extract 63 56 (Var R_YMM1)) (Extract 119 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 120 (Var R_YMM1)) (Concat (Extract 63 56 (Var R_YMM1)) (Extract 111 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 112 (Var R_YMM1)) (Concat (Extract 55 48 (Var R_YMM1)) (Extract 103 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 104 (Var R_YMM1)) (Concat (Extract 55 48 (Var R_YMM1)) (Extract 95 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 96 (Var R_YMM1)) (Concat (Extract 47 40 (Var R_YMM1)) (Extract 87 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 88 (Var R_YMM1)) (Concat (Extract 47 40 (Var R_YMM1)) (Extract 79 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 80 (Var R_YMM1)) (Concat (Extract 39 32 (Var R_YMM1)) (Extract 71 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 72 (Var R_YMM1)) (Concat (Extract 39 32 (Var R_YMM1)) (Extract 63 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 64 (Var R_YMM1)) (Concat (Extract 31 24 (Var R_YMM1)) (Extract 55 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 56 (Var R_YMM1)) (Concat (Extract 31 24 (Var R_YMM1)) (Extract 47 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 48 (Var R_YMM1)) (Concat (Extract 23 16 (Var R_YMM1)) (Extract 39 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 40 (Var R_YMM1)) (Concat (Extract 23 16 (Var R_YMM1)) (Extract 31 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 32 (Var R_YMM1)) (Concat (Extract 15 8 (Var R_YMM1)) (Extract 23 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 24 (Var R_YMM1)) (Concat (Extract 15 8 (Var R_YMM1)) (Extract 15 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 16 (Var R_YMM1)) (Concat (Extract 7 0 (Var R_YMM1)) (Extract 7 0 (Var R_YMM1))))
)

(* 0x001c176e: TEST RDX,RDX *)
(*    1841006: TEST RDX,RDX *)
| 0x1c176e => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5d00) (BinOp OP_AND (Var R_RDX) (Var R_RDX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5d00)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c1771: JZ 0x001c1a80 *)
(*    1841009: JZ 0x001c1a80 *)
| 0x1c1771 => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0x1c1a80 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c1777: PUNPCKLBW XMM1,XMM1 *)
(*    1841015: PUNPCKLBW XMM1,XMM1 *)
| 0x1c1777 => Some (4,
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Concat (Extract 63 56 (Var R_YMM1)) (Extract 119 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 120 (Var R_YMM1)) (Concat (Extract 63 56 (Var R_YMM1)) (Extract 111 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 112 (Var R_YMM1)) (Concat (Extract 55 48 (Var R_YMM1)) (Extract 103 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 104 (Var R_YMM1)) (Concat (Extract 55 48 (Var R_YMM1)) (Extract 95 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 96 (Var R_YMM1)) (Concat (Extract 47 40 (Var R_YMM1)) (Extract 87 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 88 (Var R_YMM1)) (Concat (Extract 47 40 (Var R_YMM1)) (Extract 79 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 80 (Var R_YMM1)) (Concat (Extract 39 32 (Var R_YMM1)) (Extract 71 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 72 (Var R_YMM1)) (Concat (Extract 39 32 (Var R_YMM1)) (Extract 63 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 64 (Var R_YMM1)) (Concat (Extract 31 24 (Var R_YMM1)) (Extract 55 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 56 (Var R_YMM1)) (Concat (Extract 31 24 (Var R_YMM1)) (Extract 47 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 48 (Var R_YMM1)) (Concat (Extract 23 16 (Var R_YMM1)) (Extract 39 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 40 (Var R_YMM1)) (Concat (Extract 23 16 (Var R_YMM1)) (Extract 31 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 32 (Var R_YMM1)) (Concat (Extract 15 8 (Var R_YMM1)) (Extract 23 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 24 (Var R_YMM1)) (Concat (Extract 15 8 (Var R_YMM1)) (Extract 15 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 16 (Var R_YMM1)) (Concat (Extract 7 0 (Var R_YMM1)) (Extract 7 0 (Var R_YMM1))))
)

(* 0x001c177b: AND ECX,0x3f *)
(*    1841019: AND ECX,0x3f *)
| 0x1c177b => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0x3f 32))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c177e: PSHUFD XMM1,XMM1,0x0 *)
(*    1841022: PSHUFD XMM1,XMM1,0x0 *)
| 0x1c177e => Some (5,
	Move (V_TEMP 0x168e00) (Extract 31 0 (Var R_YMM1)) $;
	Move (V_TEMP 0x168f00) (Extract 63 32 (Var R_YMM1)) $;
	Move (V_TEMP 0x169000) (Extract 95 64 (Var R_YMM1)) $;
	Move (V_TEMP 0x169100) (Extract 127 96 (Var R_YMM1)) $;
	Move (V_TEMP 0x167f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x0 8) (Word 0x0 8))) $;
	Move (V_TEMP 0x168000) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x167f00))) $;
	Move (V_TEMP 0x168100) (BinOp OP_TIMES (Var (V_TEMP 0x168000)) (Var (V_TEMP 0x168e00))) $;
	Move (V_TEMP 0x168200) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x0 8) (Word 0x1 8))) $;
	Move (V_TEMP 0x168300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x168200))) $;
	Move (V_TEMP 0x168400) (BinOp OP_TIMES (Var (V_TEMP 0x168300)) (Var (V_TEMP 0x168f00))) $;
	Move (V_TEMP 0x168500) (BinOp OP_PLUS (Var (V_TEMP 0x168100)) (Var (V_TEMP 0x168400))) $;
	Move (V_TEMP 0x168600) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x0 8) (Word 0x2 8))) $;
	Move (V_TEMP 0x168700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x168600))) $;
	Move (V_TEMP 0x168800) (BinOp OP_TIMES (Var (V_TEMP 0x168700)) (Var (V_TEMP 0x169000))) $;
	Move (V_TEMP 0x168900) (BinOp OP_PLUS (Var (V_TEMP 0x168500)) (Var (V_TEMP 0x168800))) $;
	Move (V_TEMP 0x168a00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x0 8) (Word 0x3 8))) $;
	Move (V_TEMP 0x168b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x168a00))) $;
	Move (V_TEMP 0x168c00) (BinOp OP_TIMES (Var (V_TEMP 0x168b00)) (Var (V_TEMP 0x169100))) $;
	Move R_YMM1 (Concat (Extract 255 32 (Var R_YMM1)) (BinOp OP_PLUS (Var (V_TEMP 0x168900)) (Var (V_TEMP 0x168c00)))) $;
	Move (V_TEMP 0x167f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x0 8) (Word 0x0 8))) $;
	Move (V_TEMP 0x168000) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x167f00))) $;
	Move (V_TEMP 0x168100) (BinOp OP_TIMES (Var (V_TEMP 0x168000)) (Var (V_TEMP 0x168e00))) $;
	Move (V_TEMP 0x168200) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x0 8) (Word 0x1 8))) $;
	Move (V_TEMP 0x168300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x168200))) $;
	Move (V_TEMP 0x168400) (BinOp OP_TIMES (Var (V_TEMP 0x168300)) (Var (V_TEMP 0x168f00))) $;
	Move (V_TEMP 0x168500) (BinOp OP_PLUS (Var (V_TEMP 0x168100)) (Var (V_TEMP 0x168400))) $;
	Move (V_TEMP 0x168600) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x0 8) (Word 0x2 8))) $;
	Move (V_TEMP 0x168700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x168600))) $;
	Move (V_TEMP 0x168800) (BinOp OP_TIMES (Var (V_TEMP 0x168700)) (Var (V_TEMP 0x169000))) $;
	Move (V_TEMP 0x168900) (BinOp OP_PLUS (Var (V_TEMP 0x168500)) (Var (V_TEMP 0x168800))) $;
	Move (V_TEMP 0x168a00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x0 8) (Word 0x3 8))) $;
	Move (V_TEMP 0x168b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x168a00))) $;
	Move (V_TEMP 0x168c00) (BinOp OP_TIMES (Var (V_TEMP 0x168b00)) (Var (V_TEMP 0x169100))) $;
	Move R_YMM1 (Concat (Extract 255 64 (Var R_YMM1)) (Concat (BinOp OP_PLUS (Var (V_TEMP 0x168900)) (Var (V_TEMP 0x168c00))) (Extract 31 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x167f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x0 8) (Word 0x0 8))) $;
	Move (V_TEMP 0x168000) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x167f00))) $;
	Move (V_TEMP 0x168100) (BinOp OP_TIMES (Var (V_TEMP 0x168000)) (Var (V_TEMP 0x168e00))) $;
	Move (V_TEMP 0x168200) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x0 8) (Word 0x1 8))) $;
	Move (V_TEMP 0x168300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x168200))) $;
	Move (V_TEMP 0x168400) (BinOp OP_TIMES (Var (V_TEMP 0x168300)) (Var (V_TEMP 0x168f00))) $;
	Move (V_TEMP 0x168500) (BinOp OP_PLUS (Var (V_TEMP 0x168100)) (Var (V_TEMP 0x168400))) $;
	Move (V_TEMP 0x168600) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x0 8) (Word 0x2 8))) $;
	Move (V_TEMP 0x168700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x168600))) $;
	Move (V_TEMP 0x168800) (BinOp OP_TIMES (Var (V_TEMP 0x168700)) (Var (V_TEMP 0x169000))) $;
	Move (V_TEMP 0x168900) (BinOp OP_PLUS (Var (V_TEMP 0x168500)) (Var (V_TEMP 0x168800))) $;
	Move (V_TEMP 0x168a00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x0 8) (Word 0x3 8))) $;
	Move (V_TEMP 0x168b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x168a00))) $;
	Move (V_TEMP 0x168c00) (BinOp OP_TIMES (Var (V_TEMP 0x168b00)) (Var (V_TEMP 0x169100))) $;
	Move R_YMM1 (Concat (Extract 255 96 (Var R_YMM1)) (Concat (BinOp OP_PLUS (Var (V_TEMP 0x168900)) (Var (V_TEMP 0x168c00))) (Extract 63 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x167f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x0 8) (Word 0x0 8))) $;
	Move (V_TEMP 0x168000) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x167f00))) $;
	Move (V_TEMP 0x168100) (BinOp OP_TIMES (Var (V_TEMP 0x168000)) (Var (V_TEMP 0x168e00))) $;
	Move (V_TEMP 0x168200) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x0 8) (Word 0x1 8))) $;
	Move (V_TEMP 0x168300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x168200))) $;
	Move (V_TEMP 0x168400) (BinOp OP_TIMES (Var (V_TEMP 0x168300)) (Var (V_TEMP 0x168f00))) $;
	Move (V_TEMP 0x168500) (BinOp OP_PLUS (Var (V_TEMP 0x168100)) (Var (V_TEMP 0x168400))) $;
	Move (V_TEMP 0x168600) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x0 8) (Word 0x2 8))) $;
	Move (V_TEMP 0x168700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x168600))) $;
	Move (V_TEMP 0x168800) (BinOp OP_TIMES (Var (V_TEMP 0x168700)) (Var (V_TEMP 0x169000))) $;
	Move (V_TEMP 0x168900) (BinOp OP_PLUS (Var (V_TEMP 0x168500)) (Var (V_TEMP 0x168800))) $;
	Move (V_TEMP 0x168a00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Word 0x0 8) (Word 0x3 8))) $;
	Move (V_TEMP 0x168b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x168a00))) $;
	Move (V_TEMP 0x168c00) (BinOp OP_TIMES (Var (V_TEMP 0x168b00)) (Var (V_TEMP 0x169100))) $;
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Concat (BinOp OP_PLUS (Var (V_TEMP 0x168900)) (Var (V_TEMP 0x168c00))) (Extract 95 0 (Var R_YMM1))))
)

(* 0x001c1783: CMP ECX,0x30 *)
(*    1841027: CMP ECX,0x30 *)
| 0x1c1783 => Some (3,
	Move (V_TEMP 0x7d100) (Extract 31 0 (Var R_RCX)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d100)) (Word 0x30 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d100)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x30 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x30 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x30 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x7d300) (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x30 32)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d300)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c1786: JA 0x001c17c0 *)
(*    1841030: JA 0x001c17c0 *)
| 0x1c1786 => Some (2,
	Move (V_TEMP 0x25200) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x25400) (BinOp OP_XOR (Var (V_TEMP 0x25200)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25400))) (
		Jmp (Word 0x1c17c0 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c1788: MOVDQU XMM0,xmmword ptr [RDI] *)
(*    1841032: MOVDQU XMM0,xmmword ptr [RDI] *)
| 0x1c1788 => Some (4,
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var R_RDI) LittleE 16) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Var (V_TEMP 0xd700)))
)

(* 0x001c178c: PCMPEQB XMM0,XMM1 *)
(*    1841036: PCMPEQB XMM0,XMM1 *)
| 0x1c178c => Some (4,
	Move (V_TEMP 0x139500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 8 (Var R_YMM0)) (BinOp OP_TIMES (Var (V_TEMP 0x139500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x139700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 16 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 24 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 32 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 40 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 48 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 56 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 64 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 72 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 80 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 88 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13ab00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 96 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ab00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13ad00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 104 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ad00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13af00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 112 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13af00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13b100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 120 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13b300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM0))))
)

(* 0x001c1790: PMOVMSKB EAX,XMM0 *)
(*    1841040: PMOVMSKB EAX,XMM0 *)
| 0x1c1790 => Some (4,
	Move (V_TEMP 0x15cc00) (Word 0x0 16) $;
	Move (V_TEMP 0x15d000) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffe 16)) $;
	Move (V_TEMP 0x15cd00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 7 128)) $;
	Move (V_TEMP 0x15ce00) (Extract 7 0 (Var (V_TEMP 0x15cd00))) $;
	Move (V_TEMP 0x15cf00) (BinOp OP_AND (Var (V_TEMP 0x15ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d100) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15cf00))) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d000)) (Var (V_TEMP 0x15d100))) $;
	Move (V_TEMP 0x15d500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffd 16)) $;
	Move (V_TEMP 0x15d200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 15 128)) $;
	Move (V_TEMP 0x15d300) (Extract 7 0 (Var (V_TEMP 0x15d200))) $;
	Move (V_TEMP 0x15d400) (BinOp OP_AND (Var (V_TEMP 0x15d300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15d400))) $;
	Move (V_TEMP 0x15d700) (BinOp OP_LSHIFT (Var (V_TEMP 0x15d600)) (Word 1 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d500)) (Var (V_TEMP 0x15d700))) $;
	Move (V_TEMP 0x15db00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffb 16)) $;
	Move (V_TEMP 0x15d800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 23 128)) $;
	Move (V_TEMP 0x15d900) (Extract 7 0 (Var (V_TEMP 0x15d800))) $;
	Move (V_TEMP 0x15da00) (BinOp OP_AND (Var (V_TEMP 0x15d900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15dc00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15da00))) $;
	Move (V_TEMP 0x15dd00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15dc00)) (Word 2 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15db00)) (Var (V_TEMP 0x15dd00))) $;
	Move (V_TEMP 0x15e100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfff7 16)) $;
	Move (V_TEMP 0x15de00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 31 128)) $;
	Move (V_TEMP 0x15df00) (Extract 7 0 (Var (V_TEMP 0x15de00))) $;
	Move (V_TEMP 0x15e000) (BinOp OP_AND (Var (V_TEMP 0x15df00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e000))) $;
	Move (V_TEMP 0x15e300) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e200)) (Word 3 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e100)) (Var (V_TEMP 0x15e300))) $;
	Move (V_TEMP 0x15e700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffef 16)) $;
	Move (V_TEMP 0x15e400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 39 128)) $;
	Move (V_TEMP 0x15e500) (Extract 7 0 (Var (V_TEMP 0x15e400))) $;
	Move (V_TEMP 0x15e600) (BinOp OP_AND (Var (V_TEMP 0x15e500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e600))) $;
	Move (V_TEMP 0x15e900) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e800)) (Word 4 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e700)) (Var (V_TEMP 0x15e900))) $;
	Move (V_TEMP 0x15ed00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffdf 16)) $;
	Move (V_TEMP 0x15ea00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 47 128)) $;
	Move (V_TEMP 0x15eb00) (Extract 7 0 (Var (V_TEMP 0x15ea00))) $;
	Move (V_TEMP 0x15ec00) (BinOp OP_AND (Var (V_TEMP 0x15eb00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15ee00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15ec00))) $;
	Move (V_TEMP 0x15ef00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15ee00)) (Word 5 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ed00)) (Var (V_TEMP 0x15ef00))) $;
	Move (V_TEMP 0x15f300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffbf 16)) $;
	Move (V_TEMP 0x15f000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 55 128)) $;
	Move (V_TEMP 0x15f100) (Extract 7 0 (Var (V_TEMP 0x15f000))) $;
	Move (V_TEMP 0x15f200) (BinOp OP_AND (Var (V_TEMP 0x15f100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15f400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f200))) $;
	Move (V_TEMP 0x15f500) (BinOp OP_LSHIFT (Var (V_TEMP 0x15f400)) (Word 6 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f300)) (Var (V_TEMP 0x15f500))) $;
	Move (V_TEMP 0x15f900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xff7f 16)) $;
	Move (V_TEMP 0x15f600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 63 128)) $;
	Move (V_TEMP 0x15f700) (Extract 7 0 (Var (V_TEMP 0x15f600))) $;
	Move (V_TEMP 0x15f800) (BinOp OP_AND (Var (V_TEMP 0x15f700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15fa00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f800))) $;
	Move (V_TEMP 0x15fb00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15fa00)) (Word 7 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f900)) (Var (V_TEMP 0x15fb00))) $;
	Move (V_TEMP 0x15ff00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfeff 16)) $;
	Move (V_TEMP 0x15fc00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 71 128)) $;
	Move (V_TEMP 0x15fd00) (Extract 7 0 (Var (V_TEMP 0x15fc00))) $;
	Move (V_TEMP 0x15fe00) (BinOp OP_AND (Var (V_TEMP 0x15fd00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160000) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15fe00))) $;
	Move (V_TEMP 0x160100) (BinOp OP_LSHIFT (Var (V_TEMP 0x160000)) (Word 8 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ff00)) (Var (V_TEMP 0x160100))) $;
	Move (V_TEMP 0x160500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfdff 16)) $;
	Move (V_TEMP 0x160200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 79 128)) $;
	Move (V_TEMP 0x160300) (Extract 7 0 (Var (V_TEMP 0x160200))) $;
	Move (V_TEMP 0x160400) (BinOp OP_AND (Var (V_TEMP 0x160300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160400))) $;
	Move (V_TEMP 0x160700) (BinOp OP_LSHIFT (Var (V_TEMP 0x160600)) (Word 9 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160500)) (Var (V_TEMP 0x160700))) $;
	Move (V_TEMP 0x160b00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfbff 16)) $;
	Move (V_TEMP 0x160800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 87 128)) $;
	Move (V_TEMP 0x160900) (Extract 7 0 (Var (V_TEMP 0x160800))) $;
	Move (V_TEMP 0x160a00) (BinOp OP_AND (Var (V_TEMP 0x160900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160c00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160a00))) $;
	Move (V_TEMP 0x160d00) (BinOp OP_LSHIFT (Var (V_TEMP 0x160c00)) (Word 10 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160b00)) (Var (V_TEMP 0x160d00))) $;
	Move (V_TEMP 0x161100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xf7ff 16)) $;
	Move (V_TEMP 0x160e00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 95 128)) $;
	Move (V_TEMP 0x160f00) (Extract 7 0 (Var (V_TEMP 0x160e00))) $;
	Move (V_TEMP 0x161000) (BinOp OP_AND (Var (V_TEMP 0x160f00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161000))) $;
	Move (V_TEMP 0x161300) (BinOp OP_LSHIFT (Var (V_TEMP 0x161200)) (Word 11 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161100)) (Var (V_TEMP 0x161300))) $;
	Move (V_TEMP 0x161700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xefff 16)) $;
	Move (V_TEMP 0x161400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 103 128)) $;
	Move (V_TEMP 0x161500) (Extract 7 0 (Var (V_TEMP 0x161400))) $;
	Move (V_TEMP 0x161600) (BinOp OP_AND (Var (V_TEMP 0x161500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161600))) $;
	Move (V_TEMP 0x161900) (BinOp OP_LSHIFT (Var (V_TEMP 0x161800)) (Word 12 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161700)) (Var (V_TEMP 0x161900))) $;
	Move (V_TEMP 0x161d00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xdfff 16)) $;
	Move (V_TEMP 0x161a00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 111 128)) $;
	Move (V_TEMP 0x161b00) (Extract 7 0 (Var (V_TEMP 0x161a00))) $;
	Move (V_TEMP 0x161c00) (BinOp OP_AND (Var (V_TEMP 0x161b00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161e00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161c00))) $;
	Move (V_TEMP 0x161f00) (BinOp OP_LSHIFT (Var (V_TEMP 0x161e00)) (Word 13 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161d00)) (Var (V_TEMP 0x161f00))) $;
	Move (V_TEMP 0x162300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xbfff 16)) $;
	Move (V_TEMP 0x162000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 119 128)) $;
	Move (V_TEMP 0x162100) (Extract 7 0 (Var (V_TEMP 0x162000))) $;
	Move (V_TEMP 0x162200) (BinOp OP_AND (Var (V_TEMP 0x162100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162200))) $;
	Move (V_TEMP 0x162500) (BinOp OP_LSHIFT (Var (V_TEMP 0x162400)) (Word 14 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162300)) (Var (V_TEMP 0x162500))) $;
	Move (V_TEMP 0x162900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0x7fff 16)) $;
	Move (V_TEMP 0x162600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 127 128)) $;
	Move (V_TEMP 0x162700) (Extract 7 0 (Var (V_TEMP 0x162600))) $;
	Move (V_TEMP 0x162800) (BinOp OP_AND (Var (V_TEMP 0x162700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162a00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162800))) $;
	Move (V_TEMP 0x162b00) (BinOp OP_LSHIFT (Var (V_TEMP 0x162a00)) (Word 15 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162900)) (Var (V_TEMP 0x162b00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x001c1794: TEST EAX,EAX *)
(*    1841044: TEST EAX,EAX *)
| 0x1c1794 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5b00) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5b00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c1796: JNZ 0x001c1a40 *)
(*    1841046: JNZ 0x001c1a40 *)
| 0x1c1796 => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x1c1a40 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c179c: SUB RDX,0x10 *)
(*    1841052: SUB RDX,0x10 *)
| 0x1c179c => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDX) (Word 0x10 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Word 0x10 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Word 0x10 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x10 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDX (BinOp OP_MINUS (Var R_RDX) (Word 0x10 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c17a0: JBE 0x001c1a80 *)
(*    1841056: JBE 0x001c1a80 *)
| 0x1c17a0 => Some (6,
	Move (V_TEMP 0x25100) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25100))) (
		Jmp (Word 0x1c1a80 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c17a6: ADD RDI,0x10 *)
(*    1841062: ADD RDI,0x10 *)
| 0x1c17a6 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) (Var R_RDI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x10 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c17aa: AND ECX,0xf *)
(*    1841066: AND ECX,0xf *)
| 0x1c17aa => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xf 32))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c17ad: AND RDI,-0x10 *)
(*    1841069: AND RDI,-0x10 *)
| 0x1c17ad => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RDI (BinOp OP_AND (Var R_RDI) (Word 0xfffffffffffffff0 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c17b1: ADD RDX,RCX *)
(*    1841073: ADD RDX,RCX *)
| 0x1c17b1 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDX) (Var R_RCX)) (Var R_RDX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDX) (Var R_RCX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDX (BinOp OP_PLUS (Var R_RDX) (Var R_RCX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c17b4: SUB RDX,0x40 *)
(*    1841076: SUB RDX,0x40 *)
| 0x1c17b4 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDX) (Word 0x40 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Word 0x40 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Word 0x40 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x40 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDX (BinOp OP_MINUS (Var R_RDX) (Word 0x40 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c17b8: JBE 0x001c1970 *)
(*    1841080: JBE 0x001c1970 *)
| 0x1c17b8 => Some (6,
	Move (V_TEMP 0x25100) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25100))) (
		Jmp (Word 0x1c1970 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c17be: JMP 0x001c1810 *)
(*    1841086: JMP 0x001c1810 *)
| 0x1c17be => Some (2,
	Jmp (Word 0x1c1810 64)
)

(* 0x001c17c0: AND ECX,0xf *)
(*    1841088: AND ECX,0xf *)
| 0x1c17c0 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xf 32))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c17c3: AND RDI,-0x10 *)
(*    1841091: AND RDI,-0x10 *)
| 0x1c17c3 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RDI (BinOp OP_AND (Var R_RDI) (Word 0xfffffffffffffff0 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c17c7: MOVDQA XMM0,xmmword ptr [RDI] *)
(*    1841095: MOVDQA XMM0,xmmword ptr [RDI] *)
| 0x1c17c7 => Some (4,
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var R_RDI) LittleE 16) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Var (V_TEMP 0xd700)))
)

(* 0x001c17cb: PCMPEQB XMM0,XMM1 *)
(*    1841099: PCMPEQB XMM0,XMM1 *)
| 0x1c17cb => Some (4,
	Move (V_TEMP 0x139500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 8 (Var R_YMM0)) (BinOp OP_TIMES (Var (V_TEMP 0x139500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x139700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 16 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 24 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 32 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 40 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 48 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 56 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 64 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 72 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 80 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 88 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13ab00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 96 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ab00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13ad00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 104 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ad00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13af00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 112 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13af00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13b100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 120 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13b300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM0))))
)

(* 0x001c17cf: PMOVMSKB EAX,XMM0 *)
(*    1841103: PMOVMSKB EAX,XMM0 *)
| 0x1c17cf => Some (4,
	Move (V_TEMP 0x15cc00) (Word 0x0 16) $;
	Move (V_TEMP 0x15d000) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffe 16)) $;
	Move (V_TEMP 0x15cd00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 7 128)) $;
	Move (V_TEMP 0x15ce00) (Extract 7 0 (Var (V_TEMP 0x15cd00))) $;
	Move (V_TEMP 0x15cf00) (BinOp OP_AND (Var (V_TEMP 0x15ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d100) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15cf00))) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d000)) (Var (V_TEMP 0x15d100))) $;
	Move (V_TEMP 0x15d500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffd 16)) $;
	Move (V_TEMP 0x15d200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 15 128)) $;
	Move (V_TEMP 0x15d300) (Extract 7 0 (Var (V_TEMP 0x15d200))) $;
	Move (V_TEMP 0x15d400) (BinOp OP_AND (Var (V_TEMP 0x15d300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15d400))) $;
	Move (V_TEMP 0x15d700) (BinOp OP_LSHIFT (Var (V_TEMP 0x15d600)) (Word 1 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d500)) (Var (V_TEMP 0x15d700))) $;
	Move (V_TEMP 0x15db00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffb 16)) $;
	Move (V_TEMP 0x15d800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 23 128)) $;
	Move (V_TEMP 0x15d900) (Extract 7 0 (Var (V_TEMP 0x15d800))) $;
	Move (V_TEMP 0x15da00) (BinOp OP_AND (Var (V_TEMP 0x15d900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15dc00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15da00))) $;
	Move (V_TEMP 0x15dd00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15dc00)) (Word 2 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15db00)) (Var (V_TEMP 0x15dd00))) $;
	Move (V_TEMP 0x15e100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfff7 16)) $;
	Move (V_TEMP 0x15de00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 31 128)) $;
	Move (V_TEMP 0x15df00) (Extract 7 0 (Var (V_TEMP 0x15de00))) $;
	Move (V_TEMP 0x15e000) (BinOp OP_AND (Var (V_TEMP 0x15df00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e000))) $;
	Move (V_TEMP 0x15e300) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e200)) (Word 3 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e100)) (Var (V_TEMP 0x15e300))) $;
	Move (V_TEMP 0x15e700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffef 16)) $;
	Move (V_TEMP 0x15e400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 39 128)) $;
	Move (V_TEMP 0x15e500) (Extract 7 0 (Var (V_TEMP 0x15e400))) $;
	Move (V_TEMP 0x15e600) (BinOp OP_AND (Var (V_TEMP 0x15e500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e600))) $;
	Move (V_TEMP 0x15e900) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e800)) (Word 4 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e700)) (Var (V_TEMP 0x15e900))) $;
	Move (V_TEMP 0x15ed00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffdf 16)) $;
	Move (V_TEMP 0x15ea00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 47 128)) $;
	Move (V_TEMP 0x15eb00) (Extract 7 0 (Var (V_TEMP 0x15ea00))) $;
	Move (V_TEMP 0x15ec00) (BinOp OP_AND (Var (V_TEMP 0x15eb00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15ee00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15ec00))) $;
	Move (V_TEMP 0x15ef00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15ee00)) (Word 5 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ed00)) (Var (V_TEMP 0x15ef00))) $;
	Move (V_TEMP 0x15f300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffbf 16)) $;
	Move (V_TEMP 0x15f000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 55 128)) $;
	Move (V_TEMP 0x15f100) (Extract 7 0 (Var (V_TEMP 0x15f000))) $;
	Move (V_TEMP 0x15f200) (BinOp OP_AND (Var (V_TEMP 0x15f100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15f400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f200))) $;
	Move (V_TEMP 0x15f500) (BinOp OP_LSHIFT (Var (V_TEMP 0x15f400)) (Word 6 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f300)) (Var (V_TEMP 0x15f500))) $;
	Move (V_TEMP 0x15f900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xff7f 16)) $;
	Move (V_TEMP 0x15f600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 63 128)) $;
	Move (V_TEMP 0x15f700) (Extract 7 0 (Var (V_TEMP 0x15f600))) $;
	Move (V_TEMP 0x15f800) (BinOp OP_AND (Var (V_TEMP 0x15f700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15fa00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f800))) $;
	Move (V_TEMP 0x15fb00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15fa00)) (Word 7 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f900)) (Var (V_TEMP 0x15fb00))) $;
	Move (V_TEMP 0x15ff00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfeff 16)) $;
	Move (V_TEMP 0x15fc00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 71 128)) $;
	Move (V_TEMP 0x15fd00) (Extract 7 0 (Var (V_TEMP 0x15fc00))) $;
	Move (V_TEMP 0x15fe00) (BinOp OP_AND (Var (V_TEMP 0x15fd00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160000) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15fe00))) $;
	Move (V_TEMP 0x160100) (BinOp OP_LSHIFT (Var (V_TEMP 0x160000)) (Word 8 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ff00)) (Var (V_TEMP 0x160100))) $;
	Move (V_TEMP 0x160500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfdff 16)) $;
	Move (V_TEMP 0x160200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 79 128)) $;
	Move (V_TEMP 0x160300) (Extract 7 0 (Var (V_TEMP 0x160200))) $;
	Move (V_TEMP 0x160400) (BinOp OP_AND (Var (V_TEMP 0x160300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160400))) $;
	Move (V_TEMP 0x160700) (BinOp OP_LSHIFT (Var (V_TEMP 0x160600)) (Word 9 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160500)) (Var (V_TEMP 0x160700))) $;
	Move (V_TEMP 0x160b00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfbff 16)) $;
	Move (V_TEMP 0x160800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 87 128)) $;
	Move (V_TEMP 0x160900) (Extract 7 0 (Var (V_TEMP 0x160800))) $;
	Move (V_TEMP 0x160a00) (BinOp OP_AND (Var (V_TEMP 0x160900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160c00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160a00))) $;
	Move (V_TEMP 0x160d00) (BinOp OP_LSHIFT (Var (V_TEMP 0x160c00)) (Word 10 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160b00)) (Var (V_TEMP 0x160d00))) $;
	Move (V_TEMP 0x161100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xf7ff 16)) $;
	Move (V_TEMP 0x160e00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 95 128)) $;
	Move (V_TEMP 0x160f00) (Extract 7 0 (Var (V_TEMP 0x160e00))) $;
	Move (V_TEMP 0x161000) (BinOp OP_AND (Var (V_TEMP 0x160f00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161000))) $;
	Move (V_TEMP 0x161300) (BinOp OP_LSHIFT (Var (V_TEMP 0x161200)) (Word 11 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161100)) (Var (V_TEMP 0x161300))) $;
	Move (V_TEMP 0x161700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xefff 16)) $;
	Move (V_TEMP 0x161400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 103 128)) $;
	Move (V_TEMP 0x161500) (Extract 7 0 (Var (V_TEMP 0x161400))) $;
	Move (V_TEMP 0x161600) (BinOp OP_AND (Var (V_TEMP 0x161500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161600))) $;
	Move (V_TEMP 0x161900) (BinOp OP_LSHIFT (Var (V_TEMP 0x161800)) (Word 12 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161700)) (Var (V_TEMP 0x161900))) $;
	Move (V_TEMP 0x161d00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xdfff 16)) $;
	Move (V_TEMP 0x161a00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 111 128)) $;
	Move (V_TEMP 0x161b00) (Extract 7 0 (Var (V_TEMP 0x161a00))) $;
	Move (V_TEMP 0x161c00) (BinOp OP_AND (Var (V_TEMP 0x161b00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161e00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161c00))) $;
	Move (V_TEMP 0x161f00) (BinOp OP_LSHIFT (Var (V_TEMP 0x161e00)) (Word 13 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161d00)) (Var (V_TEMP 0x161f00))) $;
	Move (V_TEMP 0x162300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xbfff 16)) $;
	Move (V_TEMP 0x162000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 119 128)) $;
	Move (V_TEMP 0x162100) (Extract 7 0 (Var (V_TEMP 0x162000))) $;
	Move (V_TEMP 0x162200) (BinOp OP_AND (Var (V_TEMP 0x162100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162200))) $;
	Move (V_TEMP 0x162500) (BinOp OP_LSHIFT (Var (V_TEMP 0x162400)) (Word 14 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162300)) (Var (V_TEMP 0x162500))) $;
	Move (V_TEMP 0x162900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0x7fff 16)) $;
	Move (V_TEMP 0x162600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 127 128)) $;
	Move (V_TEMP 0x162700) (Extract 7 0 (Var (V_TEMP 0x162600))) $;
	Move (V_TEMP 0x162800) (BinOp OP_AND (Var (V_TEMP 0x162700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162a00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162800))) $;
	Move (V_TEMP 0x162b00) (BinOp OP_LSHIFT (Var (V_TEMP 0x162a00)) (Word 15 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162900)) (Var (V_TEMP 0x162b00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x001c17d3: SAR EAX,CL *)
(*    1841107: SAR EAX,CL *)
| 0x1c17d3 => Some (2,
	Move (V_TEMP 0xd5900) (BinOp OP_AND (Extract 7 0 (Var R_RCX)) (Word 0x1f 8)) $;
	Move (V_TEMP 0xd5a00) (Extract 31 0 (Var R_RAX)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_ARSHIFT (Extract 31 0 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xd5900))))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move (V_TEMP 0x5de00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xd5900)) (Word 0x0 8))) $;
	Move (V_TEMP 0x5df00) (BinOp OP_MINUS (Var (V_TEMP 0xd5900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x5e000) (BinOp OP_ARSHIFT (Var (V_TEMP 0xd5a00)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x5df00)))) $;
	Move (V_TEMP 0x5e100) (BinOp OP_AND (Var (V_TEMP 0x5e000)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5e300) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5e100)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5e400) (BinOp OP_XOR (Var (V_TEMP 0x5de00)) (Word 1 8)) $;
	Move (V_TEMP 0x5e500) (BinOp OP_AND (Var (V_TEMP 0x5e400)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5e600) (BinOp OP_AND (Var (V_TEMP 0x5de00)) (Var (V_TEMP 0x5e300))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5e500)) (Var (V_TEMP 0x5e600)))) $;
	Move (V_TEMP 0x5e900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xd5900)) (Word 0x1 8))) $;
	Move (V_TEMP 0x5ea00) (BinOp OP_XOR (Var (V_TEMP 0x5e900)) (Word 1 8)) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_AND (Var (V_TEMP 0x5ea00)) (Cast CAST_UNSIGNED 8 (Var R_OF)))) $;
	Move (V_TEMP 0x58800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xd5900)) (Word 0x0 8))) $;
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0x001c17d5: TEST EAX,EAX *)
(*    1841109: TEST EAX,EAX *)
| 0x1c17d5 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5b00) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5b00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c17d7: JZ 0x001c17f0 *)
(*    1841111: JZ 0x001c17f0 *)
| 0x1c17d7 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x1c17f0 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c17d9: BSF EAX,EAX *)
(*    1841113: BSF EAX,EAX *)
| 0x1c17d9 => Some (3,
	Move (V_TEMP 0x68200) (Word 0x0 32) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x68400) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 0x1 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x68400))) (
		Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x68200))) $;
		Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
	) (* else *) (
		Rep (Word 33 32) (
				Move (V_TEMP 0x68200) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND ((BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Var (V_TEMP 0x68200)))) (Word 0x1 32))) (Word 0x0 32))))) (Var (V_TEMP 0x68200)) (BinOp OP_PLUS (Var (V_TEMP 0x68200)) (Word 0x1 32)))
			) $;
		Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x68200))) $;
		Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
	)
)

(* 0x001c17dc: SUB RDX,RAX *)
(*    1841116: SUB RDX,RAX *)
| 0x1c17dc => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDX) (Var R_RAX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Var R_RAX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Var R_RAX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDX (BinOp OP_MINUS (Var R_RDX) (Var R_RAX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c17df: JBE 0x001c1a80 *)
(*    1841119: JBE 0x001c1a80 *)
| 0x1c17df => Some (6,
	Move (V_TEMP 0x25100) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25100))) (
		Jmp (Word 0x1c1a80 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c17e5: ADD RAX,RDI *)
(*    1841125: ADD RAX,RDI *)
| 0x1c17e5 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RAX) (Var R_RDI)) (Var R_RAX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RAX) (Var R_RDI)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_PLUS (Var R_RAX) (Var R_RDI)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c17e8: ADD RAX,RCX *)
(*    1841128: ADD RAX,RCX *)
| 0x1c17e8 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RAX) (Var R_RCX)) (Var R_RAX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RAX) (Var R_RCX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_PLUS (Var R_RAX) (Var R_RCX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c17eb: RET *)
(*    1841131: RET *)
| 0x1c17eb => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001c17f0: NEG RCX *)
(*    1841136: NEG RCX *)
| 0x1c17f0 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var R_RCX) (Word 0x0 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x0 64) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Word 0x0 64) (Var R_RCX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Word 0x0 64) (Var R_RCX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RCX (UnOp OP_NEG (Var R_RCX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c17f3: ADD RCX,0x10 *)
(*    1841139: ADD RCX,0x10 *)
| 0x1c17f3 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RCX) (Word 0x10 64)) (Var R_RCX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RCX) (Word 0x10 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x10 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RCX (BinOp OP_PLUS (Var R_RCX) (Word 0x10 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c17f7: SUB RDX,RCX *)
(*    1841143: SUB RDX,RCX *)
| 0x1c17f7 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDX) (Var R_RCX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Var R_RCX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Var R_RCX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDX (BinOp OP_MINUS (Var R_RDX) (Var R_RCX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c17fa: JBE 0x001c1a80 *)
(*    1841146: JBE 0x001c1a80 *)
| 0x1c17fa => Some (6,
	Move (V_TEMP 0x25100) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25100))) (
		Jmp (Word 0x1c1a80 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c1800: ADD RDI,0x10 *)
(*    1841152: ADD RDI,0x10 *)
| 0x1c1800 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) (Var R_RDI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x10 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c1804: SUB RDX,0x40 *)
(*    1841156: SUB RDX,0x40 *)
| 0x1c1804 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDX) (Word 0x40 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Word 0x40 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Word 0x40 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x40 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDX (BinOp OP_MINUS (Var R_RDX) (Word 0x40 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c1808: JBE 0x001c1970 *)
(*    1841160: JBE 0x001c1970 *)
| 0x1c1808 => Some (6,
	Move (V_TEMP 0x25100) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25100))) (
		Jmp (Word 0x1c1970 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c180e: NOP *)
(*    1841166: NOP *)
| 0x1c180e => Some (2,
	Nop
)

(* 0x001c1810: MOVDQA XMM0,xmmword ptr [RDI] *)
(*    1841168: MOVDQA XMM0,xmmword ptr [RDI] *)
| 0x1c1810 => Some (4,
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var R_RDI) LittleE 16) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Var (V_TEMP 0xd700)))
)

(* 0x001c1814: PCMPEQB XMM0,XMM1 *)
(*    1841172: PCMPEQB XMM0,XMM1 *)
| 0x1c1814 => Some (4,
	Move (V_TEMP 0x139500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 8 (Var R_YMM0)) (BinOp OP_TIMES (Var (V_TEMP 0x139500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x139700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 16 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 24 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 32 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 40 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 48 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 56 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 64 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 72 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 80 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 88 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13ab00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 96 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ab00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13ad00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 104 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ad00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13af00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 112 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13af00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13b100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 120 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13b300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM0))))
)

(* 0x001c1818: PMOVMSKB EAX,XMM0 *)
(*    1841176: PMOVMSKB EAX,XMM0 *)
| 0x1c1818 => Some (4,
	Move (V_TEMP 0x15cc00) (Word 0x0 16) $;
	Move (V_TEMP 0x15d000) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffe 16)) $;
	Move (V_TEMP 0x15cd00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 7 128)) $;
	Move (V_TEMP 0x15ce00) (Extract 7 0 (Var (V_TEMP 0x15cd00))) $;
	Move (V_TEMP 0x15cf00) (BinOp OP_AND (Var (V_TEMP 0x15ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d100) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15cf00))) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d000)) (Var (V_TEMP 0x15d100))) $;
	Move (V_TEMP 0x15d500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffd 16)) $;
	Move (V_TEMP 0x15d200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 15 128)) $;
	Move (V_TEMP 0x15d300) (Extract 7 0 (Var (V_TEMP 0x15d200))) $;
	Move (V_TEMP 0x15d400) (BinOp OP_AND (Var (V_TEMP 0x15d300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15d400))) $;
	Move (V_TEMP 0x15d700) (BinOp OP_LSHIFT (Var (V_TEMP 0x15d600)) (Word 1 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d500)) (Var (V_TEMP 0x15d700))) $;
	Move (V_TEMP 0x15db00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffb 16)) $;
	Move (V_TEMP 0x15d800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 23 128)) $;
	Move (V_TEMP 0x15d900) (Extract 7 0 (Var (V_TEMP 0x15d800))) $;
	Move (V_TEMP 0x15da00) (BinOp OP_AND (Var (V_TEMP 0x15d900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15dc00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15da00))) $;
	Move (V_TEMP 0x15dd00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15dc00)) (Word 2 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15db00)) (Var (V_TEMP 0x15dd00))) $;
	Move (V_TEMP 0x15e100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfff7 16)) $;
	Move (V_TEMP 0x15de00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 31 128)) $;
	Move (V_TEMP 0x15df00) (Extract 7 0 (Var (V_TEMP 0x15de00))) $;
	Move (V_TEMP 0x15e000) (BinOp OP_AND (Var (V_TEMP 0x15df00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e000))) $;
	Move (V_TEMP 0x15e300) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e200)) (Word 3 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e100)) (Var (V_TEMP 0x15e300))) $;
	Move (V_TEMP 0x15e700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffef 16)) $;
	Move (V_TEMP 0x15e400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 39 128)) $;
	Move (V_TEMP 0x15e500) (Extract 7 0 (Var (V_TEMP 0x15e400))) $;
	Move (V_TEMP 0x15e600) (BinOp OP_AND (Var (V_TEMP 0x15e500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e600))) $;
	Move (V_TEMP 0x15e900) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e800)) (Word 4 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e700)) (Var (V_TEMP 0x15e900))) $;
	Move (V_TEMP 0x15ed00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffdf 16)) $;
	Move (V_TEMP 0x15ea00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 47 128)) $;
	Move (V_TEMP 0x15eb00) (Extract 7 0 (Var (V_TEMP 0x15ea00))) $;
	Move (V_TEMP 0x15ec00) (BinOp OP_AND (Var (V_TEMP 0x15eb00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15ee00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15ec00))) $;
	Move (V_TEMP 0x15ef00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15ee00)) (Word 5 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ed00)) (Var (V_TEMP 0x15ef00))) $;
	Move (V_TEMP 0x15f300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffbf 16)) $;
	Move (V_TEMP 0x15f000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 55 128)) $;
	Move (V_TEMP 0x15f100) (Extract 7 0 (Var (V_TEMP 0x15f000))) $;
	Move (V_TEMP 0x15f200) (BinOp OP_AND (Var (V_TEMP 0x15f100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15f400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f200))) $;
	Move (V_TEMP 0x15f500) (BinOp OP_LSHIFT (Var (V_TEMP 0x15f400)) (Word 6 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f300)) (Var (V_TEMP 0x15f500))) $;
	Move (V_TEMP 0x15f900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xff7f 16)) $;
	Move (V_TEMP 0x15f600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 63 128)) $;
	Move (V_TEMP 0x15f700) (Extract 7 0 (Var (V_TEMP 0x15f600))) $;
	Move (V_TEMP 0x15f800) (BinOp OP_AND (Var (V_TEMP 0x15f700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15fa00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f800))) $;
	Move (V_TEMP 0x15fb00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15fa00)) (Word 7 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f900)) (Var (V_TEMP 0x15fb00))) $;
	Move (V_TEMP 0x15ff00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfeff 16)) $;
	Move (V_TEMP 0x15fc00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 71 128)) $;
	Move (V_TEMP 0x15fd00) (Extract 7 0 (Var (V_TEMP 0x15fc00))) $;
	Move (V_TEMP 0x15fe00) (BinOp OP_AND (Var (V_TEMP 0x15fd00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160000) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15fe00))) $;
	Move (V_TEMP 0x160100) (BinOp OP_LSHIFT (Var (V_TEMP 0x160000)) (Word 8 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ff00)) (Var (V_TEMP 0x160100))) $;
	Move (V_TEMP 0x160500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfdff 16)) $;
	Move (V_TEMP 0x160200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 79 128)) $;
	Move (V_TEMP 0x160300) (Extract 7 0 (Var (V_TEMP 0x160200))) $;
	Move (V_TEMP 0x160400) (BinOp OP_AND (Var (V_TEMP 0x160300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160400))) $;
	Move (V_TEMP 0x160700) (BinOp OP_LSHIFT (Var (V_TEMP 0x160600)) (Word 9 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160500)) (Var (V_TEMP 0x160700))) $;
	Move (V_TEMP 0x160b00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfbff 16)) $;
	Move (V_TEMP 0x160800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 87 128)) $;
	Move (V_TEMP 0x160900) (Extract 7 0 (Var (V_TEMP 0x160800))) $;
	Move (V_TEMP 0x160a00) (BinOp OP_AND (Var (V_TEMP 0x160900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160c00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160a00))) $;
	Move (V_TEMP 0x160d00) (BinOp OP_LSHIFT (Var (V_TEMP 0x160c00)) (Word 10 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160b00)) (Var (V_TEMP 0x160d00))) $;
	Move (V_TEMP 0x161100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xf7ff 16)) $;
	Move (V_TEMP 0x160e00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 95 128)) $;
	Move (V_TEMP 0x160f00) (Extract 7 0 (Var (V_TEMP 0x160e00))) $;
	Move (V_TEMP 0x161000) (BinOp OP_AND (Var (V_TEMP 0x160f00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161000))) $;
	Move (V_TEMP 0x161300) (BinOp OP_LSHIFT (Var (V_TEMP 0x161200)) (Word 11 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161100)) (Var (V_TEMP 0x161300))) $;
	Move (V_TEMP 0x161700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xefff 16)) $;
	Move (V_TEMP 0x161400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 103 128)) $;
	Move (V_TEMP 0x161500) (Extract 7 0 (Var (V_TEMP 0x161400))) $;
	Move (V_TEMP 0x161600) (BinOp OP_AND (Var (V_TEMP 0x161500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161600))) $;
	Move (V_TEMP 0x161900) (BinOp OP_LSHIFT (Var (V_TEMP 0x161800)) (Word 12 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161700)) (Var (V_TEMP 0x161900))) $;
	Move (V_TEMP 0x161d00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xdfff 16)) $;
	Move (V_TEMP 0x161a00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 111 128)) $;
	Move (V_TEMP 0x161b00) (Extract 7 0 (Var (V_TEMP 0x161a00))) $;
	Move (V_TEMP 0x161c00) (BinOp OP_AND (Var (V_TEMP 0x161b00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161e00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161c00))) $;
	Move (V_TEMP 0x161f00) (BinOp OP_LSHIFT (Var (V_TEMP 0x161e00)) (Word 13 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161d00)) (Var (V_TEMP 0x161f00))) $;
	Move (V_TEMP 0x162300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xbfff 16)) $;
	Move (V_TEMP 0x162000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 119 128)) $;
	Move (V_TEMP 0x162100) (Extract 7 0 (Var (V_TEMP 0x162000))) $;
	Move (V_TEMP 0x162200) (BinOp OP_AND (Var (V_TEMP 0x162100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162200))) $;
	Move (V_TEMP 0x162500) (BinOp OP_LSHIFT (Var (V_TEMP 0x162400)) (Word 14 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162300)) (Var (V_TEMP 0x162500))) $;
	Move (V_TEMP 0x162900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0x7fff 16)) $;
	Move (V_TEMP 0x162600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 127 128)) $;
	Move (V_TEMP 0x162700) (Extract 7 0 (Var (V_TEMP 0x162600))) $;
	Move (V_TEMP 0x162800) (BinOp OP_AND (Var (V_TEMP 0x162700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162a00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162800))) $;
	Move (V_TEMP 0x162b00) (BinOp OP_LSHIFT (Var (V_TEMP 0x162a00)) (Word 15 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162900)) (Var (V_TEMP 0x162b00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x001c181c: TEST EAX,EAX *)
(*    1841180: TEST EAX,EAX *)
| 0x1c181c => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5b00) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5b00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c181e: JNZ 0x001c1a10 *)
(*    1841182: JNZ 0x001c1a10 *)
| 0x1c181e => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x1c1a10 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c1824: MOVDQA XMM2,xmmword ptr [RDI + 0x10] *)
(*    1841188: MOVDQA XMM2,xmmword ptr [RDI + 0x10] *)
| 0x1c1824 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move R_YMM2 (Concat (Extract 255 128 (Var R_YMM2)) (Var (V_TEMP 0xd700)))
)

(* 0x001c1829: PCMPEQB XMM2,XMM1 *)
(*    1841193: PCMPEQB XMM2,XMM1 *)
| 0x1c1829 => Some (4,
	Move (V_TEMP 0x139500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM2)) (Extract 7 0 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 8 (Var R_YMM2)) (BinOp OP_TIMES (Var (V_TEMP 0x139500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x139700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM2)) (Extract 15 8 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 16 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x139900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM2)) (Extract 23 16 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 24 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x139b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM2)) (Extract 31 24 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 32 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x139d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM2)) (Extract 39 32 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 40 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x139f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM2)) (Extract 47 40 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 48 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13a100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM2)) (Extract 55 48 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 56 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13a300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM2)) (Extract 63 56 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 64 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13a500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM2)) (Extract 71 64 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 72 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13a700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM2)) (Extract 79 72 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 80 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13a900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM2)) (Extract 87 80 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 88 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13ab00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM2)) (Extract 95 88 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 96 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ab00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13ad00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM2)) (Extract 103 96 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 104 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ad00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13af00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM2)) (Extract 111 104 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 112 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13af00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13b100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM2)) (Extract 119 112 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 120 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13b300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM2)) (Extract 127 120 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 128 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM2))))
)

(* 0x001c182d: PMOVMSKB EAX,XMM2 *)
(*    1841197: PMOVMSKB EAX,XMM2 *)
| 0x1c182d => Some (4,
	Move (V_TEMP 0x15cc00) (Word 0x0 16) $;
	Move (V_TEMP 0x15d000) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffe 16)) $;
	Move (V_TEMP 0x15cd00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 7 128)) $;
	Move (V_TEMP 0x15ce00) (Extract 7 0 (Var (V_TEMP 0x15cd00))) $;
	Move (V_TEMP 0x15cf00) (BinOp OP_AND (Var (V_TEMP 0x15ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d100) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15cf00))) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d000)) (Var (V_TEMP 0x15d100))) $;
	Move (V_TEMP 0x15d500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffd 16)) $;
	Move (V_TEMP 0x15d200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 15 128)) $;
	Move (V_TEMP 0x15d300) (Extract 7 0 (Var (V_TEMP 0x15d200))) $;
	Move (V_TEMP 0x15d400) (BinOp OP_AND (Var (V_TEMP 0x15d300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15d400))) $;
	Move (V_TEMP 0x15d700) (BinOp OP_LSHIFT (Var (V_TEMP 0x15d600)) (Word 1 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d500)) (Var (V_TEMP 0x15d700))) $;
	Move (V_TEMP 0x15db00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffb 16)) $;
	Move (V_TEMP 0x15d800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 23 128)) $;
	Move (V_TEMP 0x15d900) (Extract 7 0 (Var (V_TEMP 0x15d800))) $;
	Move (V_TEMP 0x15da00) (BinOp OP_AND (Var (V_TEMP 0x15d900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15dc00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15da00))) $;
	Move (V_TEMP 0x15dd00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15dc00)) (Word 2 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15db00)) (Var (V_TEMP 0x15dd00))) $;
	Move (V_TEMP 0x15e100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfff7 16)) $;
	Move (V_TEMP 0x15de00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 31 128)) $;
	Move (V_TEMP 0x15df00) (Extract 7 0 (Var (V_TEMP 0x15de00))) $;
	Move (V_TEMP 0x15e000) (BinOp OP_AND (Var (V_TEMP 0x15df00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e000))) $;
	Move (V_TEMP 0x15e300) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e200)) (Word 3 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e100)) (Var (V_TEMP 0x15e300))) $;
	Move (V_TEMP 0x15e700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffef 16)) $;
	Move (V_TEMP 0x15e400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 39 128)) $;
	Move (V_TEMP 0x15e500) (Extract 7 0 (Var (V_TEMP 0x15e400))) $;
	Move (V_TEMP 0x15e600) (BinOp OP_AND (Var (V_TEMP 0x15e500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e600))) $;
	Move (V_TEMP 0x15e900) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e800)) (Word 4 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e700)) (Var (V_TEMP 0x15e900))) $;
	Move (V_TEMP 0x15ed00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffdf 16)) $;
	Move (V_TEMP 0x15ea00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 47 128)) $;
	Move (V_TEMP 0x15eb00) (Extract 7 0 (Var (V_TEMP 0x15ea00))) $;
	Move (V_TEMP 0x15ec00) (BinOp OP_AND (Var (V_TEMP 0x15eb00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15ee00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15ec00))) $;
	Move (V_TEMP 0x15ef00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15ee00)) (Word 5 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ed00)) (Var (V_TEMP 0x15ef00))) $;
	Move (V_TEMP 0x15f300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffbf 16)) $;
	Move (V_TEMP 0x15f000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 55 128)) $;
	Move (V_TEMP 0x15f100) (Extract 7 0 (Var (V_TEMP 0x15f000))) $;
	Move (V_TEMP 0x15f200) (BinOp OP_AND (Var (V_TEMP 0x15f100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15f400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f200))) $;
	Move (V_TEMP 0x15f500) (BinOp OP_LSHIFT (Var (V_TEMP 0x15f400)) (Word 6 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f300)) (Var (V_TEMP 0x15f500))) $;
	Move (V_TEMP 0x15f900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xff7f 16)) $;
	Move (V_TEMP 0x15f600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 63 128)) $;
	Move (V_TEMP 0x15f700) (Extract 7 0 (Var (V_TEMP 0x15f600))) $;
	Move (V_TEMP 0x15f800) (BinOp OP_AND (Var (V_TEMP 0x15f700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15fa00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f800))) $;
	Move (V_TEMP 0x15fb00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15fa00)) (Word 7 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f900)) (Var (V_TEMP 0x15fb00))) $;
	Move (V_TEMP 0x15ff00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfeff 16)) $;
	Move (V_TEMP 0x15fc00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 71 128)) $;
	Move (V_TEMP 0x15fd00) (Extract 7 0 (Var (V_TEMP 0x15fc00))) $;
	Move (V_TEMP 0x15fe00) (BinOp OP_AND (Var (V_TEMP 0x15fd00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160000) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15fe00))) $;
	Move (V_TEMP 0x160100) (BinOp OP_LSHIFT (Var (V_TEMP 0x160000)) (Word 8 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ff00)) (Var (V_TEMP 0x160100))) $;
	Move (V_TEMP 0x160500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfdff 16)) $;
	Move (V_TEMP 0x160200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 79 128)) $;
	Move (V_TEMP 0x160300) (Extract 7 0 (Var (V_TEMP 0x160200))) $;
	Move (V_TEMP 0x160400) (BinOp OP_AND (Var (V_TEMP 0x160300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160400))) $;
	Move (V_TEMP 0x160700) (BinOp OP_LSHIFT (Var (V_TEMP 0x160600)) (Word 9 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160500)) (Var (V_TEMP 0x160700))) $;
	Move (V_TEMP 0x160b00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfbff 16)) $;
	Move (V_TEMP 0x160800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 87 128)) $;
	Move (V_TEMP 0x160900) (Extract 7 0 (Var (V_TEMP 0x160800))) $;
	Move (V_TEMP 0x160a00) (BinOp OP_AND (Var (V_TEMP 0x160900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160c00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160a00))) $;
	Move (V_TEMP 0x160d00) (BinOp OP_LSHIFT (Var (V_TEMP 0x160c00)) (Word 10 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160b00)) (Var (V_TEMP 0x160d00))) $;
	Move (V_TEMP 0x161100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xf7ff 16)) $;
	Move (V_TEMP 0x160e00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 95 128)) $;
	Move (V_TEMP 0x160f00) (Extract 7 0 (Var (V_TEMP 0x160e00))) $;
	Move (V_TEMP 0x161000) (BinOp OP_AND (Var (V_TEMP 0x160f00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161000))) $;
	Move (V_TEMP 0x161300) (BinOp OP_LSHIFT (Var (V_TEMP 0x161200)) (Word 11 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161100)) (Var (V_TEMP 0x161300))) $;
	Move (V_TEMP 0x161700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xefff 16)) $;
	Move (V_TEMP 0x161400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 103 128)) $;
	Move (V_TEMP 0x161500) (Extract 7 0 (Var (V_TEMP 0x161400))) $;
	Move (V_TEMP 0x161600) (BinOp OP_AND (Var (V_TEMP 0x161500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161600))) $;
	Move (V_TEMP 0x161900) (BinOp OP_LSHIFT (Var (V_TEMP 0x161800)) (Word 12 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161700)) (Var (V_TEMP 0x161900))) $;
	Move (V_TEMP 0x161d00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xdfff 16)) $;
	Move (V_TEMP 0x161a00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 111 128)) $;
	Move (V_TEMP 0x161b00) (Extract 7 0 (Var (V_TEMP 0x161a00))) $;
	Move (V_TEMP 0x161c00) (BinOp OP_AND (Var (V_TEMP 0x161b00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161e00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161c00))) $;
	Move (V_TEMP 0x161f00) (BinOp OP_LSHIFT (Var (V_TEMP 0x161e00)) (Word 13 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161d00)) (Var (V_TEMP 0x161f00))) $;
	Move (V_TEMP 0x162300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xbfff 16)) $;
	Move (V_TEMP 0x162000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 119 128)) $;
	Move (V_TEMP 0x162100) (Extract 7 0 (Var (V_TEMP 0x162000))) $;
	Move (V_TEMP 0x162200) (BinOp OP_AND (Var (V_TEMP 0x162100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162200))) $;
	Move (V_TEMP 0x162500) (BinOp OP_LSHIFT (Var (V_TEMP 0x162400)) (Word 14 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162300)) (Var (V_TEMP 0x162500))) $;
	Move (V_TEMP 0x162900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0x7fff 16)) $;
	Move (V_TEMP 0x162600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 127 128)) $;
	Move (V_TEMP 0x162700) (Extract 7 0 (Var (V_TEMP 0x162600))) $;
	Move (V_TEMP 0x162800) (BinOp OP_AND (Var (V_TEMP 0x162700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162a00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162800))) $;
	Move (V_TEMP 0x162b00) (BinOp OP_LSHIFT (Var (V_TEMP 0x162a00)) (Word 15 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162900)) (Var (V_TEMP 0x162b00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x001c1831: TEST EAX,EAX *)
(*    1841201: TEST EAX,EAX *)
| 0x1c1831 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5b00) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5b00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c1833: JNZ 0x001c1a20 *)
(*    1841203: JNZ 0x001c1a20 *)
| 0x1c1833 => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x1c1a20 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c1839: MOVDQA XMM3,xmmword ptr [RDI + 0x20] *)
(*    1841209: MOVDQA XMM3,xmmword ptr [RDI + 0x20] *)
| 0x1c1839 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (Var (V_TEMP 0xd700)))
)

(* 0x001c183e: PCMPEQB XMM3,XMM1 *)
(*    1841214: PCMPEQB XMM3,XMM1 *)
| 0x1c183e => Some (4,
	Move (V_TEMP 0x139500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM3)) (Extract 7 0 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 8 (Var R_YMM3)) (BinOp OP_TIMES (Var (V_TEMP 0x139500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x139700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM3)) (Extract 15 8 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 16 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x139900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM3)) (Extract 23 16 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 24 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x139b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM3)) (Extract 31 24 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 32 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x139d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM3)) (Extract 39 32 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 40 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x139f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM3)) (Extract 47 40 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 48 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13a100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM3)) (Extract 55 48 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 56 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13a300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM3)) (Extract 63 56 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 64 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13a500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM3)) (Extract 71 64 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 72 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13a700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM3)) (Extract 79 72 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 80 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13a900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM3)) (Extract 87 80 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 88 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13ab00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM3)) (Extract 95 88 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 96 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ab00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13ad00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM3)) (Extract 103 96 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 104 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ad00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13af00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM3)) (Extract 111 104 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 112 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13af00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13b100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM3)) (Extract 119 112 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 120 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13b300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM3)) (Extract 127 120 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM3))))
)

(* 0x001c1842: PMOVMSKB EAX,XMM3 *)
(*    1841218: PMOVMSKB EAX,XMM3 *)
| 0x1c1842 => Some (4,
	Move (V_TEMP 0x15cc00) (Word 0x0 16) $;
	Move (V_TEMP 0x15d000) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffe 16)) $;
	Move (V_TEMP 0x15cd00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 7 128)) $;
	Move (V_TEMP 0x15ce00) (Extract 7 0 (Var (V_TEMP 0x15cd00))) $;
	Move (V_TEMP 0x15cf00) (BinOp OP_AND (Var (V_TEMP 0x15ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d100) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15cf00))) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d000)) (Var (V_TEMP 0x15d100))) $;
	Move (V_TEMP 0x15d500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffd 16)) $;
	Move (V_TEMP 0x15d200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 15 128)) $;
	Move (V_TEMP 0x15d300) (Extract 7 0 (Var (V_TEMP 0x15d200))) $;
	Move (V_TEMP 0x15d400) (BinOp OP_AND (Var (V_TEMP 0x15d300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15d400))) $;
	Move (V_TEMP 0x15d700) (BinOp OP_LSHIFT (Var (V_TEMP 0x15d600)) (Word 1 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d500)) (Var (V_TEMP 0x15d700))) $;
	Move (V_TEMP 0x15db00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffb 16)) $;
	Move (V_TEMP 0x15d800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 23 128)) $;
	Move (V_TEMP 0x15d900) (Extract 7 0 (Var (V_TEMP 0x15d800))) $;
	Move (V_TEMP 0x15da00) (BinOp OP_AND (Var (V_TEMP 0x15d900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15dc00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15da00))) $;
	Move (V_TEMP 0x15dd00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15dc00)) (Word 2 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15db00)) (Var (V_TEMP 0x15dd00))) $;
	Move (V_TEMP 0x15e100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfff7 16)) $;
	Move (V_TEMP 0x15de00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 31 128)) $;
	Move (V_TEMP 0x15df00) (Extract 7 0 (Var (V_TEMP 0x15de00))) $;
	Move (V_TEMP 0x15e000) (BinOp OP_AND (Var (V_TEMP 0x15df00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e000))) $;
	Move (V_TEMP 0x15e300) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e200)) (Word 3 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e100)) (Var (V_TEMP 0x15e300))) $;
	Move (V_TEMP 0x15e700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffef 16)) $;
	Move (V_TEMP 0x15e400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 39 128)) $;
	Move (V_TEMP 0x15e500) (Extract 7 0 (Var (V_TEMP 0x15e400))) $;
	Move (V_TEMP 0x15e600) (BinOp OP_AND (Var (V_TEMP 0x15e500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e600))) $;
	Move (V_TEMP 0x15e900) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e800)) (Word 4 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e700)) (Var (V_TEMP 0x15e900))) $;
	Move (V_TEMP 0x15ed00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffdf 16)) $;
	Move (V_TEMP 0x15ea00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 47 128)) $;
	Move (V_TEMP 0x15eb00) (Extract 7 0 (Var (V_TEMP 0x15ea00))) $;
	Move (V_TEMP 0x15ec00) (BinOp OP_AND (Var (V_TEMP 0x15eb00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15ee00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15ec00))) $;
	Move (V_TEMP 0x15ef00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15ee00)) (Word 5 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ed00)) (Var (V_TEMP 0x15ef00))) $;
	Move (V_TEMP 0x15f300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffbf 16)) $;
	Move (V_TEMP 0x15f000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 55 128)) $;
	Move (V_TEMP 0x15f100) (Extract 7 0 (Var (V_TEMP 0x15f000))) $;
	Move (V_TEMP 0x15f200) (BinOp OP_AND (Var (V_TEMP 0x15f100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15f400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f200))) $;
	Move (V_TEMP 0x15f500) (BinOp OP_LSHIFT (Var (V_TEMP 0x15f400)) (Word 6 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f300)) (Var (V_TEMP 0x15f500))) $;
	Move (V_TEMP 0x15f900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xff7f 16)) $;
	Move (V_TEMP 0x15f600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 63 128)) $;
	Move (V_TEMP 0x15f700) (Extract 7 0 (Var (V_TEMP 0x15f600))) $;
	Move (V_TEMP 0x15f800) (BinOp OP_AND (Var (V_TEMP 0x15f700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15fa00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f800))) $;
	Move (V_TEMP 0x15fb00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15fa00)) (Word 7 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f900)) (Var (V_TEMP 0x15fb00))) $;
	Move (V_TEMP 0x15ff00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfeff 16)) $;
	Move (V_TEMP 0x15fc00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 71 128)) $;
	Move (V_TEMP 0x15fd00) (Extract 7 0 (Var (V_TEMP 0x15fc00))) $;
	Move (V_TEMP 0x15fe00) (BinOp OP_AND (Var (V_TEMP 0x15fd00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160000) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15fe00))) $;
	Move (V_TEMP 0x160100) (BinOp OP_LSHIFT (Var (V_TEMP 0x160000)) (Word 8 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ff00)) (Var (V_TEMP 0x160100))) $;
	Move (V_TEMP 0x160500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfdff 16)) $;
	Move (V_TEMP 0x160200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 79 128)) $;
	Move (V_TEMP 0x160300) (Extract 7 0 (Var (V_TEMP 0x160200))) $;
	Move (V_TEMP 0x160400) (BinOp OP_AND (Var (V_TEMP 0x160300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160400))) $;
	Move (V_TEMP 0x160700) (BinOp OP_LSHIFT (Var (V_TEMP 0x160600)) (Word 9 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160500)) (Var (V_TEMP 0x160700))) $;
	Move (V_TEMP 0x160b00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfbff 16)) $;
	Move (V_TEMP 0x160800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 87 128)) $;
	Move (V_TEMP 0x160900) (Extract 7 0 (Var (V_TEMP 0x160800))) $;
	Move (V_TEMP 0x160a00) (BinOp OP_AND (Var (V_TEMP 0x160900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160c00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160a00))) $;
	Move (V_TEMP 0x160d00) (BinOp OP_LSHIFT (Var (V_TEMP 0x160c00)) (Word 10 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160b00)) (Var (V_TEMP 0x160d00))) $;
	Move (V_TEMP 0x161100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xf7ff 16)) $;
	Move (V_TEMP 0x160e00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 95 128)) $;
	Move (V_TEMP 0x160f00) (Extract 7 0 (Var (V_TEMP 0x160e00))) $;
	Move (V_TEMP 0x161000) (BinOp OP_AND (Var (V_TEMP 0x160f00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161000))) $;
	Move (V_TEMP 0x161300) (BinOp OP_LSHIFT (Var (V_TEMP 0x161200)) (Word 11 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161100)) (Var (V_TEMP 0x161300))) $;
	Move (V_TEMP 0x161700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xefff 16)) $;
	Move (V_TEMP 0x161400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 103 128)) $;
	Move (V_TEMP 0x161500) (Extract 7 0 (Var (V_TEMP 0x161400))) $;
	Move (V_TEMP 0x161600) (BinOp OP_AND (Var (V_TEMP 0x161500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161600))) $;
	Move (V_TEMP 0x161900) (BinOp OP_LSHIFT (Var (V_TEMP 0x161800)) (Word 12 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161700)) (Var (V_TEMP 0x161900))) $;
	Move (V_TEMP 0x161d00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xdfff 16)) $;
	Move (V_TEMP 0x161a00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 111 128)) $;
	Move (V_TEMP 0x161b00) (Extract 7 0 (Var (V_TEMP 0x161a00))) $;
	Move (V_TEMP 0x161c00) (BinOp OP_AND (Var (V_TEMP 0x161b00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161e00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161c00))) $;
	Move (V_TEMP 0x161f00) (BinOp OP_LSHIFT (Var (V_TEMP 0x161e00)) (Word 13 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161d00)) (Var (V_TEMP 0x161f00))) $;
	Move (V_TEMP 0x162300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xbfff 16)) $;
	Move (V_TEMP 0x162000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 119 128)) $;
	Move (V_TEMP 0x162100) (Extract 7 0 (Var (V_TEMP 0x162000))) $;
	Move (V_TEMP 0x162200) (BinOp OP_AND (Var (V_TEMP 0x162100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162200))) $;
	Move (V_TEMP 0x162500) (BinOp OP_LSHIFT (Var (V_TEMP 0x162400)) (Word 14 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162300)) (Var (V_TEMP 0x162500))) $;
	Move (V_TEMP 0x162900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0x7fff 16)) $;
	Move (V_TEMP 0x162600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 127 128)) $;
	Move (V_TEMP 0x162700) (Extract 7 0 (Var (V_TEMP 0x162600))) $;
	Move (V_TEMP 0x162800) (BinOp OP_AND (Var (V_TEMP 0x162700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162a00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162800))) $;
	Move (V_TEMP 0x162b00) (BinOp OP_LSHIFT (Var (V_TEMP 0x162a00)) (Word 15 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162900)) (Var (V_TEMP 0x162b00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x001c1846: TEST EAX,EAX *)
(*    1841222: TEST EAX,EAX *)
| 0x1c1846 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5b00) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5b00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c1848: JNZ 0x001c1a30 *)
(*    1841224: JNZ 0x001c1a30 *)
| 0x1c1848 => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x1c1a30 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c184e: MOVDQA XMM4,xmmword ptr [RDI + 0x30] *)
(*    1841230: MOVDQA XMM4,xmmword ptr [RDI + 0x30] *)
| 0x1c184e => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x30 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move R_YMM4 (Concat (Extract 255 128 (Var R_YMM4)) (Var (V_TEMP 0xd700)))
)

(* 0x001c1853: PCMPEQB XMM4,XMM1 *)
(*    1841235: PCMPEQB XMM4,XMM1 *)
| 0x1c1853 => Some (4,
	Move (V_TEMP 0x139500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM4)) (Extract 7 0 (Var R_YMM1)))) $;
	Move R_YMM4 (Concat (Extract 255 8 (Var R_YMM4)) (BinOp OP_TIMES (Var (V_TEMP 0x139500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x139700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM4)) (Extract 15 8 (Var R_YMM1)))) $;
	Move R_YMM4 (Concat (Extract 255 16 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x139900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM4)) (Extract 23 16 (Var R_YMM1)))) $;
	Move R_YMM4 (Concat (Extract 255 24 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x139b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM4)) (Extract 31 24 (Var R_YMM1)))) $;
	Move R_YMM4 (Concat (Extract 255 32 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x139d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM4)) (Extract 39 32 (Var R_YMM1)))) $;
	Move R_YMM4 (Concat (Extract 255 40 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x139f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM4)) (Extract 47 40 (Var R_YMM1)))) $;
	Move R_YMM4 (Concat (Extract 255 48 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x13a100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM4)) (Extract 55 48 (Var R_YMM1)))) $;
	Move R_YMM4 (Concat (Extract 255 56 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x13a300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM4)) (Extract 63 56 (Var R_YMM1)))) $;
	Move R_YMM4 (Concat (Extract 255 64 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x13a500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM4)) (Extract 71 64 (Var R_YMM1)))) $;
	Move R_YMM4 (Concat (Extract 255 72 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x13a700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM4)) (Extract 79 72 (Var R_YMM1)))) $;
	Move R_YMM4 (Concat (Extract 255 80 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x13a900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM4)) (Extract 87 80 (Var R_YMM1)))) $;
	Move R_YMM4 (Concat (Extract 255 88 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x13ab00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM4)) (Extract 95 88 (Var R_YMM1)))) $;
	Move R_YMM4 (Concat (Extract 255 96 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ab00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x13ad00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM4)) (Extract 103 96 (Var R_YMM1)))) $;
	Move R_YMM4 (Concat (Extract 255 104 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ad00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x13af00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM4)) (Extract 111 104 (Var R_YMM1)))) $;
	Move R_YMM4 (Concat (Extract 255 112 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13af00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x13b100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM4)) (Extract 119 112 (Var R_YMM1)))) $;
	Move R_YMM4 (Concat (Extract 255 120 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x13b300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM4)) (Extract 127 120 (Var R_YMM1)))) $;
	Move R_YMM4 (Concat (Extract 255 128 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM4))))
)

(* 0x001c1857: ADD RDI,0x40 *)
(*    1841239: ADD RDI,0x40 *)
| 0x1c1857 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDI) (Word 0x40 64)) (Var R_RDI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDI) (Word 0x40 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x40 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_PLUS (Var R_RDI) (Word 0x40 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c185b: PMOVMSKB EAX,XMM4 *)
(*    1841243: PMOVMSKB EAX,XMM4 *)
| 0x1c185b => Some (4,
	Move (V_TEMP 0x15cc00) (Word 0x0 16) $;
	Move (V_TEMP 0x15d000) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffe 16)) $;
	Move (V_TEMP 0x15cd00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM4)) (Word 7 128)) $;
	Move (V_TEMP 0x15ce00) (Extract 7 0 (Var (V_TEMP 0x15cd00))) $;
	Move (V_TEMP 0x15cf00) (BinOp OP_AND (Var (V_TEMP 0x15ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d100) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15cf00))) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d000)) (Var (V_TEMP 0x15d100))) $;
	Move (V_TEMP 0x15d500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffd 16)) $;
	Move (V_TEMP 0x15d200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM4)) (Word 15 128)) $;
	Move (V_TEMP 0x15d300) (Extract 7 0 (Var (V_TEMP 0x15d200))) $;
	Move (V_TEMP 0x15d400) (BinOp OP_AND (Var (V_TEMP 0x15d300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15d400))) $;
	Move (V_TEMP 0x15d700) (BinOp OP_LSHIFT (Var (V_TEMP 0x15d600)) (Word 1 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d500)) (Var (V_TEMP 0x15d700))) $;
	Move (V_TEMP 0x15db00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffb 16)) $;
	Move (V_TEMP 0x15d800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM4)) (Word 23 128)) $;
	Move (V_TEMP 0x15d900) (Extract 7 0 (Var (V_TEMP 0x15d800))) $;
	Move (V_TEMP 0x15da00) (BinOp OP_AND (Var (V_TEMP 0x15d900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15dc00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15da00))) $;
	Move (V_TEMP 0x15dd00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15dc00)) (Word 2 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15db00)) (Var (V_TEMP 0x15dd00))) $;
	Move (V_TEMP 0x15e100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfff7 16)) $;
	Move (V_TEMP 0x15de00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM4)) (Word 31 128)) $;
	Move (V_TEMP 0x15df00) (Extract 7 0 (Var (V_TEMP 0x15de00))) $;
	Move (V_TEMP 0x15e000) (BinOp OP_AND (Var (V_TEMP 0x15df00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e000))) $;
	Move (V_TEMP 0x15e300) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e200)) (Word 3 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e100)) (Var (V_TEMP 0x15e300))) $;
	Move (V_TEMP 0x15e700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffef 16)) $;
	Move (V_TEMP 0x15e400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM4)) (Word 39 128)) $;
	Move (V_TEMP 0x15e500) (Extract 7 0 (Var (V_TEMP 0x15e400))) $;
	Move (V_TEMP 0x15e600) (BinOp OP_AND (Var (V_TEMP 0x15e500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e600))) $;
	Move (V_TEMP 0x15e900) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e800)) (Word 4 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e700)) (Var (V_TEMP 0x15e900))) $;
	Move (V_TEMP 0x15ed00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffdf 16)) $;
	Move (V_TEMP 0x15ea00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM4)) (Word 47 128)) $;
	Move (V_TEMP 0x15eb00) (Extract 7 0 (Var (V_TEMP 0x15ea00))) $;
	Move (V_TEMP 0x15ec00) (BinOp OP_AND (Var (V_TEMP 0x15eb00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15ee00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15ec00))) $;
	Move (V_TEMP 0x15ef00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15ee00)) (Word 5 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ed00)) (Var (V_TEMP 0x15ef00))) $;
	Move (V_TEMP 0x15f300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffbf 16)) $;
	Move (V_TEMP 0x15f000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM4)) (Word 55 128)) $;
	Move (V_TEMP 0x15f100) (Extract 7 0 (Var (V_TEMP 0x15f000))) $;
	Move (V_TEMP 0x15f200) (BinOp OP_AND (Var (V_TEMP 0x15f100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15f400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f200))) $;
	Move (V_TEMP 0x15f500) (BinOp OP_LSHIFT (Var (V_TEMP 0x15f400)) (Word 6 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f300)) (Var (V_TEMP 0x15f500))) $;
	Move (V_TEMP 0x15f900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xff7f 16)) $;
	Move (V_TEMP 0x15f600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM4)) (Word 63 128)) $;
	Move (V_TEMP 0x15f700) (Extract 7 0 (Var (V_TEMP 0x15f600))) $;
	Move (V_TEMP 0x15f800) (BinOp OP_AND (Var (V_TEMP 0x15f700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15fa00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f800))) $;
	Move (V_TEMP 0x15fb00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15fa00)) (Word 7 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f900)) (Var (V_TEMP 0x15fb00))) $;
	Move (V_TEMP 0x15ff00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfeff 16)) $;
	Move (V_TEMP 0x15fc00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM4)) (Word 71 128)) $;
	Move (V_TEMP 0x15fd00) (Extract 7 0 (Var (V_TEMP 0x15fc00))) $;
	Move (V_TEMP 0x15fe00) (BinOp OP_AND (Var (V_TEMP 0x15fd00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160000) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15fe00))) $;
	Move (V_TEMP 0x160100) (BinOp OP_LSHIFT (Var (V_TEMP 0x160000)) (Word 8 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ff00)) (Var (V_TEMP 0x160100))) $;
	Move (V_TEMP 0x160500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfdff 16)) $;
	Move (V_TEMP 0x160200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM4)) (Word 79 128)) $;
	Move (V_TEMP 0x160300) (Extract 7 0 (Var (V_TEMP 0x160200))) $;
	Move (V_TEMP 0x160400) (BinOp OP_AND (Var (V_TEMP 0x160300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160400))) $;
	Move (V_TEMP 0x160700) (BinOp OP_LSHIFT (Var (V_TEMP 0x160600)) (Word 9 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160500)) (Var (V_TEMP 0x160700))) $;
	Move (V_TEMP 0x160b00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfbff 16)) $;
	Move (V_TEMP 0x160800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM4)) (Word 87 128)) $;
	Move (V_TEMP 0x160900) (Extract 7 0 (Var (V_TEMP 0x160800))) $;
	Move (V_TEMP 0x160a00) (BinOp OP_AND (Var (V_TEMP 0x160900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160c00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160a00))) $;
	Move (V_TEMP 0x160d00) (BinOp OP_LSHIFT (Var (V_TEMP 0x160c00)) (Word 10 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160b00)) (Var (V_TEMP 0x160d00))) $;
	Move (V_TEMP 0x161100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xf7ff 16)) $;
	Move (V_TEMP 0x160e00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM4)) (Word 95 128)) $;
	Move (V_TEMP 0x160f00) (Extract 7 0 (Var (V_TEMP 0x160e00))) $;
	Move (V_TEMP 0x161000) (BinOp OP_AND (Var (V_TEMP 0x160f00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161000))) $;
	Move (V_TEMP 0x161300) (BinOp OP_LSHIFT (Var (V_TEMP 0x161200)) (Word 11 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161100)) (Var (V_TEMP 0x161300))) $;
	Move (V_TEMP 0x161700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xefff 16)) $;
	Move (V_TEMP 0x161400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM4)) (Word 103 128)) $;
	Move (V_TEMP 0x161500) (Extract 7 0 (Var (V_TEMP 0x161400))) $;
	Move (V_TEMP 0x161600) (BinOp OP_AND (Var (V_TEMP 0x161500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161600))) $;
	Move (V_TEMP 0x161900) (BinOp OP_LSHIFT (Var (V_TEMP 0x161800)) (Word 12 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161700)) (Var (V_TEMP 0x161900))) $;
	Move (V_TEMP 0x161d00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xdfff 16)) $;
	Move (V_TEMP 0x161a00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM4)) (Word 111 128)) $;
	Move (V_TEMP 0x161b00) (Extract 7 0 (Var (V_TEMP 0x161a00))) $;
	Move (V_TEMP 0x161c00) (BinOp OP_AND (Var (V_TEMP 0x161b00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161e00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161c00))) $;
	Move (V_TEMP 0x161f00) (BinOp OP_LSHIFT (Var (V_TEMP 0x161e00)) (Word 13 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161d00)) (Var (V_TEMP 0x161f00))) $;
	Move (V_TEMP 0x162300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xbfff 16)) $;
	Move (V_TEMP 0x162000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM4)) (Word 119 128)) $;
	Move (V_TEMP 0x162100) (Extract 7 0 (Var (V_TEMP 0x162000))) $;
	Move (V_TEMP 0x162200) (BinOp OP_AND (Var (V_TEMP 0x162100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162200))) $;
	Move (V_TEMP 0x162500) (BinOp OP_LSHIFT (Var (V_TEMP 0x162400)) (Word 14 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162300)) (Var (V_TEMP 0x162500))) $;
	Move (V_TEMP 0x162900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0x7fff 16)) $;
	Move (V_TEMP 0x162600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM4)) (Word 127 128)) $;
	Move (V_TEMP 0x162700) (Extract 7 0 (Var (V_TEMP 0x162600))) $;
	Move (V_TEMP 0x162800) (BinOp OP_AND (Var (V_TEMP 0x162700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162a00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162800))) $;
	Move (V_TEMP 0x162b00) (BinOp OP_LSHIFT (Var (V_TEMP 0x162a00)) (Word 15 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162900)) (Var (V_TEMP 0x162b00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x001c185f: TEST EAX,EAX *)
(*    1841247: TEST EAX,EAX *)
| 0x1c185f => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5b00) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5b00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c1861: JNZ 0x001c1a00 *)
(*    1841249: JNZ 0x001c1a00 *)
| 0x1c1861 => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x1c1a00 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c1867: TEST RDI,0x3f *)
(*    1841255: TEST RDI,0x3f *)
| 0x1c1867 => Some (7,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5500) (BinOp OP_AND (Var R_RDI) (Word 0x3f 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5500)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5500)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5500)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c186e: JZ 0x001c18e0 *)
(*    1841262: JZ 0x001c18e0 *)
| 0x1c186e => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x1c18e0 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c1870: SUB RDX,0x40 *)
(*    1841264: SUB RDX,0x40 *)
| 0x1c1870 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDX) (Word 0x40 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Word 0x40 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Word 0x40 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x40 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDX (BinOp OP_MINUS (Var R_RDX) (Word 0x40 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c1874: JBE 0x001c1970 *)
(*    1841268: JBE 0x001c1970 *)
| 0x1c1874 => Some (6,
	Move (V_TEMP 0x25100) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25100))) (
		Jmp (Word 0x1c1970 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c187a: MOVDQA XMM0,xmmword ptr [RDI] *)
(*    1841274: MOVDQA XMM0,xmmword ptr [RDI] *)
| 0x1c187a => Some (4,
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var R_RDI) LittleE 16) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Var (V_TEMP 0xd700)))
)

(* 0x001c187e: PCMPEQB XMM0,XMM1 *)
(*    1841278: PCMPEQB XMM0,XMM1 *)
| 0x1c187e => Some (4,
	Move (V_TEMP 0x139500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 8 (Var R_YMM0)) (BinOp OP_TIMES (Var (V_TEMP 0x139500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x139700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 16 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 24 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 32 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 40 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 48 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 56 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 64 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 72 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 80 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 88 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13ab00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 96 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ab00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13ad00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 104 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ad00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13af00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 112 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13af00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13b100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 120 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13b300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM0))))
)

(* 0x001c1882: PMOVMSKB EAX,XMM0 *)
(*    1841282: PMOVMSKB EAX,XMM0 *)
| 0x1c1882 => Some (4,
	Move (V_TEMP 0x15cc00) (Word 0x0 16) $;
	Move (V_TEMP 0x15d000) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffe 16)) $;
	Move (V_TEMP 0x15cd00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 7 128)) $;
	Move (V_TEMP 0x15ce00) (Extract 7 0 (Var (V_TEMP 0x15cd00))) $;
	Move (V_TEMP 0x15cf00) (BinOp OP_AND (Var (V_TEMP 0x15ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d100) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15cf00))) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d000)) (Var (V_TEMP 0x15d100))) $;
	Move (V_TEMP 0x15d500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffd 16)) $;
	Move (V_TEMP 0x15d200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 15 128)) $;
	Move (V_TEMP 0x15d300) (Extract 7 0 (Var (V_TEMP 0x15d200))) $;
	Move (V_TEMP 0x15d400) (BinOp OP_AND (Var (V_TEMP 0x15d300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15d400))) $;
	Move (V_TEMP 0x15d700) (BinOp OP_LSHIFT (Var (V_TEMP 0x15d600)) (Word 1 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d500)) (Var (V_TEMP 0x15d700))) $;
	Move (V_TEMP 0x15db00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffb 16)) $;
	Move (V_TEMP 0x15d800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 23 128)) $;
	Move (V_TEMP 0x15d900) (Extract 7 0 (Var (V_TEMP 0x15d800))) $;
	Move (V_TEMP 0x15da00) (BinOp OP_AND (Var (V_TEMP 0x15d900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15dc00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15da00))) $;
	Move (V_TEMP 0x15dd00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15dc00)) (Word 2 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15db00)) (Var (V_TEMP 0x15dd00))) $;
	Move (V_TEMP 0x15e100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfff7 16)) $;
	Move (V_TEMP 0x15de00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 31 128)) $;
	Move (V_TEMP 0x15df00) (Extract 7 0 (Var (V_TEMP 0x15de00))) $;
	Move (V_TEMP 0x15e000) (BinOp OP_AND (Var (V_TEMP 0x15df00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e000))) $;
	Move (V_TEMP 0x15e300) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e200)) (Word 3 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e100)) (Var (V_TEMP 0x15e300))) $;
	Move (V_TEMP 0x15e700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffef 16)) $;
	Move (V_TEMP 0x15e400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 39 128)) $;
	Move (V_TEMP 0x15e500) (Extract 7 0 (Var (V_TEMP 0x15e400))) $;
	Move (V_TEMP 0x15e600) (BinOp OP_AND (Var (V_TEMP 0x15e500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e600))) $;
	Move (V_TEMP 0x15e900) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e800)) (Word 4 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e700)) (Var (V_TEMP 0x15e900))) $;
	Move (V_TEMP 0x15ed00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffdf 16)) $;
	Move (V_TEMP 0x15ea00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 47 128)) $;
	Move (V_TEMP 0x15eb00) (Extract 7 0 (Var (V_TEMP 0x15ea00))) $;
	Move (V_TEMP 0x15ec00) (BinOp OP_AND (Var (V_TEMP 0x15eb00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15ee00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15ec00))) $;
	Move (V_TEMP 0x15ef00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15ee00)) (Word 5 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ed00)) (Var (V_TEMP 0x15ef00))) $;
	Move (V_TEMP 0x15f300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffbf 16)) $;
	Move (V_TEMP 0x15f000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 55 128)) $;
	Move (V_TEMP 0x15f100) (Extract 7 0 (Var (V_TEMP 0x15f000))) $;
	Move (V_TEMP 0x15f200) (BinOp OP_AND (Var (V_TEMP 0x15f100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15f400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f200))) $;
	Move (V_TEMP 0x15f500) (BinOp OP_LSHIFT (Var (V_TEMP 0x15f400)) (Word 6 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f300)) (Var (V_TEMP 0x15f500))) $;
	Move (V_TEMP 0x15f900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xff7f 16)) $;
	Move (V_TEMP 0x15f600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 63 128)) $;
	Move (V_TEMP 0x15f700) (Extract 7 0 (Var (V_TEMP 0x15f600))) $;
	Move (V_TEMP 0x15f800) (BinOp OP_AND (Var (V_TEMP 0x15f700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15fa00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f800))) $;
	Move (V_TEMP 0x15fb00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15fa00)) (Word 7 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f900)) (Var (V_TEMP 0x15fb00))) $;
	Move (V_TEMP 0x15ff00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfeff 16)) $;
	Move (V_TEMP 0x15fc00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 71 128)) $;
	Move (V_TEMP 0x15fd00) (Extract 7 0 (Var (V_TEMP 0x15fc00))) $;
	Move (V_TEMP 0x15fe00) (BinOp OP_AND (Var (V_TEMP 0x15fd00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160000) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15fe00))) $;
	Move (V_TEMP 0x160100) (BinOp OP_LSHIFT (Var (V_TEMP 0x160000)) (Word 8 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ff00)) (Var (V_TEMP 0x160100))) $;
	Move (V_TEMP 0x160500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfdff 16)) $;
	Move (V_TEMP 0x160200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 79 128)) $;
	Move (V_TEMP 0x160300) (Extract 7 0 (Var (V_TEMP 0x160200))) $;
	Move (V_TEMP 0x160400) (BinOp OP_AND (Var (V_TEMP 0x160300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160400))) $;
	Move (V_TEMP 0x160700) (BinOp OP_LSHIFT (Var (V_TEMP 0x160600)) (Word 9 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160500)) (Var (V_TEMP 0x160700))) $;
	Move (V_TEMP 0x160b00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfbff 16)) $;
	Move (V_TEMP 0x160800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 87 128)) $;
	Move (V_TEMP 0x160900) (Extract 7 0 (Var (V_TEMP 0x160800))) $;
	Move (V_TEMP 0x160a00) (BinOp OP_AND (Var (V_TEMP 0x160900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160c00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160a00))) $;
	Move (V_TEMP 0x160d00) (BinOp OP_LSHIFT (Var (V_TEMP 0x160c00)) (Word 10 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160b00)) (Var (V_TEMP 0x160d00))) $;
	Move (V_TEMP 0x161100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xf7ff 16)) $;
	Move (V_TEMP 0x160e00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 95 128)) $;
	Move (V_TEMP 0x160f00) (Extract 7 0 (Var (V_TEMP 0x160e00))) $;
	Move (V_TEMP 0x161000) (BinOp OP_AND (Var (V_TEMP 0x160f00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161000))) $;
	Move (V_TEMP 0x161300) (BinOp OP_LSHIFT (Var (V_TEMP 0x161200)) (Word 11 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161100)) (Var (V_TEMP 0x161300))) $;
	Move (V_TEMP 0x161700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xefff 16)) $;
	Move (V_TEMP 0x161400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 103 128)) $;
	Move (V_TEMP 0x161500) (Extract 7 0 (Var (V_TEMP 0x161400))) $;
	Move (V_TEMP 0x161600) (BinOp OP_AND (Var (V_TEMP 0x161500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161600))) $;
	Move (V_TEMP 0x161900) (BinOp OP_LSHIFT (Var (V_TEMP 0x161800)) (Word 12 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161700)) (Var (V_TEMP 0x161900))) $;
	Move (V_TEMP 0x161d00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xdfff 16)) $;
	Move (V_TEMP 0x161a00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 111 128)) $;
	Move (V_TEMP 0x161b00) (Extract 7 0 (Var (V_TEMP 0x161a00))) $;
	Move (V_TEMP 0x161c00) (BinOp OP_AND (Var (V_TEMP 0x161b00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161e00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161c00))) $;
	Move (V_TEMP 0x161f00) (BinOp OP_LSHIFT (Var (V_TEMP 0x161e00)) (Word 13 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161d00)) (Var (V_TEMP 0x161f00))) $;
	Move (V_TEMP 0x162300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xbfff 16)) $;
	Move (V_TEMP 0x162000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 119 128)) $;
	Move (V_TEMP 0x162100) (Extract 7 0 (Var (V_TEMP 0x162000))) $;
	Move (V_TEMP 0x162200) (BinOp OP_AND (Var (V_TEMP 0x162100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162200))) $;
	Move (V_TEMP 0x162500) (BinOp OP_LSHIFT (Var (V_TEMP 0x162400)) (Word 14 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162300)) (Var (V_TEMP 0x162500))) $;
	Move (V_TEMP 0x162900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0x7fff 16)) $;
	Move (V_TEMP 0x162600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 127 128)) $;
	Move (V_TEMP 0x162700) (Extract 7 0 (Var (V_TEMP 0x162600))) $;
	Move (V_TEMP 0x162800) (BinOp OP_AND (Var (V_TEMP 0x162700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162a00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162800))) $;
	Move (V_TEMP 0x162b00) (BinOp OP_LSHIFT (Var (V_TEMP 0x162a00)) (Word 15 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162900)) (Var (V_TEMP 0x162b00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x001c1886: TEST EAX,EAX *)
(*    1841286: TEST EAX,EAX *)
| 0x1c1886 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5b00) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5b00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c1888: JNZ 0x001c1a10 *)
(*    1841288: JNZ 0x001c1a10 *)
| 0x1c1888 => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x1c1a10 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c188e: MOVDQA XMM2,xmmword ptr [RDI + 0x10] *)
(*    1841294: MOVDQA XMM2,xmmword ptr [RDI + 0x10] *)
| 0x1c188e => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move R_YMM2 (Concat (Extract 255 128 (Var R_YMM2)) (Var (V_TEMP 0xd700)))
)

(* 0x001c1893: PCMPEQB XMM2,XMM1 *)
(*    1841299: PCMPEQB XMM2,XMM1 *)
| 0x1c1893 => Some (4,
	Move (V_TEMP 0x139500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM2)) (Extract 7 0 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 8 (Var R_YMM2)) (BinOp OP_TIMES (Var (V_TEMP 0x139500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x139700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM2)) (Extract 15 8 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 16 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x139900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM2)) (Extract 23 16 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 24 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x139b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM2)) (Extract 31 24 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 32 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x139d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM2)) (Extract 39 32 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 40 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x139f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM2)) (Extract 47 40 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 48 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13a100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM2)) (Extract 55 48 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 56 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13a300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM2)) (Extract 63 56 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 64 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13a500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM2)) (Extract 71 64 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 72 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13a700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM2)) (Extract 79 72 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 80 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13a900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM2)) (Extract 87 80 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 88 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13ab00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM2)) (Extract 95 88 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 96 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ab00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13ad00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM2)) (Extract 103 96 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 104 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ad00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13af00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM2)) (Extract 111 104 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 112 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13af00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13b100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM2)) (Extract 119 112 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 120 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13b300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM2)) (Extract 127 120 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 128 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM2))))
)

(* 0x001c1897: PMOVMSKB EAX,XMM2 *)
(*    1841303: PMOVMSKB EAX,XMM2 *)
| 0x1c1897 => Some (4,
	Move (V_TEMP 0x15cc00) (Word 0x0 16) $;
	Move (V_TEMP 0x15d000) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffe 16)) $;
	Move (V_TEMP 0x15cd00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 7 128)) $;
	Move (V_TEMP 0x15ce00) (Extract 7 0 (Var (V_TEMP 0x15cd00))) $;
	Move (V_TEMP 0x15cf00) (BinOp OP_AND (Var (V_TEMP 0x15ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d100) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15cf00))) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d000)) (Var (V_TEMP 0x15d100))) $;
	Move (V_TEMP 0x15d500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffd 16)) $;
	Move (V_TEMP 0x15d200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 15 128)) $;
	Move (V_TEMP 0x15d300) (Extract 7 0 (Var (V_TEMP 0x15d200))) $;
	Move (V_TEMP 0x15d400) (BinOp OP_AND (Var (V_TEMP 0x15d300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15d400))) $;
	Move (V_TEMP 0x15d700) (BinOp OP_LSHIFT (Var (V_TEMP 0x15d600)) (Word 1 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d500)) (Var (V_TEMP 0x15d700))) $;
	Move (V_TEMP 0x15db00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffb 16)) $;
	Move (V_TEMP 0x15d800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 23 128)) $;
	Move (V_TEMP 0x15d900) (Extract 7 0 (Var (V_TEMP 0x15d800))) $;
	Move (V_TEMP 0x15da00) (BinOp OP_AND (Var (V_TEMP 0x15d900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15dc00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15da00))) $;
	Move (V_TEMP 0x15dd00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15dc00)) (Word 2 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15db00)) (Var (V_TEMP 0x15dd00))) $;
	Move (V_TEMP 0x15e100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfff7 16)) $;
	Move (V_TEMP 0x15de00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 31 128)) $;
	Move (V_TEMP 0x15df00) (Extract 7 0 (Var (V_TEMP 0x15de00))) $;
	Move (V_TEMP 0x15e000) (BinOp OP_AND (Var (V_TEMP 0x15df00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e000))) $;
	Move (V_TEMP 0x15e300) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e200)) (Word 3 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e100)) (Var (V_TEMP 0x15e300))) $;
	Move (V_TEMP 0x15e700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffef 16)) $;
	Move (V_TEMP 0x15e400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 39 128)) $;
	Move (V_TEMP 0x15e500) (Extract 7 0 (Var (V_TEMP 0x15e400))) $;
	Move (V_TEMP 0x15e600) (BinOp OP_AND (Var (V_TEMP 0x15e500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e600))) $;
	Move (V_TEMP 0x15e900) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e800)) (Word 4 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e700)) (Var (V_TEMP 0x15e900))) $;
	Move (V_TEMP 0x15ed00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffdf 16)) $;
	Move (V_TEMP 0x15ea00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 47 128)) $;
	Move (V_TEMP 0x15eb00) (Extract 7 0 (Var (V_TEMP 0x15ea00))) $;
	Move (V_TEMP 0x15ec00) (BinOp OP_AND (Var (V_TEMP 0x15eb00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15ee00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15ec00))) $;
	Move (V_TEMP 0x15ef00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15ee00)) (Word 5 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ed00)) (Var (V_TEMP 0x15ef00))) $;
	Move (V_TEMP 0x15f300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffbf 16)) $;
	Move (V_TEMP 0x15f000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 55 128)) $;
	Move (V_TEMP 0x15f100) (Extract 7 0 (Var (V_TEMP 0x15f000))) $;
	Move (V_TEMP 0x15f200) (BinOp OP_AND (Var (V_TEMP 0x15f100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15f400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f200))) $;
	Move (V_TEMP 0x15f500) (BinOp OP_LSHIFT (Var (V_TEMP 0x15f400)) (Word 6 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f300)) (Var (V_TEMP 0x15f500))) $;
	Move (V_TEMP 0x15f900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xff7f 16)) $;
	Move (V_TEMP 0x15f600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 63 128)) $;
	Move (V_TEMP 0x15f700) (Extract 7 0 (Var (V_TEMP 0x15f600))) $;
	Move (V_TEMP 0x15f800) (BinOp OP_AND (Var (V_TEMP 0x15f700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15fa00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f800))) $;
	Move (V_TEMP 0x15fb00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15fa00)) (Word 7 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f900)) (Var (V_TEMP 0x15fb00))) $;
	Move (V_TEMP 0x15ff00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfeff 16)) $;
	Move (V_TEMP 0x15fc00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 71 128)) $;
	Move (V_TEMP 0x15fd00) (Extract 7 0 (Var (V_TEMP 0x15fc00))) $;
	Move (V_TEMP 0x15fe00) (BinOp OP_AND (Var (V_TEMP 0x15fd00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160000) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15fe00))) $;
	Move (V_TEMP 0x160100) (BinOp OP_LSHIFT (Var (V_TEMP 0x160000)) (Word 8 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ff00)) (Var (V_TEMP 0x160100))) $;
	Move (V_TEMP 0x160500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfdff 16)) $;
	Move (V_TEMP 0x160200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 79 128)) $;
	Move (V_TEMP 0x160300) (Extract 7 0 (Var (V_TEMP 0x160200))) $;
	Move (V_TEMP 0x160400) (BinOp OP_AND (Var (V_TEMP 0x160300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160400))) $;
	Move (V_TEMP 0x160700) (BinOp OP_LSHIFT (Var (V_TEMP 0x160600)) (Word 9 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160500)) (Var (V_TEMP 0x160700))) $;
	Move (V_TEMP 0x160b00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfbff 16)) $;
	Move (V_TEMP 0x160800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 87 128)) $;
	Move (V_TEMP 0x160900) (Extract 7 0 (Var (V_TEMP 0x160800))) $;
	Move (V_TEMP 0x160a00) (BinOp OP_AND (Var (V_TEMP 0x160900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160c00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160a00))) $;
	Move (V_TEMP 0x160d00) (BinOp OP_LSHIFT (Var (V_TEMP 0x160c00)) (Word 10 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160b00)) (Var (V_TEMP 0x160d00))) $;
	Move (V_TEMP 0x161100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xf7ff 16)) $;
	Move (V_TEMP 0x160e00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 95 128)) $;
	Move (V_TEMP 0x160f00) (Extract 7 0 (Var (V_TEMP 0x160e00))) $;
	Move (V_TEMP 0x161000) (BinOp OP_AND (Var (V_TEMP 0x160f00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161000))) $;
	Move (V_TEMP 0x161300) (BinOp OP_LSHIFT (Var (V_TEMP 0x161200)) (Word 11 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161100)) (Var (V_TEMP 0x161300))) $;
	Move (V_TEMP 0x161700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xefff 16)) $;
	Move (V_TEMP 0x161400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 103 128)) $;
	Move (V_TEMP 0x161500) (Extract 7 0 (Var (V_TEMP 0x161400))) $;
	Move (V_TEMP 0x161600) (BinOp OP_AND (Var (V_TEMP 0x161500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161600))) $;
	Move (V_TEMP 0x161900) (BinOp OP_LSHIFT (Var (V_TEMP 0x161800)) (Word 12 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161700)) (Var (V_TEMP 0x161900))) $;
	Move (V_TEMP 0x161d00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xdfff 16)) $;
	Move (V_TEMP 0x161a00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 111 128)) $;
	Move (V_TEMP 0x161b00) (Extract 7 0 (Var (V_TEMP 0x161a00))) $;
	Move (V_TEMP 0x161c00) (BinOp OP_AND (Var (V_TEMP 0x161b00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161e00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161c00))) $;
	Move (V_TEMP 0x161f00) (BinOp OP_LSHIFT (Var (V_TEMP 0x161e00)) (Word 13 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161d00)) (Var (V_TEMP 0x161f00))) $;
	Move (V_TEMP 0x162300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xbfff 16)) $;
	Move (V_TEMP 0x162000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 119 128)) $;
	Move (V_TEMP 0x162100) (Extract 7 0 (Var (V_TEMP 0x162000))) $;
	Move (V_TEMP 0x162200) (BinOp OP_AND (Var (V_TEMP 0x162100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162200))) $;
	Move (V_TEMP 0x162500) (BinOp OP_LSHIFT (Var (V_TEMP 0x162400)) (Word 14 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162300)) (Var (V_TEMP 0x162500))) $;
	Move (V_TEMP 0x162900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0x7fff 16)) $;
	Move (V_TEMP 0x162600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 127 128)) $;
	Move (V_TEMP 0x162700) (Extract 7 0 (Var (V_TEMP 0x162600))) $;
	Move (V_TEMP 0x162800) (BinOp OP_AND (Var (V_TEMP 0x162700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162a00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162800))) $;
	Move (V_TEMP 0x162b00) (BinOp OP_LSHIFT (Var (V_TEMP 0x162a00)) (Word 15 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162900)) (Var (V_TEMP 0x162b00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x001c189b: TEST EAX,EAX *)
(*    1841307: TEST EAX,EAX *)
| 0x1c189b => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5b00) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5b00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c189d: JNZ 0x001c1a20 *)
(*    1841309: JNZ 0x001c1a20 *)
| 0x1c189d => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x1c1a20 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c18a3: MOVDQA XMM3,xmmword ptr [RDI + 0x20] *)
(*    1841315: MOVDQA XMM3,xmmword ptr [RDI + 0x20] *)
| 0x1c18a3 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (Var (V_TEMP 0xd700)))
)

(* 0x001c18a8: PCMPEQB XMM3,XMM1 *)
(*    1841320: PCMPEQB XMM3,XMM1 *)
| 0x1c18a8 => Some (4,
	Move (V_TEMP 0x139500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM3)) (Extract 7 0 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 8 (Var R_YMM3)) (BinOp OP_TIMES (Var (V_TEMP 0x139500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x139700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM3)) (Extract 15 8 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 16 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x139900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM3)) (Extract 23 16 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 24 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x139b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM3)) (Extract 31 24 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 32 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x139d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM3)) (Extract 39 32 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 40 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x139f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM3)) (Extract 47 40 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 48 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13a100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM3)) (Extract 55 48 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 56 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13a300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM3)) (Extract 63 56 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 64 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13a500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM3)) (Extract 71 64 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 72 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13a700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM3)) (Extract 79 72 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 80 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13a900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM3)) (Extract 87 80 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 88 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13ab00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM3)) (Extract 95 88 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 96 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ab00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13ad00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM3)) (Extract 103 96 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 104 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ad00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13af00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM3)) (Extract 111 104 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 112 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13af00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13b100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM3)) (Extract 119 112 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 120 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13b300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM3)) (Extract 127 120 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM3))))
)

(* 0x001c18ac: PMOVMSKB EAX,XMM3 *)
(*    1841324: PMOVMSKB EAX,XMM3 *)
| 0x1c18ac => Some (4,
	Move (V_TEMP 0x15cc00) (Word 0x0 16) $;
	Move (V_TEMP 0x15d000) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffe 16)) $;
	Move (V_TEMP 0x15cd00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 7 128)) $;
	Move (V_TEMP 0x15ce00) (Extract 7 0 (Var (V_TEMP 0x15cd00))) $;
	Move (V_TEMP 0x15cf00) (BinOp OP_AND (Var (V_TEMP 0x15ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d100) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15cf00))) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d000)) (Var (V_TEMP 0x15d100))) $;
	Move (V_TEMP 0x15d500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffd 16)) $;
	Move (V_TEMP 0x15d200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 15 128)) $;
	Move (V_TEMP 0x15d300) (Extract 7 0 (Var (V_TEMP 0x15d200))) $;
	Move (V_TEMP 0x15d400) (BinOp OP_AND (Var (V_TEMP 0x15d300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15d400))) $;
	Move (V_TEMP 0x15d700) (BinOp OP_LSHIFT (Var (V_TEMP 0x15d600)) (Word 1 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d500)) (Var (V_TEMP 0x15d700))) $;
	Move (V_TEMP 0x15db00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffb 16)) $;
	Move (V_TEMP 0x15d800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 23 128)) $;
	Move (V_TEMP 0x15d900) (Extract 7 0 (Var (V_TEMP 0x15d800))) $;
	Move (V_TEMP 0x15da00) (BinOp OP_AND (Var (V_TEMP 0x15d900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15dc00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15da00))) $;
	Move (V_TEMP 0x15dd00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15dc00)) (Word 2 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15db00)) (Var (V_TEMP 0x15dd00))) $;
	Move (V_TEMP 0x15e100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfff7 16)) $;
	Move (V_TEMP 0x15de00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 31 128)) $;
	Move (V_TEMP 0x15df00) (Extract 7 0 (Var (V_TEMP 0x15de00))) $;
	Move (V_TEMP 0x15e000) (BinOp OP_AND (Var (V_TEMP 0x15df00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e000))) $;
	Move (V_TEMP 0x15e300) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e200)) (Word 3 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e100)) (Var (V_TEMP 0x15e300))) $;
	Move (V_TEMP 0x15e700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffef 16)) $;
	Move (V_TEMP 0x15e400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 39 128)) $;
	Move (V_TEMP 0x15e500) (Extract 7 0 (Var (V_TEMP 0x15e400))) $;
	Move (V_TEMP 0x15e600) (BinOp OP_AND (Var (V_TEMP 0x15e500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e600))) $;
	Move (V_TEMP 0x15e900) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e800)) (Word 4 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e700)) (Var (V_TEMP 0x15e900))) $;
	Move (V_TEMP 0x15ed00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffdf 16)) $;
	Move (V_TEMP 0x15ea00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 47 128)) $;
	Move (V_TEMP 0x15eb00) (Extract 7 0 (Var (V_TEMP 0x15ea00))) $;
	Move (V_TEMP 0x15ec00) (BinOp OP_AND (Var (V_TEMP 0x15eb00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15ee00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15ec00))) $;
	Move (V_TEMP 0x15ef00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15ee00)) (Word 5 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ed00)) (Var (V_TEMP 0x15ef00))) $;
	Move (V_TEMP 0x15f300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffbf 16)) $;
	Move (V_TEMP 0x15f000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 55 128)) $;
	Move (V_TEMP 0x15f100) (Extract 7 0 (Var (V_TEMP 0x15f000))) $;
	Move (V_TEMP 0x15f200) (BinOp OP_AND (Var (V_TEMP 0x15f100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15f400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f200))) $;
	Move (V_TEMP 0x15f500) (BinOp OP_LSHIFT (Var (V_TEMP 0x15f400)) (Word 6 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f300)) (Var (V_TEMP 0x15f500))) $;
	Move (V_TEMP 0x15f900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xff7f 16)) $;
	Move (V_TEMP 0x15f600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 63 128)) $;
	Move (V_TEMP 0x15f700) (Extract 7 0 (Var (V_TEMP 0x15f600))) $;
	Move (V_TEMP 0x15f800) (BinOp OP_AND (Var (V_TEMP 0x15f700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15fa00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f800))) $;
	Move (V_TEMP 0x15fb00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15fa00)) (Word 7 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f900)) (Var (V_TEMP 0x15fb00))) $;
	Move (V_TEMP 0x15ff00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfeff 16)) $;
	Move (V_TEMP 0x15fc00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 71 128)) $;
	Move (V_TEMP 0x15fd00) (Extract 7 0 (Var (V_TEMP 0x15fc00))) $;
	Move (V_TEMP 0x15fe00) (BinOp OP_AND (Var (V_TEMP 0x15fd00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160000) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15fe00))) $;
	Move (V_TEMP 0x160100) (BinOp OP_LSHIFT (Var (V_TEMP 0x160000)) (Word 8 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ff00)) (Var (V_TEMP 0x160100))) $;
	Move (V_TEMP 0x160500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfdff 16)) $;
	Move (V_TEMP 0x160200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 79 128)) $;
	Move (V_TEMP 0x160300) (Extract 7 0 (Var (V_TEMP 0x160200))) $;
	Move (V_TEMP 0x160400) (BinOp OP_AND (Var (V_TEMP 0x160300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160400))) $;
	Move (V_TEMP 0x160700) (BinOp OP_LSHIFT (Var (V_TEMP 0x160600)) (Word 9 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160500)) (Var (V_TEMP 0x160700))) $;
	Move (V_TEMP 0x160b00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfbff 16)) $;
	Move (V_TEMP 0x160800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 87 128)) $;
	Move (V_TEMP 0x160900) (Extract 7 0 (Var (V_TEMP 0x160800))) $;
	Move (V_TEMP 0x160a00) (BinOp OP_AND (Var (V_TEMP 0x160900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160c00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160a00))) $;
	Move (V_TEMP 0x160d00) (BinOp OP_LSHIFT (Var (V_TEMP 0x160c00)) (Word 10 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160b00)) (Var (V_TEMP 0x160d00))) $;
	Move (V_TEMP 0x161100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xf7ff 16)) $;
	Move (V_TEMP 0x160e00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 95 128)) $;
	Move (V_TEMP 0x160f00) (Extract 7 0 (Var (V_TEMP 0x160e00))) $;
	Move (V_TEMP 0x161000) (BinOp OP_AND (Var (V_TEMP 0x160f00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161000))) $;
	Move (V_TEMP 0x161300) (BinOp OP_LSHIFT (Var (V_TEMP 0x161200)) (Word 11 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161100)) (Var (V_TEMP 0x161300))) $;
	Move (V_TEMP 0x161700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xefff 16)) $;
	Move (V_TEMP 0x161400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 103 128)) $;
	Move (V_TEMP 0x161500) (Extract 7 0 (Var (V_TEMP 0x161400))) $;
	Move (V_TEMP 0x161600) (BinOp OP_AND (Var (V_TEMP 0x161500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161600))) $;
	Move (V_TEMP 0x161900) (BinOp OP_LSHIFT (Var (V_TEMP 0x161800)) (Word 12 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161700)) (Var (V_TEMP 0x161900))) $;
	Move (V_TEMP 0x161d00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xdfff 16)) $;
	Move (V_TEMP 0x161a00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 111 128)) $;
	Move (V_TEMP 0x161b00) (Extract 7 0 (Var (V_TEMP 0x161a00))) $;
	Move (V_TEMP 0x161c00) (BinOp OP_AND (Var (V_TEMP 0x161b00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161e00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161c00))) $;
	Move (V_TEMP 0x161f00) (BinOp OP_LSHIFT (Var (V_TEMP 0x161e00)) (Word 13 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161d00)) (Var (V_TEMP 0x161f00))) $;
	Move (V_TEMP 0x162300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xbfff 16)) $;
	Move (V_TEMP 0x162000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 119 128)) $;
	Move (V_TEMP 0x162100) (Extract 7 0 (Var (V_TEMP 0x162000))) $;
	Move (V_TEMP 0x162200) (BinOp OP_AND (Var (V_TEMP 0x162100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162200))) $;
	Move (V_TEMP 0x162500) (BinOp OP_LSHIFT (Var (V_TEMP 0x162400)) (Word 14 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162300)) (Var (V_TEMP 0x162500))) $;
	Move (V_TEMP 0x162900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0x7fff 16)) $;
	Move (V_TEMP 0x162600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 127 128)) $;
	Move (V_TEMP 0x162700) (Extract 7 0 (Var (V_TEMP 0x162600))) $;
	Move (V_TEMP 0x162800) (BinOp OP_AND (Var (V_TEMP 0x162700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162a00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162800))) $;
	Move (V_TEMP 0x162b00) (BinOp OP_LSHIFT (Var (V_TEMP 0x162a00)) (Word 15 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162900)) (Var (V_TEMP 0x162b00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x001c18b0: TEST EAX,EAX *)
(*    1841328: TEST EAX,EAX *)
| 0x1c18b0 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5b00) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5b00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c18b2: JNZ 0x001c1a30 *)
(*    1841330: JNZ 0x001c1a30 *)
| 0x1c18b2 => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x1c1a30 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c18b8: MOVDQA XMM3,xmmword ptr [RDI + 0x30] *)
(*    1841336: MOVDQA XMM3,xmmword ptr [RDI + 0x30] *)
| 0x1c18b8 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x30 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (Var (V_TEMP 0xd700)))
)

(* 0x001c18bd: PCMPEQB XMM3,XMM1 *)
(*    1841341: PCMPEQB XMM3,XMM1 *)
| 0x1c18bd => Some (4,
	Move (V_TEMP 0x139500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM3)) (Extract 7 0 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 8 (Var R_YMM3)) (BinOp OP_TIMES (Var (V_TEMP 0x139500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x139700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM3)) (Extract 15 8 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 16 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x139900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM3)) (Extract 23 16 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 24 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x139b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM3)) (Extract 31 24 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 32 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x139d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM3)) (Extract 39 32 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 40 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x139f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM3)) (Extract 47 40 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 48 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13a100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM3)) (Extract 55 48 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 56 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13a300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM3)) (Extract 63 56 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 64 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13a500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM3)) (Extract 71 64 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 72 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13a700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM3)) (Extract 79 72 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 80 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13a900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM3)) (Extract 87 80 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 88 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13ab00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM3)) (Extract 95 88 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 96 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ab00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13ad00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM3)) (Extract 103 96 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 104 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ad00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13af00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM3)) (Extract 111 104 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 112 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13af00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13b100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM3)) (Extract 119 112 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 120 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13b300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM3)) (Extract 127 120 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM3))))
)

(* 0x001c18c1: PMOVMSKB EAX,XMM3 *)
(*    1841345: PMOVMSKB EAX,XMM3 *)
| 0x1c18c1 => Some (4,
	Move (V_TEMP 0x15cc00) (Word 0x0 16) $;
	Move (V_TEMP 0x15d000) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffe 16)) $;
	Move (V_TEMP 0x15cd00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 7 128)) $;
	Move (V_TEMP 0x15ce00) (Extract 7 0 (Var (V_TEMP 0x15cd00))) $;
	Move (V_TEMP 0x15cf00) (BinOp OP_AND (Var (V_TEMP 0x15ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d100) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15cf00))) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d000)) (Var (V_TEMP 0x15d100))) $;
	Move (V_TEMP 0x15d500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffd 16)) $;
	Move (V_TEMP 0x15d200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 15 128)) $;
	Move (V_TEMP 0x15d300) (Extract 7 0 (Var (V_TEMP 0x15d200))) $;
	Move (V_TEMP 0x15d400) (BinOp OP_AND (Var (V_TEMP 0x15d300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15d400))) $;
	Move (V_TEMP 0x15d700) (BinOp OP_LSHIFT (Var (V_TEMP 0x15d600)) (Word 1 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d500)) (Var (V_TEMP 0x15d700))) $;
	Move (V_TEMP 0x15db00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffb 16)) $;
	Move (V_TEMP 0x15d800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 23 128)) $;
	Move (V_TEMP 0x15d900) (Extract 7 0 (Var (V_TEMP 0x15d800))) $;
	Move (V_TEMP 0x15da00) (BinOp OP_AND (Var (V_TEMP 0x15d900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15dc00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15da00))) $;
	Move (V_TEMP 0x15dd00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15dc00)) (Word 2 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15db00)) (Var (V_TEMP 0x15dd00))) $;
	Move (V_TEMP 0x15e100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfff7 16)) $;
	Move (V_TEMP 0x15de00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 31 128)) $;
	Move (V_TEMP 0x15df00) (Extract 7 0 (Var (V_TEMP 0x15de00))) $;
	Move (V_TEMP 0x15e000) (BinOp OP_AND (Var (V_TEMP 0x15df00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e000))) $;
	Move (V_TEMP 0x15e300) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e200)) (Word 3 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e100)) (Var (V_TEMP 0x15e300))) $;
	Move (V_TEMP 0x15e700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffef 16)) $;
	Move (V_TEMP 0x15e400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 39 128)) $;
	Move (V_TEMP 0x15e500) (Extract 7 0 (Var (V_TEMP 0x15e400))) $;
	Move (V_TEMP 0x15e600) (BinOp OP_AND (Var (V_TEMP 0x15e500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e600))) $;
	Move (V_TEMP 0x15e900) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e800)) (Word 4 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e700)) (Var (V_TEMP 0x15e900))) $;
	Move (V_TEMP 0x15ed00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffdf 16)) $;
	Move (V_TEMP 0x15ea00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 47 128)) $;
	Move (V_TEMP 0x15eb00) (Extract 7 0 (Var (V_TEMP 0x15ea00))) $;
	Move (V_TEMP 0x15ec00) (BinOp OP_AND (Var (V_TEMP 0x15eb00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15ee00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15ec00))) $;
	Move (V_TEMP 0x15ef00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15ee00)) (Word 5 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ed00)) (Var (V_TEMP 0x15ef00))) $;
	Move (V_TEMP 0x15f300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffbf 16)) $;
	Move (V_TEMP 0x15f000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 55 128)) $;
	Move (V_TEMP 0x15f100) (Extract 7 0 (Var (V_TEMP 0x15f000))) $;
	Move (V_TEMP 0x15f200) (BinOp OP_AND (Var (V_TEMP 0x15f100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15f400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f200))) $;
	Move (V_TEMP 0x15f500) (BinOp OP_LSHIFT (Var (V_TEMP 0x15f400)) (Word 6 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f300)) (Var (V_TEMP 0x15f500))) $;
	Move (V_TEMP 0x15f900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xff7f 16)) $;
	Move (V_TEMP 0x15f600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 63 128)) $;
	Move (V_TEMP 0x15f700) (Extract 7 0 (Var (V_TEMP 0x15f600))) $;
	Move (V_TEMP 0x15f800) (BinOp OP_AND (Var (V_TEMP 0x15f700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15fa00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f800))) $;
	Move (V_TEMP 0x15fb00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15fa00)) (Word 7 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f900)) (Var (V_TEMP 0x15fb00))) $;
	Move (V_TEMP 0x15ff00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfeff 16)) $;
	Move (V_TEMP 0x15fc00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 71 128)) $;
	Move (V_TEMP 0x15fd00) (Extract 7 0 (Var (V_TEMP 0x15fc00))) $;
	Move (V_TEMP 0x15fe00) (BinOp OP_AND (Var (V_TEMP 0x15fd00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160000) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15fe00))) $;
	Move (V_TEMP 0x160100) (BinOp OP_LSHIFT (Var (V_TEMP 0x160000)) (Word 8 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ff00)) (Var (V_TEMP 0x160100))) $;
	Move (V_TEMP 0x160500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfdff 16)) $;
	Move (V_TEMP 0x160200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 79 128)) $;
	Move (V_TEMP 0x160300) (Extract 7 0 (Var (V_TEMP 0x160200))) $;
	Move (V_TEMP 0x160400) (BinOp OP_AND (Var (V_TEMP 0x160300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160400))) $;
	Move (V_TEMP 0x160700) (BinOp OP_LSHIFT (Var (V_TEMP 0x160600)) (Word 9 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160500)) (Var (V_TEMP 0x160700))) $;
	Move (V_TEMP 0x160b00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfbff 16)) $;
	Move (V_TEMP 0x160800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 87 128)) $;
	Move (V_TEMP 0x160900) (Extract 7 0 (Var (V_TEMP 0x160800))) $;
	Move (V_TEMP 0x160a00) (BinOp OP_AND (Var (V_TEMP 0x160900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160c00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160a00))) $;
	Move (V_TEMP 0x160d00) (BinOp OP_LSHIFT (Var (V_TEMP 0x160c00)) (Word 10 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160b00)) (Var (V_TEMP 0x160d00))) $;
	Move (V_TEMP 0x161100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xf7ff 16)) $;
	Move (V_TEMP 0x160e00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 95 128)) $;
	Move (V_TEMP 0x160f00) (Extract 7 0 (Var (V_TEMP 0x160e00))) $;
	Move (V_TEMP 0x161000) (BinOp OP_AND (Var (V_TEMP 0x160f00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161000))) $;
	Move (V_TEMP 0x161300) (BinOp OP_LSHIFT (Var (V_TEMP 0x161200)) (Word 11 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161100)) (Var (V_TEMP 0x161300))) $;
	Move (V_TEMP 0x161700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xefff 16)) $;
	Move (V_TEMP 0x161400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 103 128)) $;
	Move (V_TEMP 0x161500) (Extract 7 0 (Var (V_TEMP 0x161400))) $;
	Move (V_TEMP 0x161600) (BinOp OP_AND (Var (V_TEMP 0x161500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161600))) $;
	Move (V_TEMP 0x161900) (BinOp OP_LSHIFT (Var (V_TEMP 0x161800)) (Word 12 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161700)) (Var (V_TEMP 0x161900))) $;
	Move (V_TEMP 0x161d00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xdfff 16)) $;
	Move (V_TEMP 0x161a00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 111 128)) $;
	Move (V_TEMP 0x161b00) (Extract 7 0 (Var (V_TEMP 0x161a00))) $;
	Move (V_TEMP 0x161c00) (BinOp OP_AND (Var (V_TEMP 0x161b00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161e00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161c00))) $;
	Move (V_TEMP 0x161f00) (BinOp OP_LSHIFT (Var (V_TEMP 0x161e00)) (Word 13 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161d00)) (Var (V_TEMP 0x161f00))) $;
	Move (V_TEMP 0x162300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xbfff 16)) $;
	Move (V_TEMP 0x162000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 119 128)) $;
	Move (V_TEMP 0x162100) (Extract 7 0 (Var (V_TEMP 0x162000))) $;
	Move (V_TEMP 0x162200) (BinOp OP_AND (Var (V_TEMP 0x162100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162200))) $;
	Move (V_TEMP 0x162500) (BinOp OP_LSHIFT (Var (V_TEMP 0x162400)) (Word 14 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162300)) (Var (V_TEMP 0x162500))) $;
	Move (V_TEMP 0x162900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0x7fff 16)) $;
	Move (V_TEMP 0x162600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 127 128)) $;
	Move (V_TEMP 0x162700) (Extract 7 0 (Var (V_TEMP 0x162600))) $;
	Move (V_TEMP 0x162800) (BinOp OP_AND (Var (V_TEMP 0x162700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162a00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162800))) $;
	Move (V_TEMP 0x162b00) (BinOp OP_LSHIFT (Var (V_TEMP 0x162a00)) (Word 15 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162900)) (Var (V_TEMP 0x162b00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x001c18c5: ADD RDI,0x40 *)
(*    1841349: ADD RDI,0x40 *)
| 0x1c18c5 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDI) (Word 0x40 64)) (Var R_RDI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDI) (Word 0x40 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x40 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_PLUS (Var R_RDI) (Word 0x40 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c18c9: TEST EAX,EAX *)
(*    1841353: TEST EAX,EAX *)
| 0x1c18c9 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5b00) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5b00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c18cb: JNZ 0x001c1a00 *)
(*    1841355: JNZ 0x001c1a00 *)
| 0x1c18cb => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x1c1a00 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c18d1: MOV RCX,RDI *)
(*    1841361: MOV RCX,RDI *)
| 0x1c18d1 => Some (3,
	Move R_RCX (Var R_RDI)
)

(* 0x001c18d4: AND RDI,-0x40 *)
(*    1841364: AND RDI,-0x40 *)
| 0x1c18d4 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RDI (BinOp OP_AND (Var R_RDI) (Word 0xffffffffffffffc0 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c18d8: AND ECX,0x3f *)
(*    1841368: AND ECX,0x3f *)
| 0x1c18d8 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0x3f 32))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c18db: ADD RDX,RCX *)
(*    1841371: ADD RDX,RCX *)
| 0x1c18db => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDX) (Var R_RCX)) (Var R_RDX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDX) (Var R_RCX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDX (BinOp OP_PLUS (Var R_RDX) (Var R_RCX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c18de: NOP *)
(*    1841374: NOP *)
| 0x1c18de => Some (2,
	Nop
)

(* 0x001c18e0: SUB RDX,0x40 *)
(*    1841376: SUB RDX,0x40 *)
| 0x1c18e0 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDX) (Word 0x40 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Word 0x40 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Word 0x40 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x40 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDX (BinOp OP_MINUS (Var R_RDX) (Word 0x40 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c18e4: JBE 0x001c1970 *)
(*    1841380: JBE 0x001c1970 *)
| 0x1c18e4 => Some (6,
	Move (V_TEMP 0x25100) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25100))) (
		Jmp (Word 0x1c1970 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c18ea: MOVDQA XMM0,xmmword ptr [RDI] *)
(*    1841386: MOVDQA XMM0,xmmword ptr [RDI] *)
| 0x1c18ea => Some (4,
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var R_RDI) LittleE 16) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Var (V_TEMP 0xd700)))
)

(* 0x001c18ee: MOVDQA XMM2,xmmword ptr [RDI + 0x10] *)
(*    1841390: MOVDQA XMM2,xmmword ptr [RDI + 0x10] *)
| 0x1c18ee => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move R_YMM2 (Concat (Extract 255 128 (Var R_YMM2)) (Var (V_TEMP 0xd700)))
)

(* 0x001c18f3: MOVDQA XMM3,xmmword ptr [RDI + 0x20] *)
(*    1841395: MOVDQA XMM3,xmmword ptr [RDI + 0x20] *)
| 0x1c18f3 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (Var (V_TEMP 0xd700)))
)

(* 0x001c18f8: MOVDQA XMM4,xmmword ptr [RDI + 0x30] *)
(*    1841400: MOVDQA XMM4,xmmword ptr [RDI + 0x30] *)
| 0x1c18f8 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x30 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move R_YMM4 (Concat (Extract 255 128 (Var R_YMM4)) (Var (V_TEMP 0xd700)))
)

(* 0x001c18fd: PCMPEQB XMM0,XMM1 *)
(*    1841405: PCMPEQB XMM0,XMM1 *)
| 0x1c18fd => Some (4,
	Move (V_TEMP 0x139500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 8 (Var R_YMM0)) (BinOp OP_TIMES (Var (V_TEMP 0x139500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x139700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 16 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 24 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 32 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 40 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 48 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 56 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 64 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 72 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 80 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 88 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13ab00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 96 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ab00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13ad00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 104 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ad00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13af00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 112 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13af00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13b100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 120 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13b300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM0))))
)

(* 0x001c1901: PCMPEQB XMM2,XMM1 *)
(*    1841409: PCMPEQB XMM2,XMM1 *)
| 0x1c1901 => Some (4,
	Move (V_TEMP 0x139500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM2)) (Extract 7 0 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 8 (Var R_YMM2)) (BinOp OP_TIMES (Var (V_TEMP 0x139500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x139700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM2)) (Extract 15 8 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 16 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x139900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM2)) (Extract 23 16 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 24 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x139b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM2)) (Extract 31 24 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 32 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x139d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM2)) (Extract 39 32 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 40 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x139f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM2)) (Extract 47 40 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 48 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13a100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM2)) (Extract 55 48 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 56 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13a300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM2)) (Extract 63 56 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 64 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13a500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM2)) (Extract 71 64 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 72 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13a700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM2)) (Extract 79 72 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 80 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13a900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM2)) (Extract 87 80 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 88 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13ab00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM2)) (Extract 95 88 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 96 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ab00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13ad00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM2)) (Extract 103 96 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 104 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ad00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13af00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM2)) (Extract 111 104 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 112 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13af00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13b100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM2)) (Extract 119 112 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 120 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13b300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM2)) (Extract 127 120 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 128 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM2))))
)

(* 0x001c1905: PCMPEQB XMM3,XMM1 *)
(*    1841413: PCMPEQB XMM3,XMM1 *)
| 0x1c1905 => Some (4,
	Move (V_TEMP 0x139500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM3)) (Extract 7 0 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 8 (Var R_YMM3)) (BinOp OP_TIMES (Var (V_TEMP 0x139500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x139700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM3)) (Extract 15 8 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 16 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x139900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM3)) (Extract 23 16 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 24 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x139b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM3)) (Extract 31 24 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 32 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x139d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM3)) (Extract 39 32 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 40 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x139f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM3)) (Extract 47 40 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 48 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13a100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM3)) (Extract 55 48 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 56 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13a300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM3)) (Extract 63 56 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 64 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13a500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM3)) (Extract 71 64 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 72 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13a700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM3)) (Extract 79 72 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 80 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13a900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM3)) (Extract 87 80 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 88 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13ab00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM3)) (Extract 95 88 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 96 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ab00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13ad00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM3)) (Extract 103 96 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 104 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ad00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13af00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM3)) (Extract 111 104 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 112 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13af00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13b100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM3)) (Extract 119 112 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 120 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13b300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM3)) (Extract 127 120 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM3))))
)

(* 0x001c1909: PCMPEQB XMM4,XMM1 *)
(*    1841417: PCMPEQB XMM4,XMM1 *)
| 0x1c1909 => Some (4,
	Move (V_TEMP 0x139500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM4)) (Extract 7 0 (Var R_YMM1)))) $;
	Move R_YMM4 (Concat (Extract 255 8 (Var R_YMM4)) (BinOp OP_TIMES (Var (V_TEMP 0x139500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x139700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM4)) (Extract 15 8 (Var R_YMM1)))) $;
	Move R_YMM4 (Concat (Extract 255 16 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x139900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM4)) (Extract 23 16 (Var R_YMM1)))) $;
	Move R_YMM4 (Concat (Extract 255 24 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x139b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM4)) (Extract 31 24 (Var R_YMM1)))) $;
	Move R_YMM4 (Concat (Extract 255 32 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x139d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM4)) (Extract 39 32 (Var R_YMM1)))) $;
	Move R_YMM4 (Concat (Extract 255 40 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x139f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM4)) (Extract 47 40 (Var R_YMM1)))) $;
	Move R_YMM4 (Concat (Extract 255 48 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x13a100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM4)) (Extract 55 48 (Var R_YMM1)))) $;
	Move R_YMM4 (Concat (Extract 255 56 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x13a300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM4)) (Extract 63 56 (Var R_YMM1)))) $;
	Move R_YMM4 (Concat (Extract 255 64 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x13a500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM4)) (Extract 71 64 (Var R_YMM1)))) $;
	Move R_YMM4 (Concat (Extract 255 72 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x13a700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM4)) (Extract 79 72 (Var R_YMM1)))) $;
	Move R_YMM4 (Concat (Extract 255 80 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x13a900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM4)) (Extract 87 80 (Var R_YMM1)))) $;
	Move R_YMM4 (Concat (Extract 255 88 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x13ab00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM4)) (Extract 95 88 (Var R_YMM1)))) $;
	Move R_YMM4 (Concat (Extract 255 96 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ab00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x13ad00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM4)) (Extract 103 96 (Var R_YMM1)))) $;
	Move R_YMM4 (Concat (Extract 255 104 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ad00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x13af00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM4)) (Extract 111 104 (Var R_YMM1)))) $;
	Move R_YMM4 (Concat (Extract 255 112 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13af00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x13b100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM4)) (Extract 119 112 (Var R_YMM1)))) $;
	Move R_YMM4 (Concat (Extract 255 120 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x13b300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM4)) (Extract 127 120 (Var R_YMM1)))) $;
	Move R_YMM4 (Concat (Extract 255 128 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM4))))
)

(* 0x001c190d: PMAXUB XMM3,XMM0 *)
(*    1841421: PMAXUB XMM3,XMM0 *)
| 0x1c190d => Some (4,
	Move (V_TEMP 0x156a00) (Extract 127 0 (Var R_YMM0)) $;
	Move (V_TEMP 0x156b00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 7 0 (Var R_YMM3)) (Extract 7 0 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x156b00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 7 0 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x156b00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 7 0 (Var R_YMM3))) $;
	Move R_YMM3 (Concat (Extract 255 8 (Var R_YMM3)) (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400)))) $;
	Move (V_TEMP 0x156c00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 15 8 (Var R_YMM3)) (Extract 15 8 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x156c00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 15 8 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x156c00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 15 8 (Var R_YMM3))) $;
	Move R_YMM3 (Concat (Extract 255 16 (Var R_YMM3)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 7 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x156d00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 23 16 (Var R_YMM3)) (Extract 23 16 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x156d00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 23 16 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x156d00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 23 16 (Var R_YMM3))) $;
	Move R_YMM3 (Concat (Extract 255 24 (Var R_YMM3)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 15 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x156e00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 24 (Var R_YMM3)) (Extract 31 24 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x156e00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 31 24 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x156e00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 31 24 (Var R_YMM3))) $;
	Move R_YMM3 (Concat (Extract 255 32 (Var R_YMM3)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 23 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x156f00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 39 32 (Var R_YMM3)) (Extract 39 32 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x156f00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 39 32 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x156f00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 39 32 (Var R_YMM3))) $;
	Move R_YMM3 (Concat (Extract 255 40 (Var R_YMM3)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 31 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x157000) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 47 40 (Var R_YMM3)) (Extract 47 40 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x157000)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 47 40 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x157000)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 47 40 (Var R_YMM3))) $;
	Move R_YMM3 (Concat (Extract 255 48 (Var R_YMM3)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 39 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x157100) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 55 48 (Var R_YMM3)) (Extract 55 48 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x157100)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 55 48 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x157100)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 55 48 (Var R_YMM3))) $;
	Move R_YMM3 (Concat (Extract 255 56 (Var R_YMM3)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 47 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x157200) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 63 56 (Var R_YMM3)) (Extract 63 56 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x157200)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 63 56 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x157200)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 63 56 (Var R_YMM3))) $;
	Move R_YMM3 (Concat (Extract 255 64 (Var R_YMM3)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 55 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x157300) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 71 64 (Var R_YMM3)) (Extract 71 64 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x157300)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 71 64 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x157300)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 71 64 (Var R_YMM3))) $;
	Move R_YMM3 (Concat (Extract 255 72 (Var R_YMM3)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 63 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x157400) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 79 72 (Var R_YMM3)) (Extract 79 72 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x157400)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 79 72 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x157400)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 79 72 (Var R_YMM3))) $;
	Move R_YMM3 (Concat (Extract 255 80 (Var R_YMM3)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 71 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x157500) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 87 80 (Var R_YMM3)) (Extract 87 80 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x157500)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 87 80 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x157500)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 87 80 (Var R_YMM3))) $;
	Move R_YMM3 (Concat (Extract 255 88 (Var R_YMM3)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 79 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x157600) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 95 88 (Var R_YMM3)) (Extract 95 88 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x157600)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 95 88 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x157600)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 95 88 (Var R_YMM3))) $;
	Move R_YMM3 (Concat (Extract 255 96 (Var R_YMM3)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 87 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x157700) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 103 96 (Var R_YMM3)) (Extract 103 96 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x157700)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 103 96 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x157700)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 103 96 (Var R_YMM3))) $;
	Move R_YMM3 (Concat (Extract 255 104 (Var R_YMM3)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 95 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x157800) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 111 104 (Var R_YMM3)) (Extract 111 104 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x157800)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 111 104 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x157800)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 111 104 (Var R_YMM3))) $;
	Move R_YMM3 (Concat (Extract 255 112 (Var R_YMM3)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 103 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x157900) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 119 112 (Var R_YMM3)) (Extract 119 112 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x157900)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 119 112 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x157900)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 119 112 (Var R_YMM3))) $;
	Move R_YMM3 (Concat (Extract 255 120 (Var R_YMM3)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 111 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x157a00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 127 120 (Var R_YMM3)) (Extract 127 120 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x157a00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 127 120 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x157a00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 127 120 (Var R_YMM3))) $;
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 119 0 (Var R_YMM3))))
)

(* 0x001c1911: PMAXUB XMM4,XMM2 *)
(*    1841425: PMAXUB XMM4,XMM2 *)
| 0x1c1911 => Some (4,
	Move (V_TEMP 0x156a00) (Extract 127 0 (Var R_YMM2)) $;
	Move (V_TEMP 0x156b00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 7 0 (Var R_YMM4)) (Extract 7 0 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x156b00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 7 0 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x156b00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 7 0 (Var R_YMM4))) $;
	Move R_YMM4 (Concat (Extract 255 8 (Var R_YMM4)) (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400)))) $;
	Move (V_TEMP 0x156c00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 15 8 (Var R_YMM4)) (Extract 15 8 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x156c00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 15 8 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x156c00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 15 8 (Var R_YMM4))) $;
	Move R_YMM4 (Concat (Extract 255 16 (Var R_YMM4)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 7 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x156d00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 23 16 (Var R_YMM4)) (Extract 23 16 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x156d00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 23 16 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x156d00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 23 16 (Var R_YMM4))) $;
	Move R_YMM4 (Concat (Extract 255 24 (Var R_YMM4)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 15 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x156e00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 24 (Var R_YMM4)) (Extract 31 24 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x156e00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 31 24 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x156e00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 31 24 (Var R_YMM4))) $;
	Move R_YMM4 (Concat (Extract 255 32 (Var R_YMM4)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 23 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x156f00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 39 32 (Var R_YMM4)) (Extract 39 32 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x156f00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 39 32 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x156f00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 39 32 (Var R_YMM4))) $;
	Move R_YMM4 (Concat (Extract 255 40 (Var R_YMM4)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 31 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x157000) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 47 40 (Var R_YMM4)) (Extract 47 40 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x157000)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 47 40 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x157000)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 47 40 (Var R_YMM4))) $;
	Move R_YMM4 (Concat (Extract 255 48 (Var R_YMM4)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 39 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x157100) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 55 48 (Var R_YMM4)) (Extract 55 48 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x157100)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 55 48 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x157100)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 55 48 (Var R_YMM4))) $;
	Move R_YMM4 (Concat (Extract 255 56 (Var R_YMM4)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 47 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x157200) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 63 56 (Var R_YMM4)) (Extract 63 56 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x157200)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 63 56 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x157200)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 63 56 (Var R_YMM4))) $;
	Move R_YMM4 (Concat (Extract 255 64 (Var R_YMM4)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 55 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x157300) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 71 64 (Var R_YMM4)) (Extract 71 64 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x157300)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 71 64 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x157300)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 71 64 (Var R_YMM4))) $;
	Move R_YMM4 (Concat (Extract 255 72 (Var R_YMM4)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 63 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x157400) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 79 72 (Var R_YMM4)) (Extract 79 72 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x157400)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 79 72 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x157400)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 79 72 (Var R_YMM4))) $;
	Move R_YMM4 (Concat (Extract 255 80 (Var R_YMM4)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 71 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x157500) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 87 80 (Var R_YMM4)) (Extract 87 80 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x157500)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 87 80 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x157500)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 87 80 (Var R_YMM4))) $;
	Move R_YMM4 (Concat (Extract 255 88 (Var R_YMM4)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 79 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x157600) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 95 88 (Var R_YMM4)) (Extract 95 88 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x157600)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 95 88 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x157600)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 95 88 (Var R_YMM4))) $;
	Move R_YMM4 (Concat (Extract 255 96 (Var R_YMM4)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 87 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x157700) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 103 96 (Var R_YMM4)) (Extract 103 96 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x157700)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 103 96 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x157700)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 103 96 (Var R_YMM4))) $;
	Move R_YMM4 (Concat (Extract 255 104 (Var R_YMM4)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 95 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x157800) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 111 104 (Var R_YMM4)) (Extract 111 104 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x157800)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 111 104 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x157800)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 111 104 (Var R_YMM4))) $;
	Move R_YMM4 (Concat (Extract 255 112 (Var R_YMM4)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 103 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x157900) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 119 112 (Var R_YMM4)) (Extract 119 112 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x157900)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 119 112 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x157900)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 119 112 (Var R_YMM4))) $;
	Move R_YMM4 (Concat (Extract 255 120 (Var R_YMM4)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 111 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x157a00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 127 120 (Var R_YMM4)) (Extract 127 120 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x157a00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 127 120 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x157a00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 127 120 (Var R_YMM4))) $;
	Move R_YMM4 (Concat (Extract 255 128 (Var R_YMM4)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 119 0 (Var R_YMM4))))
)

(* 0x001c1915: PMAXUB XMM4,XMM3 *)
(*    1841429: PMAXUB XMM4,XMM3 *)
| 0x1c1915 => Some (4,
	Move (V_TEMP 0x156a00) (Extract 127 0 (Var R_YMM3)) $;
	Move (V_TEMP 0x156b00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 7 0 (Var R_YMM4)) (Extract 7 0 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x156b00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 7 0 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x156b00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 7 0 (Var R_YMM4))) $;
	Move R_YMM4 (Concat (Extract 255 8 (Var R_YMM4)) (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400)))) $;
	Move (V_TEMP 0x156c00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 15 8 (Var R_YMM4)) (Extract 15 8 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x156c00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 15 8 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x156c00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 15 8 (Var R_YMM4))) $;
	Move R_YMM4 (Concat (Extract 255 16 (Var R_YMM4)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 7 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x156d00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 23 16 (Var R_YMM4)) (Extract 23 16 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x156d00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 23 16 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x156d00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 23 16 (Var R_YMM4))) $;
	Move R_YMM4 (Concat (Extract 255 24 (Var R_YMM4)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 15 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x156e00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 24 (Var R_YMM4)) (Extract 31 24 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x156e00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 31 24 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x156e00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 31 24 (Var R_YMM4))) $;
	Move R_YMM4 (Concat (Extract 255 32 (Var R_YMM4)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 23 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x156f00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 39 32 (Var R_YMM4)) (Extract 39 32 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x156f00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 39 32 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x156f00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 39 32 (Var R_YMM4))) $;
	Move R_YMM4 (Concat (Extract 255 40 (Var R_YMM4)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 31 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x157000) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 47 40 (Var R_YMM4)) (Extract 47 40 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x157000)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 47 40 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x157000)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 47 40 (Var R_YMM4))) $;
	Move R_YMM4 (Concat (Extract 255 48 (Var R_YMM4)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 39 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x157100) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 55 48 (Var R_YMM4)) (Extract 55 48 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x157100)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 55 48 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x157100)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 55 48 (Var R_YMM4))) $;
	Move R_YMM4 (Concat (Extract 255 56 (Var R_YMM4)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 47 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x157200) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 63 56 (Var R_YMM4)) (Extract 63 56 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x157200)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 63 56 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x157200)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 63 56 (Var R_YMM4))) $;
	Move R_YMM4 (Concat (Extract 255 64 (Var R_YMM4)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 55 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x157300) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 71 64 (Var R_YMM4)) (Extract 71 64 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x157300)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 71 64 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x157300)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 71 64 (Var R_YMM4))) $;
	Move R_YMM4 (Concat (Extract 255 72 (Var R_YMM4)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 63 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x157400) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 79 72 (Var R_YMM4)) (Extract 79 72 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x157400)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 79 72 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x157400)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 79 72 (Var R_YMM4))) $;
	Move R_YMM4 (Concat (Extract 255 80 (Var R_YMM4)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 71 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x157500) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 87 80 (Var R_YMM4)) (Extract 87 80 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x157500)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 87 80 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x157500)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 87 80 (Var R_YMM4))) $;
	Move R_YMM4 (Concat (Extract 255 88 (Var R_YMM4)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 79 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x157600) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 95 88 (Var R_YMM4)) (Extract 95 88 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x157600)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 95 88 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x157600)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 95 88 (Var R_YMM4))) $;
	Move R_YMM4 (Concat (Extract 255 96 (Var R_YMM4)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 87 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x157700) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 103 96 (Var R_YMM4)) (Extract 103 96 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x157700)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 103 96 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x157700)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 103 96 (Var R_YMM4))) $;
	Move R_YMM4 (Concat (Extract 255 104 (Var R_YMM4)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 95 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x157800) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 111 104 (Var R_YMM4)) (Extract 111 104 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x157800)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 111 104 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x157800)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 111 104 (Var R_YMM4))) $;
	Move R_YMM4 (Concat (Extract 255 112 (Var R_YMM4)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 103 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x157900) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 119 112 (Var R_YMM4)) (Extract 119 112 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x157900)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 119 112 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x157900)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 119 112 (Var R_YMM4))) $;
	Move R_YMM4 (Concat (Extract 255 120 (Var R_YMM4)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 111 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x157a00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 127 120 (Var R_YMM4)) (Extract 127 120 (Var (V_TEMP 0x156a00))))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x157a00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 127 120 (Var (V_TEMP 0x156a00)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x157a00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 127 120 (Var R_YMM4))) $;
	Move R_YMM4 (Concat (Extract 255 128 (Var R_YMM4)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 119 0 (Var R_YMM4))))
)

(* 0x001c1919: PMOVMSKB EAX,XMM4 *)
(*    1841433: PMOVMSKB EAX,XMM4 *)
| 0x1c1919 => Some (4,
	Move (V_TEMP 0x15cc00) (Word 0x0 16) $;
	Move (V_TEMP 0x15d000) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffe 16)) $;
	Move (V_TEMP 0x15cd00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM4)) (Word 7 128)) $;
	Move (V_TEMP 0x15ce00) (Extract 7 0 (Var (V_TEMP 0x15cd00))) $;
	Move (V_TEMP 0x15cf00) (BinOp OP_AND (Var (V_TEMP 0x15ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d100) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15cf00))) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d000)) (Var (V_TEMP 0x15d100))) $;
	Move (V_TEMP 0x15d500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffd 16)) $;
	Move (V_TEMP 0x15d200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM4)) (Word 15 128)) $;
	Move (V_TEMP 0x15d300) (Extract 7 0 (Var (V_TEMP 0x15d200))) $;
	Move (V_TEMP 0x15d400) (BinOp OP_AND (Var (V_TEMP 0x15d300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15d400))) $;
	Move (V_TEMP 0x15d700) (BinOp OP_LSHIFT (Var (V_TEMP 0x15d600)) (Word 1 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d500)) (Var (V_TEMP 0x15d700))) $;
	Move (V_TEMP 0x15db00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffb 16)) $;
	Move (V_TEMP 0x15d800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM4)) (Word 23 128)) $;
	Move (V_TEMP 0x15d900) (Extract 7 0 (Var (V_TEMP 0x15d800))) $;
	Move (V_TEMP 0x15da00) (BinOp OP_AND (Var (V_TEMP 0x15d900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15dc00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15da00))) $;
	Move (V_TEMP 0x15dd00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15dc00)) (Word 2 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15db00)) (Var (V_TEMP 0x15dd00))) $;
	Move (V_TEMP 0x15e100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfff7 16)) $;
	Move (V_TEMP 0x15de00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM4)) (Word 31 128)) $;
	Move (V_TEMP 0x15df00) (Extract 7 0 (Var (V_TEMP 0x15de00))) $;
	Move (V_TEMP 0x15e000) (BinOp OP_AND (Var (V_TEMP 0x15df00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e000))) $;
	Move (V_TEMP 0x15e300) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e200)) (Word 3 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e100)) (Var (V_TEMP 0x15e300))) $;
	Move (V_TEMP 0x15e700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffef 16)) $;
	Move (V_TEMP 0x15e400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM4)) (Word 39 128)) $;
	Move (V_TEMP 0x15e500) (Extract 7 0 (Var (V_TEMP 0x15e400))) $;
	Move (V_TEMP 0x15e600) (BinOp OP_AND (Var (V_TEMP 0x15e500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e600))) $;
	Move (V_TEMP 0x15e900) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e800)) (Word 4 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e700)) (Var (V_TEMP 0x15e900))) $;
	Move (V_TEMP 0x15ed00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffdf 16)) $;
	Move (V_TEMP 0x15ea00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM4)) (Word 47 128)) $;
	Move (V_TEMP 0x15eb00) (Extract 7 0 (Var (V_TEMP 0x15ea00))) $;
	Move (V_TEMP 0x15ec00) (BinOp OP_AND (Var (V_TEMP 0x15eb00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15ee00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15ec00))) $;
	Move (V_TEMP 0x15ef00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15ee00)) (Word 5 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ed00)) (Var (V_TEMP 0x15ef00))) $;
	Move (V_TEMP 0x15f300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffbf 16)) $;
	Move (V_TEMP 0x15f000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM4)) (Word 55 128)) $;
	Move (V_TEMP 0x15f100) (Extract 7 0 (Var (V_TEMP 0x15f000))) $;
	Move (V_TEMP 0x15f200) (BinOp OP_AND (Var (V_TEMP 0x15f100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15f400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f200))) $;
	Move (V_TEMP 0x15f500) (BinOp OP_LSHIFT (Var (V_TEMP 0x15f400)) (Word 6 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f300)) (Var (V_TEMP 0x15f500))) $;
	Move (V_TEMP 0x15f900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xff7f 16)) $;
	Move (V_TEMP 0x15f600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM4)) (Word 63 128)) $;
	Move (V_TEMP 0x15f700) (Extract 7 0 (Var (V_TEMP 0x15f600))) $;
	Move (V_TEMP 0x15f800) (BinOp OP_AND (Var (V_TEMP 0x15f700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15fa00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f800))) $;
	Move (V_TEMP 0x15fb00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15fa00)) (Word 7 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f900)) (Var (V_TEMP 0x15fb00))) $;
	Move (V_TEMP 0x15ff00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfeff 16)) $;
	Move (V_TEMP 0x15fc00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM4)) (Word 71 128)) $;
	Move (V_TEMP 0x15fd00) (Extract 7 0 (Var (V_TEMP 0x15fc00))) $;
	Move (V_TEMP 0x15fe00) (BinOp OP_AND (Var (V_TEMP 0x15fd00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160000) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15fe00))) $;
	Move (V_TEMP 0x160100) (BinOp OP_LSHIFT (Var (V_TEMP 0x160000)) (Word 8 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ff00)) (Var (V_TEMP 0x160100))) $;
	Move (V_TEMP 0x160500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfdff 16)) $;
	Move (V_TEMP 0x160200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM4)) (Word 79 128)) $;
	Move (V_TEMP 0x160300) (Extract 7 0 (Var (V_TEMP 0x160200))) $;
	Move (V_TEMP 0x160400) (BinOp OP_AND (Var (V_TEMP 0x160300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160400))) $;
	Move (V_TEMP 0x160700) (BinOp OP_LSHIFT (Var (V_TEMP 0x160600)) (Word 9 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160500)) (Var (V_TEMP 0x160700))) $;
	Move (V_TEMP 0x160b00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfbff 16)) $;
	Move (V_TEMP 0x160800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM4)) (Word 87 128)) $;
	Move (V_TEMP 0x160900) (Extract 7 0 (Var (V_TEMP 0x160800))) $;
	Move (V_TEMP 0x160a00) (BinOp OP_AND (Var (V_TEMP 0x160900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160c00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160a00))) $;
	Move (V_TEMP 0x160d00) (BinOp OP_LSHIFT (Var (V_TEMP 0x160c00)) (Word 10 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160b00)) (Var (V_TEMP 0x160d00))) $;
	Move (V_TEMP 0x161100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xf7ff 16)) $;
	Move (V_TEMP 0x160e00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM4)) (Word 95 128)) $;
	Move (V_TEMP 0x160f00) (Extract 7 0 (Var (V_TEMP 0x160e00))) $;
	Move (V_TEMP 0x161000) (BinOp OP_AND (Var (V_TEMP 0x160f00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161000))) $;
	Move (V_TEMP 0x161300) (BinOp OP_LSHIFT (Var (V_TEMP 0x161200)) (Word 11 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161100)) (Var (V_TEMP 0x161300))) $;
	Move (V_TEMP 0x161700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xefff 16)) $;
	Move (V_TEMP 0x161400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM4)) (Word 103 128)) $;
	Move (V_TEMP 0x161500) (Extract 7 0 (Var (V_TEMP 0x161400))) $;
	Move (V_TEMP 0x161600) (BinOp OP_AND (Var (V_TEMP 0x161500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161600))) $;
	Move (V_TEMP 0x161900) (BinOp OP_LSHIFT (Var (V_TEMP 0x161800)) (Word 12 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161700)) (Var (V_TEMP 0x161900))) $;
	Move (V_TEMP 0x161d00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xdfff 16)) $;
	Move (V_TEMP 0x161a00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM4)) (Word 111 128)) $;
	Move (V_TEMP 0x161b00) (Extract 7 0 (Var (V_TEMP 0x161a00))) $;
	Move (V_TEMP 0x161c00) (BinOp OP_AND (Var (V_TEMP 0x161b00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161e00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161c00))) $;
	Move (V_TEMP 0x161f00) (BinOp OP_LSHIFT (Var (V_TEMP 0x161e00)) (Word 13 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161d00)) (Var (V_TEMP 0x161f00))) $;
	Move (V_TEMP 0x162300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xbfff 16)) $;
	Move (V_TEMP 0x162000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM4)) (Word 119 128)) $;
	Move (V_TEMP 0x162100) (Extract 7 0 (Var (V_TEMP 0x162000))) $;
	Move (V_TEMP 0x162200) (BinOp OP_AND (Var (V_TEMP 0x162100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162200))) $;
	Move (V_TEMP 0x162500) (BinOp OP_LSHIFT (Var (V_TEMP 0x162400)) (Word 14 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162300)) (Var (V_TEMP 0x162500))) $;
	Move (V_TEMP 0x162900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0x7fff 16)) $;
	Move (V_TEMP 0x162600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM4)) (Word 127 128)) $;
	Move (V_TEMP 0x162700) (Extract 7 0 (Var (V_TEMP 0x162600))) $;
	Move (V_TEMP 0x162800) (BinOp OP_AND (Var (V_TEMP 0x162700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162a00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162800))) $;
	Move (V_TEMP 0x162b00) (BinOp OP_LSHIFT (Var (V_TEMP 0x162a00)) (Word 15 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162900)) (Var (V_TEMP 0x162b00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x001c191d: ADD RDI,0x40 *)
(*    1841437: ADD RDI,0x40 *)
| 0x1c191d => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDI) (Word 0x40 64)) (Var R_RDI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDI) (Word 0x40 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x40 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_PLUS (Var R_RDI) (Word 0x40 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c1921: TEST EAX,EAX *)
(*    1841441: TEST EAX,EAX *)
| 0x1c1921 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5b00) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5b00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c1923: JZ 0x001c18e0 *)
(*    1841443: JZ 0x001c18e0 *)
| 0x1c1923 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x1c18e0 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c1925: SUB RDI,0x40 *)
(*    1841445: SUB RDI,0x40 *)
| 0x1c1925 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDI) (Word 0x40 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDI) (Word 0x40 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDI) (Word 0x40 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x40 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_MINUS (Var R_RDI) (Word 0x40 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c1929: PMOVMSKB EAX,XMM0 *)
(*    1841449: PMOVMSKB EAX,XMM0 *)
| 0x1c1929 => Some (4,
	Move (V_TEMP 0x15cc00) (Word 0x0 16) $;
	Move (V_TEMP 0x15d000) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffe 16)) $;
	Move (V_TEMP 0x15cd00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 7 128)) $;
	Move (V_TEMP 0x15ce00) (Extract 7 0 (Var (V_TEMP 0x15cd00))) $;
	Move (V_TEMP 0x15cf00) (BinOp OP_AND (Var (V_TEMP 0x15ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d100) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15cf00))) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d000)) (Var (V_TEMP 0x15d100))) $;
	Move (V_TEMP 0x15d500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffd 16)) $;
	Move (V_TEMP 0x15d200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 15 128)) $;
	Move (V_TEMP 0x15d300) (Extract 7 0 (Var (V_TEMP 0x15d200))) $;
	Move (V_TEMP 0x15d400) (BinOp OP_AND (Var (V_TEMP 0x15d300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15d400))) $;
	Move (V_TEMP 0x15d700) (BinOp OP_LSHIFT (Var (V_TEMP 0x15d600)) (Word 1 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d500)) (Var (V_TEMP 0x15d700))) $;
	Move (V_TEMP 0x15db00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffb 16)) $;
	Move (V_TEMP 0x15d800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 23 128)) $;
	Move (V_TEMP 0x15d900) (Extract 7 0 (Var (V_TEMP 0x15d800))) $;
	Move (V_TEMP 0x15da00) (BinOp OP_AND (Var (V_TEMP 0x15d900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15dc00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15da00))) $;
	Move (V_TEMP 0x15dd00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15dc00)) (Word 2 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15db00)) (Var (V_TEMP 0x15dd00))) $;
	Move (V_TEMP 0x15e100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfff7 16)) $;
	Move (V_TEMP 0x15de00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 31 128)) $;
	Move (V_TEMP 0x15df00) (Extract 7 0 (Var (V_TEMP 0x15de00))) $;
	Move (V_TEMP 0x15e000) (BinOp OP_AND (Var (V_TEMP 0x15df00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e000))) $;
	Move (V_TEMP 0x15e300) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e200)) (Word 3 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e100)) (Var (V_TEMP 0x15e300))) $;
	Move (V_TEMP 0x15e700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffef 16)) $;
	Move (V_TEMP 0x15e400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 39 128)) $;
	Move (V_TEMP 0x15e500) (Extract 7 0 (Var (V_TEMP 0x15e400))) $;
	Move (V_TEMP 0x15e600) (BinOp OP_AND (Var (V_TEMP 0x15e500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e600))) $;
	Move (V_TEMP 0x15e900) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e800)) (Word 4 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e700)) (Var (V_TEMP 0x15e900))) $;
	Move (V_TEMP 0x15ed00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffdf 16)) $;
	Move (V_TEMP 0x15ea00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 47 128)) $;
	Move (V_TEMP 0x15eb00) (Extract 7 0 (Var (V_TEMP 0x15ea00))) $;
	Move (V_TEMP 0x15ec00) (BinOp OP_AND (Var (V_TEMP 0x15eb00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15ee00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15ec00))) $;
	Move (V_TEMP 0x15ef00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15ee00)) (Word 5 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ed00)) (Var (V_TEMP 0x15ef00))) $;
	Move (V_TEMP 0x15f300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffbf 16)) $;
	Move (V_TEMP 0x15f000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 55 128)) $;
	Move (V_TEMP 0x15f100) (Extract 7 0 (Var (V_TEMP 0x15f000))) $;
	Move (V_TEMP 0x15f200) (BinOp OP_AND (Var (V_TEMP 0x15f100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15f400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f200))) $;
	Move (V_TEMP 0x15f500) (BinOp OP_LSHIFT (Var (V_TEMP 0x15f400)) (Word 6 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f300)) (Var (V_TEMP 0x15f500))) $;
	Move (V_TEMP 0x15f900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xff7f 16)) $;
	Move (V_TEMP 0x15f600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 63 128)) $;
	Move (V_TEMP 0x15f700) (Extract 7 0 (Var (V_TEMP 0x15f600))) $;
	Move (V_TEMP 0x15f800) (BinOp OP_AND (Var (V_TEMP 0x15f700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15fa00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f800))) $;
	Move (V_TEMP 0x15fb00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15fa00)) (Word 7 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f900)) (Var (V_TEMP 0x15fb00))) $;
	Move (V_TEMP 0x15ff00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfeff 16)) $;
	Move (V_TEMP 0x15fc00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 71 128)) $;
	Move (V_TEMP 0x15fd00) (Extract 7 0 (Var (V_TEMP 0x15fc00))) $;
	Move (V_TEMP 0x15fe00) (BinOp OP_AND (Var (V_TEMP 0x15fd00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160000) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15fe00))) $;
	Move (V_TEMP 0x160100) (BinOp OP_LSHIFT (Var (V_TEMP 0x160000)) (Word 8 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ff00)) (Var (V_TEMP 0x160100))) $;
	Move (V_TEMP 0x160500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfdff 16)) $;
	Move (V_TEMP 0x160200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 79 128)) $;
	Move (V_TEMP 0x160300) (Extract 7 0 (Var (V_TEMP 0x160200))) $;
	Move (V_TEMP 0x160400) (BinOp OP_AND (Var (V_TEMP 0x160300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160400))) $;
	Move (V_TEMP 0x160700) (BinOp OP_LSHIFT (Var (V_TEMP 0x160600)) (Word 9 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160500)) (Var (V_TEMP 0x160700))) $;
	Move (V_TEMP 0x160b00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfbff 16)) $;
	Move (V_TEMP 0x160800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 87 128)) $;
	Move (V_TEMP 0x160900) (Extract 7 0 (Var (V_TEMP 0x160800))) $;
	Move (V_TEMP 0x160a00) (BinOp OP_AND (Var (V_TEMP 0x160900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160c00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160a00))) $;
	Move (V_TEMP 0x160d00) (BinOp OP_LSHIFT (Var (V_TEMP 0x160c00)) (Word 10 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160b00)) (Var (V_TEMP 0x160d00))) $;
	Move (V_TEMP 0x161100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xf7ff 16)) $;
	Move (V_TEMP 0x160e00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 95 128)) $;
	Move (V_TEMP 0x160f00) (Extract 7 0 (Var (V_TEMP 0x160e00))) $;
	Move (V_TEMP 0x161000) (BinOp OP_AND (Var (V_TEMP 0x160f00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161000))) $;
	Move (V_TEMP 0x161300) (BinOp OP_LSHIFT (Var (V_TEMP 0x161200)) (Word 11 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161100)) (Var (V_TEMP 0x161300))) $;
	Move (V_TEMP 0x161700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xefff 16)) $;
	Move (V_TEMP 0x161400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 103 128)) $;
	Move (V_TEMP 0x161500) (Extract 7 0 (Var (V_TEMP 0x161400))) $;
	Move (V_TEMP 0x161600) (BinOp OP_AND (Var (V_TEMP 0x161500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161600))) $;
	Move (V_TEMP 0x161900) (BinOp OP_LSHIFT (Var (V_TEMP 0x161800)) (Word 12 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161700)) (Var (V_TEMP 0x161900))) $;
	Move (V_TEMP 0x161d00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xdfff 16)) $;
	Move (V_TEMP 0x161a00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 111 128)) $;
	Move (V_TEMP 0x161b00) (Extract 7 0 (Var (V_TEMP 0x161a00))) $;
	Move (V_TEMP 0x161c00) (BinOp OP_AND (Var (V_TEMP 0x161b00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161e00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161c00))) $;
	Move (V_TEMP 0x161f00) (BinOp OP_LSHIFT (Var (V_TEMP 0x161e00)) (Word 13 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161d00)) (Var (V_TEMP 0x161f00))) $;
	Move (V_TEMP 0x162300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xbfff 16)) $;
	Move (V_TEMP 0x162000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 119 128)) $;
	Move (V_TEMP 0x162100) (Extract 7 0 (Var (V_TEMP 0x162000))) $;
	Move (V_TEMP 0x162200) (BinOp OP_AND (Var (V_TEMP 0x162100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162200))) $;
	Move (V_TEMP 0x162500) (BinOp OP_LSHIFT (Var (V_TEMP 0x162400)) (Word 14 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162300)) (Var (V_TEMP 0x162500))) $;
	Move (V_TEMP 0x162900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0x7fff 16)) $;
	Move (V_TEMP 0x162600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 127 128)) $;
	Move (V_TEMP 0x162700) (Extract 7 0 (Var (V_TEMP 0x162600))) $;
	Move (V_TEMP 0x162800) (BinOp OP_AND (Var (V_TEMP 0x162700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162a00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162800))) $;
	Move (V_TEMP 0x162b00) (BinOp OP_LSHIFT (Var (V_TEMP 0x162a00)) (Word 15 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162900)) (Var (V_TEMP 0x162b00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x001c192d: TEST EAX,EAX *)
(*    1841453: TEST EAX,EAX *)
| 0x1c192d => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5b00) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5b00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c192f: JNZ 0x001c1a10 *)
(*    1841455: JNZ 0x001c1a10 *)
| 0x1c192f => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x1c1a10 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c1935: PMOVMSKB EAX,XMM2 *)
(*    1841461: PMOVMSKB EAX,XMM2 *)
| 0x1c1935 => Some (4,
	Move (V_TEMP 0x15cc00) (Word 0x0 16) $;
	Move (V_TEMP 0x15d000) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffe 16)) $;
	Move (V_TEMP 0x15cd00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 7 128)) $;
	Move (V_TEMP 0x15ce00) (Extract 7 0 (Var (V_TEMP 0x15cd00))) $;
	Move (V_TEMP 0x15cf00) (BinOp OP_AND (Var (V_TEMP 0x15ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d100) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15cf00))) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d000)) (Var (V_TEMP 0x15d100))) $;
	Move (V_TEMP 0x15d500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffd 16)) $;
	Move (V_TEMP 0x15d200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 15 128)) $;
	Move (V_TEMP 0x15d300) (Extract 7 0 (Var (V_TEMP 0x15d200))) $;
	Move (V_TEMP 0x15d400) (BinOp OP_AND (Var (V_TEMP 0x15d300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15d400))) $;
	Move (V_TEMP 0x15d700) (BinOp OP_LSHIFT (Var (V_TEMP 0x15d600)) (Word 1 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d500)) (Var (V_TEMP 0x15d700))) $;
	Move (V_TEMP 0x15db00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffb 16)) $;
	Move (V_TEMP 0x15d800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 23 128)) $;
	Move (V_TEMP 0x15d900) (Extract 7 0 (Var (V_TEMP 0x15d800))) $;
	Move (V_TEMP 0x15da00) (BinOp OP_AND (Var (V_TEMP 0x15d900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15dc00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15da00))) $;
	Move (V_TEMP 0x15dd00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15dc00)) (Word 2 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15db00)) (Var (V_TEMP 0x15dd00))) $;
	Move (V_TEMP 0x15e100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfff7 16)) $;
	Move (V_TEMP 0x15de00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 31 128)) $;
	Move (V_TEMP 0x15df00) (Extract 7 0 (Var (V_TEMP 0x15de00))) $;
	Move (V_TEMP 0x15e000) (BinOp OP_AND (Var (V_TEMP 0x15df00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e000))) $;
	Move (V_TEMP 0x15e300) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e200)) (Word 3 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e100)) (Var (V_TEMP 0x15e300))) $;
	Move (V_TEMP 0x15e700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffef 16)) $;
	Move (V_TEMP 0x15e400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 39 128)) $;
	Move (V_TEMP 0x15e500) (Extract 7 0 (Var (V_TEMP 0x15e400))) $;
	Move (V_TEMP 0x15e600) (BinOp OP_AND (Var (V_TEMP 0x15e500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e600))) $;
	Move (V_TEMP 0x15e900) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e800)) (Word 4 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e700)) (Var (V_TEMP 0x15e900))) $;
	Move (V_TEMP 0x15ed00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffdf 16)) $;
	Move (V_TEMP 0x15ea00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 47 128)) $;
	Move (V_TEMP 0x15eb00) (Extract 7 0 (Var (V_TEMP 0x15ea00))) $;
	Move (V_TEMP 0x15ec00) (BinOp OP_AND (Var (V_TEMP 0x15eb00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15ee00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15ec00))) $;
	Move (V_TEMP 0x15ef00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15ee00)) (Word 5 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ed00)) (Var (V_TEMP 0x15ef00))) $;
	Move (V_TEMP 0x15f300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffbf 16)) $;
	Move (V_TEMP 0x15f000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 55 128)) $;
	Move (V_TEMP 0x15f100) (Extract 7 0 (Var (V_TEMP 0x15f000))) $;
	Move (V_TEMP 0x15f200) (BinOp OP_AND (Var (V_TEMP 0x15f100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15f400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f200))) $;
	Move (V_TEMP 0x15f500) (BinOp OP_LSHIFT (Var (V_TEMP 0x15f400)) (Word 6 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f300)) (Var (V_TEMP 0x15f500))) $;
	Move (V_TEMP 0x15f900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xff7f 16)) $;
	Move (V_TEMP 0x15f600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 63 128)) $;
	Move (V_TEMP 0x15f700) (Extract 7 0 (Var (V_TEMP 0x15f600))) $;
	Move (V_TEMP 0x15f800) (BinOp OP_AND (Var (V_TEMP 0x15f700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15fa00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f800))) $;
	Move (V_TEMP 0x15fb00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15fa00)) (Word 7 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f900)) (Var (V_TEMP 0x15fb00))) $;
	Move (V_TEMP 0x15ff00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfeff 16)) $;
	Move (V_TEMP 0x15fc00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 71 128)) $;
	Move (V_TEMP 0x15fd00) (Extract 7 0 (Var (V_TEMP 0x15fc00))) $;
	Move (V_TEMP 0x15fe00) (BinOp OP_AND (Var (V_TEMP 0x15fd00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160000) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15fe00))) $;
	Move (V_TEMP 0x160100) (BinOp OP_LSHIFT (Var (V_TEMP 0x160000)) (Word 8 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ff00)) (Var (V_TEMP 0x160100))) $;
	Move (V_TEMP 0x160500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfdff 16)) $;
	Move (V_TEMP 0x160200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 79 128)) $;
	Move (V_TEMP 0x160300) (Extract 7 0 (Var (V_TEMP 0x160200))) $;
	Move (V_TEMP 0x160400) (BinOp OP_AND (Var (V_TEMP 0x160300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160400))) $;
	Move (V_TEMP 0x160700) (BinOp OP_LSHIFT (Var (V_TEMP 0x160600)) (Word 9 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160500)) (Var (V_TEMP 0x160700))) $;
	Move (V_TEMP 0x160b00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfbff 16)) $;
	Move (V_TEMP 0x160800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 87 128)) $;
	Move (V_TEMP 0x160900) (Extract 7 0 (Var (V_TEMP 0x160800))) $;
	Move (V_TEMP 0x160a00) (BinOp OP_AND (Var (V_TEMP 0x160900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160c00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160a00))) $;
	Move (V_TEMP 0x160d00) (BinOp OP_LSHIFT (Var (V_TEMP 0x160c00)) (Word 10 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160b00)) (Var (V_TEMP 0x160d00))) $;
	Move (V_TEMP 0x161100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xf7ff 16)) $;
	Move (V_TEMP 0x160e00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 95 128)) $;
	Move (V_TEMP 0x160f00) (Extract 7 0 (Var (V_TEMP 0x160e00))) $;
	Move (V_TEMP 0x161000) (BinOp OP_AND (Var (V_TEMP 0x160f00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161000))) $;
	Move (V_TEMP 0x161300) (BinOp OP_LSHIFT (Var (V_TEMP 0x161200)) (Word 11 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161100)) (Var (V_TEMP 0x161300))) $;
	Move (V_TEMP 0x161700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xefff 16)) $;
	Move (V_TEMP 0x161400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 103 128)) $;
	Move (V_TEMP 0x161500) (Extract 7 0 (Var (V_TEMP 0x161400))) $;
	Move (V_TEMP 0x161600) (BinOp OP_AND (Var (V_TEMP 0x161500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161600))) $;
	Move (V_TEMP 0x161900) (BinOp OP_LSHIFT (Var (V_TEMP 0x161800)) (Word 12 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161700)) (Var (V_TEMP 0x161900))) $;
	Move (V_TEMP 0x161d00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xdfff 16)) $;
	Move (V_TEMP 0x161a00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 111 128)) $;
	Move (V_TEMP 0x161b00) (Extract 7 0 (Var (V_TEMP 0x161a00))) $;
	Move (V_TEMP 0x161c00) (BinOp OP_AND (Var (V_TEMP 0x161b00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161e00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161c00))) $;
	Move (V_TEMP 0x161f00) (BinOp OP_LSHIFT (Var (V_TEMP 0x161e00)) (Word 13 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161d00)) (Var (V_TEMP 0x161f00))) $;
	Move (V_TEMP 0x162300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xbfff 16)) $;
	Move (V_TEMP 0x162000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 119 128)) $;
	Move (V_TEMP 0x162100) (Extract 7 0 (Var (V_TEMP 0x162000))) $;
	Move (V_TEMP 0x162200) (BinOp OP_AND (Var (V_TEMP 0x162100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162200))) $;
	Move (V_TEMP 0x162500) (BinOp OP_LSHIFT (Var (V_TEMP 0x162400)) (Word 14 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162300)) (Var (V_TEMP 0x162500))) $;
	Move (V_TEMP 0x162900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0x7fff 16)) $;
	Move (V_TEMP 0x162600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 127 128)) $;
	Move (V_TEMP 0x162700) (Extract 7 0 (Var (V_TEMP 0x162600))) $;
	Move (V_TEMP 0x162800) (BinOp OP_AND (Var (V_TEMP 0x162700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162a00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162800))) $;
	Move (V_TEMP 0x162b00) (BinOp OP_LSHIFT (Var (V_TEMP 0x162a00)) (Word 15 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162900)) (Var (V_TEMP 0x162b00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x001c1939: TEST EAX,EAX *)
(*    1841465: TEST EAX,EAX *)
| 0x1c1939 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5b00) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5b00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c193b: JNZ 0x001c1a20 *)
(*    1841467: JNZ 0x001c1a20 *)
| 0x1c193b => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x1c1a20 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c1941: MOVDQA XMM3,xmmword ptr [RDI + 0x20] *)
(*    1841473: MOVDQA XMM3,xmmword ptr [RDI + 0x20] *)
| 0x1c1941 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (Var (V_TEMP 0xd700)))
)

(* 0x001c1946: PCMPEQB XMM3,XMM1 *)
(*    1841478: PCMPEQB XMM3,XMM1 *)
| 0x1c1946 => Some (4,
	Move (V_TEMP 0x139500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM3)) (Extract 7 0 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 8 (Var R_YMM3)) (BinOp OP_TIMES (Var (V_TEMP 0x139500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x139700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM3)) (Extract 15 8 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 16 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x139900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM3)) (Extract 23 16 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 24 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x139b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM3)) (Extract 31 24 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 32 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x139d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM3)) (Extract 39 32 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 40 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x139f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM3)) (Extract 47 40 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 48 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13a100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM3)) (Extract 55 48 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 56 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13a300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM3)) (Extract 63 56 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 64 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13a500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM3)) (Extract 71 64 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 72 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13a700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM3)) (Extract 79 72 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 80 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13a900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM3)) (Extract 87 80 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 88 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13ab00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM3)) (Extract 95 88 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 96 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ab00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13ad00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM3)) (Extract 103 96 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 104 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ad00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13af00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM3)) (Extract 111 104 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 112 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13af00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13b100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM3)) (Extract 119 112 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 120 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13b300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM3)) (Extract 127 120 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM3))))
)

(* 0x001c194a: PCMPEQB XMM1,xmmword ptr [RDI + 0x30] *)
(*    1841482: PCMPEQB XMM1,xmmword ptr [RDI + 0x30] *)
| 0x1c194a => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x30 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x137400) (Var (V_TEMP 0xd700)) $;
	Move (V_TEMP 0x137500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM1)) (Extract 7 0 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 8 (Var R_YMM1)) (BinOp OP_TIMES (Var (V_TEMP 0x137500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x137700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM1)) (Extract 15 8 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 16 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x137900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM1)) (Extract 23 16 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 24 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x137b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM1)) (Extract 31 24 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 32 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x137d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM1)) (Extract 39 32 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 40 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x137f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM1)) (Extract 47 40 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 48 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x138100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM1)) (Extract 55 48 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 56 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x138300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM1)) (Extract 63 56 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 64 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x138500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM1)) (Extract 71 64 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 72 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x138700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM1)) (Extract 79 72 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 80 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x138900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM1)) (Extract 87 80 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 88 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x138b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM1)) (Extract 95 88 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 96 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138b00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x138d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM1)) (Extract 103 96 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 104 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138d00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x138f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM1)) (Extract 111 104 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 112 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138f00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x139100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM1)) (Extract 119 112 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 120 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x139300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM1)) (Extract 127 120 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM1))))
)

(* 0x001c194f: PMOVMSKB EAX,XMM3 *)
(*    1841487: PMOVMSKB EAX,XMM3 *)
| 0x1c194f => Some (4,
	Move (V_TEMP 0x15cc00) (Word 0x0 16) $;
	Move (V_TEMP 0x15d000) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffe 16)) $;
	Move (V_TEMP 0x15cd00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 7 128)) $;
	Move (V_TEMP 0x15ce00) (Extract 7 0 (Var (V_TEMP 0x15cd00))) $;
	Move (V_TEMP 0x15cf00) (BinOp OP_AND (Var (V_TEMP 0x15ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d100) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15cf00))) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d000)) (Var (V_TEMP 0x15d100))) $;
	Move (V_TEMP 0x15d500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffd 16)) $;
	Move (V_TEMP 0x15d200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 15 128)) $;
	Move (V_TEMP 0x15d300) (Extract 7 0 (Var (V_TEMP 0x15d200))) $;
	Move (V_TEMP 0x15d400) (BinOp OP_AND (Var (V_TEMP 0x15d300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15d400))) $;
	Move (V_TEMP 0x15d700) (BinOp OP_LSHIFT (Var (V_TEMP 0x15d600)) (Word 1 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d500)) (Var (V_TEMP 0x15d700))) $;
	Move (V_TEMP 0x15db00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffb 16)) $;
	Move (V_TEMP 0x15d800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 23 128)) $;
	Move (V_TEMP 0x15d900) (Extract 7 0 (Var (V_TEMP 0x15d800))) $;
	Move (V_TEMP 0x15da00) (BinOp OP_AND (Var (V_TEMP 0x15d900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15dc00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15da00))) $;
	Move (V_TEMP 0x15dd00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15dc00)) (Word 2 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15db00)) (Var (V_TEMP 0x15dd00))) $;
	Move (V_TEMP 0x15e100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfff7 16)) $;
	Move (V_TEMP 0x15de00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 31 128)) $;
	Move (V_TEMP 0x15df00) (Extract 7 0 (Var (V_TEMP 0x15de00))) $;
	Move (V_TEMP 0x15e000) (BinOp OP_AND (Var (V_TEMP 0x15df00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e000))) $;
	Move (V_TEMP 0x15e300) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e200)) (Word 3 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e100)) (Var (V_TEMP 0x15e300))) $;
	Move (V_TEMP 0x15e700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffef 16)) $;
	Move (V_TEMP 0x15e400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 39 128)) $;
	Move (V_TEMP 0x15e500) (Extract 7 0 (Var (V_TEMP 0x15e400))) $;
	Move (V_TEMP 0x15e600) (BinOp OP_AND (Var (V_TEMP 0x15e500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e600))) $;
	Move (V_TEMP 0x15e900) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e800)) (Word 4 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e700)) (Var (V_TEMP 0x15e900))) $;
	Move (V_TEMP 0x15ed00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffdf 16)) $;
	Move (V_TEMP 0x15ea00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 47 128)) $;
	Move (V_TEMP 0x15eb00) (Extract 7 0 (Var (V_TEMP 0x15ea00))) $;
	Move (V_TEMP 0x15ec00) (BinOp OP_AND (Var (V_TEMP 0x15eb00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15ee00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15ec00))) $;
	Move (V_TEMP 0x15ef00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15ee00)) (Word 5 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ed00)) (Var (V_TEMP 0x15ef00))) $;
	Move (V_TEMP 0x15f300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffbf 16)) $;
	Move (V_TEMP 0x15f000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 55 128)) $;
	Move (V_TEMP 0x15f100) (Extract 7 0 (Var (V_TEMP 0x15f000))) $;
	Move (V_TEMP 0x15f200) (BinOp OP_AND (Var (V_TEMP 0x15f100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15f400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f200))) $;
	Move (V_TEMP 0x15f500) (BinOp OP_LSHIFT (Var (V_TEMP 0x15f400)) (Word 6 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f300)) (Var (V_TEMP 0x15f500))) $;
	Move (V_TEMP 0x15f900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xff7f 16)) $;
	Move (V_TEMP 0x15f600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 63 128)) $;
	Move (V_TEMP 0x15f700) (Extract 7 0 (Var (V_TEMP 0x15f600))) $;
	Move (V_TEMP 0x15f800) (BinOp OP_AND (Var (V_TEMP 0x15f700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15fa00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f800))) $;
	Move (V_TEMP 0x15fb00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15fa00)) (Word 7 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f900)) (Var (V_TEMP 0x15fb00))) $;
	Move (V_TEMP 0x15ff00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfeff 16)) $;
	Move (V_TEMP 0x15fc00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 71 128)) $;
	Move (V_TEMP 0x15fd00) (Extract 7 0 (Var (V_TEMP 0x15fc00))) $;
	Move (V_TEMP 0x15fe00) (BinOp OP_AND (Var (V_TEMP 0x15fd00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160000) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15fe00))) $;
	Move (V_TEMP 0x160100) (BinOp OP_LSHIFT (Var (V_TEMP 0x160000)) (Word 8 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ff00)) (Var (V_TEMP 0x160100))) $;
	Move (V_TEMP 0x160500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfdff 16)) $;
	Move (V_TEMP 0x160200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 79 128)) $;
	Move (V_TEMP 0x160300) (Extract 7 0 (Var (V_TEMP 0x160200))) $;
	Move (V_TEMP 0x160400) (BinOp OP_AND (Var (V_TEMP 0x160300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160400))) $;
	Move (V_TEMP 0x160700) (BinOp OP_LSHIFT (Var (V_TEMP 0x160600)) (Word 9 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160500)) (Var (V_TEMP 0x160700))) $;
	Move (V_TEMP 0x160b00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfbff 16)) $;
	Move (V_TEMP 0x160800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 87 128)) $;
	Move (V_TEMP 0x160900) (Extract 7 0 (Var (V_TEMP 0x160800))) $;
	Move (V_TEMP 0x160a00) (BinOp OP_AND (Var (V_TEMP 0x160900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160c00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160a00))) $;
	Move (V_TEMP 0x160d00) (BinOp OP_LSHIFT (Var (V_TEMP 0x160c00)) (Word 10 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160b00)) (Var (V_TEMP 0x160d00))) $;
	Move (V_TEMP 0x161100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xf7ff 16)) $;
	Move (V_TEMP 0x160e00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 95 128)) $;
	Move (V_TEMP 0x160f00) (Extract 7 0 (Var (V_TEMP 0x160e00))) $;
	Move (V_TEMP 0x161000) (BinOp OP_AND (Var (V_TEMP 0x160f00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161000))) $;
	Move (V_TEMP 0x161300) (BinOp OP_LSHIFT (Var (V_TEMP 0x161200)) (Word 11 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161100)) (Var (V_TEMP 0x161300))) $;
	Move (V_TEMP 0x161700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xefff 16)) $;
	Move (V_TEMP 0x161400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 103 128)) $;
	Move (V_TEMP 0x161500) (Extract 7 0 (Var (V_TEMP 0x161400))) $;
	Move (V_TEMP 0x161600) (BinOp OP_AND (Var (V_TEMP 0x161500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161600))) $;
	Move (V_TEMP 0x161900) (BinOp OP_LSHIFT (Var (V_TEMP 0x161800)) (Word 12 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161700)) (Var (V_TEMP 0x161900))) $;
	Move (V_TEMP 0x161d00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xdfff 16)) $;
	Move (V_TEMP 0x161a00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 111 128)) $;
	Move (V_TEMP 0x161b00) (Extract 7 0 (Var (V_TEMP 0x161a00))) $;
	Move (V_TEMP 0x161c00) (BinOp OP_AND (Var (V_TEMP 0x161b00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161e00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161c00))) $;
	Move (V_TEMP 0x161f00) (BinOp OP_LSHIFT (Var (V_TEMP 0x161e00)) (Word 13 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161d00)) (Var (V_TEMP 0x161f00))) $;
	Move (V_TEMP 0x162300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xbfff 16)) $;
	Move (V_TEMP 0x162000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 119 128)) $;
	Move (V_TEMP 0x162100) (Extract 7 0 (Var (V_TEMP 0x162000))) $;
	Move (V_TEMP 0x162200) (BinOp OP_AND (Var (V_TEMP 0x162100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162200))) $;
	Move (V_TEMP 0x162500) (BinOp OP_LSHIFT (Var (V_TEMP 0x162400)) (Word 14 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162300)) (Var (V_TEMP 0x162500))) $;
	Move (V_TEMP 0x162900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0x7fff 16)) $;
	Move (V_TEMP 0x162600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 127 128)) $;
	Move (V_TEMP 0x162700) (Extract 7 0 (Var (V_TEMP 0x162600))) $;
	Move (V_TEMP 0x162800) (BinOp OP_AND (Var (V_TEMP 0x162700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162a00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162800))) $;
	Move (V_TEMP 0x162b00) (BinOp OP_LSHIFT (Var (V_TEMP 0x162a00)) (Word 15 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162900)) (Var (V_TEMP 0x162b00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x001c1953: TEST EAX,EAX *)
(*    1841491: TEST EAX,EAX *)
| 0x1c1953 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5b00) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5b00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c1955: JNZ 0x001c1a30 *)
(*    1841493: JNZ 0x001c1a30 *)
| 0x1c1955 => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x1c1a30 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c195b: PMOVMSKB EAX,XMM1 *)
(*    1841499: PMOVMSKB EAX,XMM1 *)
| 0x1c195b => Some (4,
	Move (V_TEMP 0x15cc00) (Word 0x0 16) $;
	Move (V_TEMP 0x15d000) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffe 16)) $;
	Move (V_TEMP 0x15cd00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 7 128)) $;
	Move (V_TEMP 0x15ce00) (Extract 7 0 (Var (V_TEMP 0x15cd00))) $;
	Move (V_TEMP 0x15cf00) (BinOp OP_AND (Var (V_TEMP 0x15ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d100) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15cf00))) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d000)) (Var (V_TEMP 0x15d100))) $;
	Move (V_TEMP 0x15d500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffd 16)) $;
	Move (V_TEMP 0x15d200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 15 128)) $;
	Move (V_TEMP 0x15d300) (Extract 7 0 (Var (V_TEMP 0x15d200))) $;
	Move (V_TEMP 0x15d400) (BinOp OP_AND (Var (V_TEMP 0x15d300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15d400))) $;
	Move (V_TEMP 0x15d700) (BinOp OP_LSHIFT (Var (V_TEMP 0x15d600)) (Word 1 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d500)) (Var (V_TEMP 0x15d700))) $;
	Move (V_TEMP 0x15db00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffb 16)) $;
	Move (V_TEMP 0x15d800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 23 128)) $;
	Move (V_TEMP 0x15d900) (Extract 7 0 (Var (V_TEMP 0x15d800))) $;
	Move (V_TEMP 0x15da00) (BinOp OP_AND (Var (V_TEMP 0x15d900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15dc00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15da00))) $;
	Move (V_TEMP 0x15dd00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15dc00)) (Word 2 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15db00)) (Var (V_TEMP 0x15dd00))) $;
	Move (V_TEMP 0x15e100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfff7 16)) $;
	Move (V_TEMP 0x15de00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 31 128)) $;
	Move (V_TEMP 0x15df00) (Extract 7 0 (Var (V_TEMP 0x15de00))) $;
	Move (V_TEMP 0x15e000) (BinOp OP_AND (Var (V_TEMP 0x15df00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e000))) $;
	Move (V_TEMP 0x15e300) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e200)) (Word 3 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e100)) (Var (V_TEMP 0x15e300))) $;
	Move (V_TEMP 0x15e700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffef 16)) $;
	Move (V_TEMP 0x15e400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 39 128)) $;
	Move (V_TEMP 0x15e500) (Extract 7 0 (Var (V_TEMP 0x15e400))) $;
	Move (V_TEMP 0x15e600) (BinOp OP_AND (Var (V_TEMP 0x15e500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e600))) $;
	Move (V_TEMP 0x15e900) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e800)) (Word 4 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e700)) (Var (V_TEMP 0x15e900))) $;
	Move (V_TEMP 0x15ed00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffdf 16)) $;
	Move (V_TEMP 0x15ea00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 47 128)) $;
	Move (V_TEMP 0x15eb00) (Extract 7 0 (Var (V_TEMP 0x15ea00))) $;
	Move (V_TEMP 0x15ec00) (BinOp OP_AND (Var (V_TEMP 0x15eb00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15ee00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15ec00))) $;
	Move (V_TEMP 0x15ef00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15ee00)) (Word 5 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ed00)) (Var (V_TEMP 0x15ef00))) $;
	Move (V_TEMP 0x15f300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffbf 16)) $;
	Move (V_TEMP 0x15f000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 55 128)) $;
	Move (V_TEMP 0x15f100) (Extract 7 0 (Var (V_TEMP 0x15f000))) $;
	Move (V_TEMP 0x15f200) (BinOp OP_AND (Var (V_TEMP 0x15f100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15f400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f200))) $;
	Move (V_TEMP 0x15f500) (BinOp OP_LSHIFT (Var (V_TEMP 0x15f400)) (Word 6 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f300)) (Var (V_TEMP 0x15f500))) $;
	Move (V_TEMP 0x15f900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xff7f 16)) $;
	Move (V_TEMP 0x15f600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 63 128)) $;
	Move (V_TEMP 0x15f700) (Extract 7 0 (Var (V_TEMP 0x15f600))) $;
	Move (V_TEMP 0x15f800) (BinOp OP_AND (Var (V_TEMP 0x15f700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15fa00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f800))) $;
	Move (V_TEMP 0x15fb00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15fa00)) (Word 7 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f900)) (Var (V_TEMP 0x15fb00))) $;
	Move (V_TEMP 0x15ff00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfeff 16)) $;
	Move (V_TEMP 0x15fc00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 71 128)) $;
	Move (V_TEMP 0x15fd00) (Extract 7 0 (Var (V_TEMP 0x15fc00))) $;
	Move (V_TEMP 0x15fe00) (BinOp OP_AND (Var (V_TEMP 0x15fd00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160000) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15fe00))) $;
	Move (V_TEMP 0x160100) (BinOp OP_LSHIFT (Var (V_TEMP 0x160000)) (Word 8 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ff00)) (Var (V_TEMP 0x160100))) $;
	Move (V_TEMP 0x160500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfdff 16)) $;
	Move (V_TEMP 0x160200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 79 128)) $;
	Move (V_TEMP 0x160300) (Extract 7 0 (Var (V_TEMP 0x160200))) $;
	Move (V_TEMP 0x160400) (BinOp OP_AND (Var (V_TEMP 0x160300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160400))) $;
	Move (V_TEMP 0x160700) (BinOp OP_LSHIFT (Var (V_TEMP 0x160600)) (Word 9 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160500)) (Var (V_TEMP 0x160700))) $;
	Move (V_TEMP 0x160b00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfbff 16)) $;
	Move (V_TEMP 0x160800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 87 128)) $;
	Move (V_TEMP 0x160900) (Extract 7 0 (Var (V_TEMP 0x160800))) $;
	Move (V_TEMP 0x160a00) (BinOp OP_AND (Var (V_TEMP 0x160900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160c00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160a00))) $;
	Move (V_TEMP 0x160d00) (BinOp OP_LSHIFT (Var (V_TEMP 0x160c00)) (Word 10 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160b00)) (Var (V_TEMP 0x160d00))) $;
	Move (V_TEMP 0x161100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xf7ff 16)) $;
	Move (V_TEMP 0x160e00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 95 128)) $;
	Move (V_TEMP 0x160f00) (Extract 7 0 (Var (V_TEMP 0x160e00))) $;
	Move (V_TEMP 0x161000) (BinOp OP_AND (Var (V_TEMP 0x160f00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161000))) $;
	Move (V_TEMP 0x161300) (BinOp OP_LSHIFT (Var (V_TEMP 0x161200)) (Word 11 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161100)) (Var (V_TEMP 0x161300))) $;
	Move (V_TEMP 0x161700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xefff 16)) $;
	Move (V_TEMP 0x161400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 103 128)) $;
	Move (V_TEMP 0x161500) (Extract 7 0 (Var (V_TEMP 0x161400))) $;
	Move (V_TEMP 0x161600) (BinOp OP_AND (Var (V_TEMP 0x161500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161600))) $;
	Move (V_TEMP 0x161900) (BinOp OP_LSHIFT (Var (V_TEMP 0x161800)) (Word 12 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161700)) (Var (V_TEMP 0x161900))) $;
	Move (V_TEMP 0x161d00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xdfff 16)) $;
	Move (V_TEMP 0x161a00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 111 128)) $;
	Move (V_TEMP 0x161b00) (Extract 7 0 (Var (V_TEMP 0x161a00))) $;
	Move (V_TEMP 0x161c00) (BinOp OP_AND (Var (V_TEMP 0x161b00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161e00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161c00))) $;
	Move (V_TEMP 0x161f00) (BinOp OP_LSHIFT (Var (V_TEMP 0x161e00)) (Word 13 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161d00)) (Var (V_TEMP 0x161f00))) $;
	Move (V_TEMP 0x162300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xbfff 16)) $;
	Move (V_TEMP 0x162000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 119 128)) $;
	Move (V_TEMP 0x162100) (Extract 7 0 (Var (V_TEMP 0x162000))) $;
	Move (V_TEMP 0x162200) (BinOp OP_AND (Var (V_TEMP 0x162100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162200))) $;
	Move (V_TEMP 0x162500) (BinOp OP_LSHIFT (Var (V_TEMP 0x162400)) (Word 14 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162300)) (Var (V_TEMP 0x162500))) $;
	Move (V_TEMP 0x162900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0x7fff 16)) $;
	Move (V_TEMP 0x162600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 127 128)) $;
	Move (V_TEMP 0x162700) (Extract 7 0 (Var (V_TEMP 0x162600))) $;
	Move (V_TEMP 0x162800) (BinOp OP_AND (Var (V_TEMP 0x162700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162a00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162800))) $;
	Move (V_TEMP 0x162b00) (BinOp OP_LSHIFT (Var (V_TEMP 0x162a00)) (Word 15 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162900)) (Var (V_TEMP 0x162b00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x001c195f: BSF EAX,EAX *)
(*    1841503: BSF EAX,EAX *)
| 0x1c195f => Some (3,
	Move (V_TEMP 0x68200) (Word 0x0 32) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x68400) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 0x1 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x68400))) (
		Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x68200))) $;
		Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
	) (* else *) (
		Rep (Word 33 32) (
				Move (V_TEMP 0x68200) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND ((BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Var (V_TEMP 0x68200)))) (Word 0x1 32))) (Word 0x0 32))))) (Var (V_TEMP 0x68200)) (BinOp OP_PLUS (Var (V_TEMP 0x68200)) (Word 0x1 32)))
			) $;
		Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x68200))) $;
		Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
	)
)

(* 0x001c1962: LEA RAX,[RDI + RAX*0x1 + 0x30] *)
(*    1841506: LEA RAX,[RDI + RAX*0x1 + 0x30] *)
| 0x1c1962 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x30 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move R_RAX (Var (V_TEMP 0xa100))
)

(* 0x001c1967: RET *)
(*    1841511: RET *)
| 0x1c1967 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001c1970: ADD EDX,0x20 *)
(*    1841520: ADD EDX,0x20 *)
| 0x1c1970 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_RDX)) (Word 0x20 32)) (Extract 31 0 (Var R_RDX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RDX)) (Word 0x20 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x20 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RDX)) (Word 0x20 32))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RDX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c1973: JLE 0x001c19d0 *)
(*    1841523: JLE 0x001c19d0 *)
| 0x1c1973 => Some (2,
	Move (V_TEMP 0x25d00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Cast CAST_UNSIGNED 8 (Var R_OF)) (Cast CAST_UNSIGNED 8 (Var R_SF)))) $;
	Move (V_TEMP 0x25f00) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Var (V_TEMP 0x25d00))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25f00))) (
		Jmp (Word 0x1c19d0 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c1975: MOVDQA XMM0,xmmword ptr [RDI] *)
(*    1841525: MOVDQA XMM0,xmmword ptr [RDI] *)
| 0x1c1975 => Some (4,
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var R_RDI) LittleE 16) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Var (V_TEMP 0xd700)))
)

(* 0x001c1979: PCMPEQB XMM0,XMM1 *)
(*    1841529: PCMPEQB XMM0,XMM1 *)
| 0x1c1979 => Some (4,
	Move (V_TEMP 0x139500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 8 (Var R_YMM0)) (BinOp OP_TIMES (Var (V_TEMP 0x139500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x139700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 16 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 24 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 32 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 40 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 48 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 56 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 64 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 72 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 80 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 88 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13ab00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 96 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ab00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13ad00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 104 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ad00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13af00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 112 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13af00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13b100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 120 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13b300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM0))))
)

(* 0x001c197d: PMOVMSKB EAX,XMM0 *)
(*    1841533: PMOVMSKB EAX,XMM0 *)
| 0x1c197d => Some (4,
	Move (V_TEMP 0x15cc00) (Word 0x0 16) $;
	Move (V_TEMP 0x15d000) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffe 16)) $;
	Move (V_TEMP 0x15cd00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 7 128)) $;
	Move (V_TEMP 0x15ce00) (Extract 7 0 (Var (V_TEMP 0x15cd00))) $;
	Move (V_TEMP 0x15cf00) (BinOp OP_AND (Var (V_TEMP 0x15ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d100) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15cf00))) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d000)) (Var (V_TEMP 0x15d100))) $;
	Move (V_TEMP 0x15d500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffd 16)) $;
	Move (V_TEMP 0x15d200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 15 128)) $;
	Move (V_TEMP 0x15d300) (Extract 7 0 (Var (V_TEMP 0x15d200))) $;
	Move (V_TEMP 0x15d400) (BinOp OP_AND (Var (V_TEMP 0x15d300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15d400))) $;
	Move (V_TEMP 0x15d700) (BinOp OP_LSHIFT (Var (V_TEMP 0x15d600)) (Word 1 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d500)) (Var (V_TEMP 0x15d700))) $;
	Move (V_TEMP 0x15db00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffb 16)) $;
	Move (V_TEMP 0x15d800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 23 128)) $;
	Move (V_TEMP 0x15d900) (Extract 7 0 (Var (V_TEMP 0x15d800))) $;
	Move (V_TEMP 0x15da00) (BinOp OP_AND (Var (V_TEMP 0x15d900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15dc00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15da00))) $;
	Move (V_TEMP 0x15dd00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15dc00)) (Word 2 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15db00)) (Var (V_TEMP 0x15dd00))) $;
	Move (V_TEMP 0x15e100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfff7 16)) $;
	Move (V_TEMP 0x15de00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 31 128)) $;
	Move (V_TEMP 0x15df00) (Extract 7 0 (Var (V_TEMP 0x15de00))) $;
	Move (V_TEMP 0x15e000) (BinOp OP_AND (Var (V_TEMP 0x15df00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e000))) $;
	Move (V_TEMP 0x15e300) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e200)) (Word 3 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e100)) (Var (V_TEMP 0x15e300))) $;
	Move (V_TEMP 0x15e700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffef 16)) $;
	Move (V_TEMP 0x15e400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 39 128)) $;
	Move (V_TEMP 0x15e500) (Extract 7 0 (Var (V_TEMP 0x15e400))) $;
	Move (V_TEMP 0x15e600) (BinOp OP_AND (Var (V_TEMP 0x15e500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e600))) $;
	Move (V_TEMP 0x15e900) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e800)) (Word 4 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e700)) (Var (V_TEMP 0x15e900))) $;
	Move (V_TEMP 0x15ed00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffdf 16)) $;
	Move (V_TEMP 0x15ea00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 47 128)) $;
	Move (V_TEMP 0x15eb00) (Extract 7 0 (Var (V_TEMP 0x15ea00))) $;
	Move (V_TEMP 0x15ec00) (BinOp OP_AND (Var (V_TEMP 0x15eb00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15ee00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15ec00))) $;
	Move (V_TEMP 0x15ef00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15ee00)) (Word 5 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ed00)) (Var (V_TEMP 0x15ef00))) $;
	Move (V_TEMP 0x15f300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffbf 16)) $;
	Move (V_TEMP 0x15f000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 55 128)) $;
	Move (V_TEMP 0x15f100) (Extract 7 0 (Var (V_TEMP 0x15f000))) $;
	Move (V_TEMP 0x15f200) (BinOp OP_AND (Var (V_TEMP 0x15f100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15f400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f200))) $;
	Move (V_TEMP 0x15f500) (BinOp OP_LSHIFT (Var (V_TEMP 0x15f400)) (Word 6 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f300)) (Var (V_TEMP 0x15f500))) $;
	Move (V_TEMP 0x15f900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xff7f 16)) $;
	Move (V_TEMP 0x15f600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 63 128)) $;
	Move (V_TEMP 0x15f700) (Extract 7 0 (Var (V_TEMP 0x15f600))) $;
	Move (V_TEMP 0x15f800) (BinOp OP_AND (Var (V_TEMP 0x15f700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15fa00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f800))) $;
	Move (V_TEMP 0x15fb00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15fa00)) (Word 7 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f900)) (Var (V_TEMP 0x15fb00))) $;
	Move (V_TEMP 0x15ff00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfeff 16)) $;
	Move (V_TEMP 0x15fc00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 71 128)) $;
	Move (V_TEMP 0x15fd00) (Extract 7 0 (Var (V_TEMP 0x15fc00))) $;
	Move (V_TEMP 0x15fe00) (BinOp OP_AND (Var (V_TEMP 0x15fd00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160000) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15fe00))) $;
	Move (V_TEMP 0x160100) (BinOp OP_LSHIFT (Var (V_TEMP 0x160000)) (Word 8 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ff00)) (Var (V_TEMP 0x160100))) $;
	Move (V_TEMP 0x160500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfdff 16)) $;
	Move (V_TEMP 0x160200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 79 128)) $;
	Move (V_TEMP 0x160300) (Extract 7 0 (Var (V_TEMP 0x160200))) $;
	Move (V_TEMP 0x160400) (BinOp OP_AND (Var (V_TEMP 0x160300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160400))) $;
	Move (V_TEMP 0x160700) (BinOp OP_LSHIFT (Var (V_TEMP 0x160600)) (Word 9 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160500)) (Var (V_TEMP 0x160700))) $;
	Move (V_TEMP 0x160b00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfbff 16)) $;
	Move (V_TEMP 0x160800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 87 128)) $;
	Move (V_TEMP 0x160900) (Extract 7 0 (Var (V_TEMP 0x160800))) $;
	Move (V_TEMP 0x160a00) (BinOp OP_AND (Var (V_TEMP 0x160900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160c00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160a00))) $;
	Move (V_TEMP 0x160d00) (BinOp OP_LSHIFT (Var (V_TEMP 0x160c00)) (Word 10 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160b00)) (Var (V_TEMP 0x160d00))) $;
	Move (V_TEMP 0x161100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xf7ff 16)) $;
	Move (V_TEMP 0x160e00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 95 128)) $;
	Move (V_TEMP 0x160f00) (Extract 7 0 (Var (V_TEMP 0x160e00))) $;
	Move (V_TEMP 0x161000) (BinOp OP_AND (Var (V_TEMP 0x160f00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161000))) $;
	Move (V_TEMP 0x161300) (BinOp OP_LSHIFT (Var (V_TEMP 0x161200)) (Word 11 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161100)) (Var (V_TEMP 0x161300))) $;
	Move (V_TEMP 0x161700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xefff 16)) $;
	Move (V_TEMP 0x161400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 103 128)) $;
	Move (V_TEMP 0x161500) (Extract 7 0 (Var (V_TEMP 0x161400))) $;
	Move (V_TEMP 0x161600) (BinOp OP_AND (Var (V_TEMP 0x161500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161600))) $;
	Move (V_TEMP 0x161900) (BinOp OP_LSHIFT (Var (V_TEMP 0x161800)) (Word 12 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161700)) (Var (V_TEMP 0x161900))) $;
	Move (V_TEMP 0x161d00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xdfff 16)) $;
	Move (V_TEMP 0x161a00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 111 128)) $;
	Move (V_TEMP 0x161b00) (Extract 7 0 (Var (V_TEMP 0x161a00))) $;
	Move (V_TEMP 0x161c00) (BinOp OP_AND (Var (V_TEMP 0x161b00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161e00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161c00))) $;
	Move (V_TEMP 0x161f00) (BinOp OP_LSHIFT (Var (V_TEMP 0x161e00)) (Word 13 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161d00)) (Var (V_TEMP 0x161f00))) $;
	Move (V_TEMP 0x162300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xbfff 16)) $;
	Move (V_TEMP 0x162000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 119 128)) $;
	Move (V_TEMP 0x162100) (Extract 7 0 (Var (V_TEMP 0x162000))) $;
	Move (V_TEMP 0x162200) (BinOp OP_AND (Var (V_TEMP 0x162100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162200))) $;
	Move (V_TEMP 0x162500) (BinOp OP_LSHIFT (Var (V_TEMP 0x162400)) (Word 14 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162300)) (Var (V_TEMP 0x162500))) $;
	Move (V_TEMP 0x162900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0x7fff 16)) $;
	Move (V_TEMP 0x162600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 127 128)) $;
	Move (V_TEMP 0x162700) (Extract 7 0 (Var (V_TEMP 0x162600))) $;
	Move (V_TEMP 0x162800) (BinOp OP_AND (Var (V_TEMP 0x162700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162a00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162800))) $;
	Move (V_TEMP 0x162b00) (BinOp OP_LSHIFT (Var (V_TEMP 0x162a00)) (Word 15 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162900)) (Var (V_TEMP 0x162b00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x001c1981: TEST EAX,EAX *)
(*    1841537: TEST EAX,EAX *)
| 0x1c1981 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5b00) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5b00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c1983: JNZ 0x001c1a10 *)
(*    1841539: JNZ 0x001c1a10 *)
| 0x1c1983 => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x1c1a10 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c1989: MOVDQA XMM2,xmmword ptr [RDI + 0x10] *)
(*    1841545: MOVDQA XMM2,xmmword ptr [RDI + 0x10] *)
| 0x1c1989 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move R_YMM2 (Concat (Extract 255 128 (Var R_YMM2)) (Var (V_TEMP 0xd700)))
)

(* 0x001c198e: PCMPEQB XMM2,XMM1 *)
(*    1841550: PCMPEQB XMM2,XMM1 *)
| 0x1c198e => Some (4,
	Move (V_TEMP 0x139500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM2)) (Extract 7 0 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 8 (Var R_YMM2)) (BinOp OP_TIMES (Var (V_TEMP 0x139500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x139700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM2)) (Extract 15 8 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 16 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x139900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM2)) (Extract 23 16 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 24 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x139b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM2)) (Extract 31 24 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 32 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x139d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM2)) (Extract 39 32 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 40 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x139f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM2)) (Extract 47 40 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 48 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13a100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM2)) (Extract 55 48 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 56 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13a300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM2)) (Extract 63 56 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 64 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13a500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM2)) (Extract 71 64 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 72 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13a700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM2)) (Extract 79 72 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 80 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13a900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM2)) (Extract 87 80 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 88 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13ab00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM2)) (Extract 95 88 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 96 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ab00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13ad00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM2)) (Extract 103 96 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 104 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ad00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13af00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM2)) (Extract 111 104 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 112 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13af00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13b100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM2)) (Extract 119 112 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 120 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x13b300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM2)) (Extract 127 120 (Var R_YMM1)))) $;
	Move R_YMM2 (Concat (Extract 255 128 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM2))))
)

(* 0x001c1992: PMOVMSKB EAX,XMM2 *)
(*    1841554: PMOVMSKB EAX,XMM2 *)
| 0x1c1992 => Some (4,
	Move (V_TEMP 0x15cc00) (Word 0x0 16) $;
	Move (V_TEMP 0x15d000) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffe 16)) $;
	Move (V_TEMP 0x15cd00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 7 128)) $;
	Move (V_TEMP 0x15ce00) (Extract 7 0 (Var (V_TEMP 0x15cd00))) $;
	Move (V_TEMP 0x15cf00) (BinOp OP_AND (Var (V_TEMP 0x15ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d100) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15cf00))) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d000)) (Var (V_TEMP 0x15d100))) $;
	Move (V_TEMP 0x15d500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffd 16)) $;
	Move (V_TEMP 0x15d200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 15 128)) $;
	Move (V_TEMP 0x15d300) (Extract 7 0 (Var (V_TEMP 0x15d200))) $;
	Move (V_TEMP 0x15d400) (BinOp OP_AND (Var (V_TEMP 0x15d300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15d400))) $;
	Move (V_TEMP 0x15d700) (BinOp OP_LSHIFT (Var (V_TEMP 0x15d600)) (Word 1 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d500)) (Var (V_TEMP 0x15d700))) $;
	Move (V_TEMP 0x15db00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffb 16)) $;
	Move (V_TEMP 0x15d800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 23 128)) $;
	Move (V_TEMP 0x15d900) (Extract 7 0 (Var (V_TEMP 0x15d800))) $;
	Move (V_TEMP 0x15da00) (BinOp OP_AND (Var (V_TEMP 0x15d900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15dc00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15da00))) $;
	Move (V_TEMP 0x15dd00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15dc00)) (Word 2 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15db00)) (Var (V_TEMP 0x15dd00))) $;
	Move (V_TEMP 0x15e100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfff7 16)) $;
	Move (V_TEMP 0x15de00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 31 128)) $;
	Move (V_TEMP 0x15df00) (Extract 7 0 (Var (V_TEMP 0x15de00))) $;
	Move (V_TEMP 0x15e000) (BinOp OP_AND (Var (V_TEMP 0x15df00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e000))) $;
	Move (V_TEMP 0x15e300) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e200)) (Word 3 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e100)) (Var (V_TEMP 0x15e300))) $;
	Move (V_TEMP 0x15e700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffef 16)) $;
	Move (V_TEMP 0x15e400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 39 128)) $;
	Move (V_TEMP 0x15e500) (Extract 7 0 (Var (V_TEMP 0x15e400))) $;
	Move (V_TEMP 0x15e600) (BinOp OP_AND (Var (V_TEMP 0x15e500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e600))) $;
	Move (V_TEMP 0x15e900) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e800)) (Word 4 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e700)) (Var (V_TEMP 0x15e900))) $;
	Move (V_TEMP 0x15ed00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffdf 16)) $;
	Move (V_TEMP 0x15ea00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 47 128)) $;
	Move (V_TEMP 0x15eb00) (Extract 7 0 (Var (V_TEMP 0x15ea00))) $;
	Move (V_TEMP 0x15ec00) (BinOp OP_AND (Var (V_TEMP 0x15eb00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15ee00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15ec00))) $;
	Move (V_TEMP 0x15ef00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15ee00)) (Word 5 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ed00)) (Var (V_TEMP 0x15ef00))) $;
	Move (V_TEMP 0x15f300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffbf 16)) $;
	Move (V_TEMP 0x15f000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 55 128)) $;
	Move (V_TEMP 0x15f100) (Extract 7 0 (Var (V_TEMP 0x15f000))) $;
	Move (V_TEMP 0x15f200) (BinOp OP_AND (Var (V_TEMP 0x15f100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15f400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f200))) $;
	Move (V_TEMP 0x15f500) (BinOp OP_LSHIFT (Var (V_TEMP 0x15f400)) (Word 6 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f300)) (Var (V_TEMP 0x15f500))) $;
	Move (V_TEMP 0x15f900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xff7f 16)) $;
	Move (V_TEMP 0x15f600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 63 128)) $;
	Move (V_TEMP 0x15f700) (Extract 7 0 (Var (V_TEMP 0x15f600))) $;
	Move (V_TEMP 0x15f800) (BinOp OP_AND (Var (V_TEMP 0x15f700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15fa00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f800))) $;
	Move (V_TEMP 0x15fb00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15fa00)) (Word 7 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f900)) (Var (V_TEMP 0x15fb00))) $;
	Move (V_TEMP 0x15ff00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfeff 16)) $;
	Move (V_TEMP 0x15fc00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 71 128)) $;
	Move (V_TEMP 0x15fd00) (Extract 7 0 (Var (V_TEMP 0x15fc00))) $;
	Move (V_TEMP 0x15fe00) (BinOp OP_AND (Var (V_TEMP 0x15fd00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160000) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15fe00))) $;
	Move (V_TEMP 0x160100) (BinOp OP_LSHIFT (Var (V_TEMP 0x160000)) (Word 8 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ff00)) (Var (V_TEMP 0x160100))) $;
	Move (V_TEMP 0x160500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfdff 16)) $;
	Move (V_TEMP 0x160200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 79 128)) $;
	Move (V_TEMP 0x160300) (Extract 7 0 (Var (V_TEMP 0x160200))) $;
	Move (V_TEMP 0x160400) (BinOp OP_AND (Var (V_TEMP 0x160300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160400))) $;
	Move (V_TEMP 0x160700) (BinOp OP_LSHIFT (Var (V_TEMP 0x160600)) (Word 9 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160500)) (Var (V_TEMP 0x160700))) $;
	Move (V_TEMP 0x160b00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfbff 16)) $;
	Move (V_TEMP 0x160800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 87 128)) $;
	Move (V_TEMP 0x160900) (Extract 7 0 (Var (V_TEMP 0x160800))) $;
	Move (V_TEMP 0x160a00) (BinOp OP_AND (Var (V_TEMP 0x160900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160c00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160a00))) $;
	Move (V_TEMP 0x160d00) (BinOp OP_LSHIFT (Var (V_TEMP 0x160c00)) (Word 10 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160b00)) (Var (V_TEMP 0x160d00))) $;
	Move (V_TEMP 0x161100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xf7ff 16)) $;
	Move (V_TEMP 0x160e00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 95 128)) $;
	Move (V_TEMP 0x160f00) (Extract 7 0 (Var (V_TEMP 0x160e00))) $;
	Move (V_TEMP 0x161000) (BinOp OP_AND (Var (V_TEMP 0x160f00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161000))) $;
	Move (V_TEMP 0x161300) (BinOp OP_LSHIFT (Var (V_TEMP 0x161200)) (Word 11 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161100)) (Var (V_TEMP 0x161300))) $;
	Move (V_TEMP 0x161700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xefff 16)) $;
	Move (V_TEMP 0x161400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 103 128)) $;
	Move (V_TEMP 0x161500) (Extract 7 0 (Var (V_TEMP 0x161400))) $;
	Move (V_TEMP 0x161600) (BinOp OP_AND (Var (V_TEMP 0x161500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161600))) $;
	Move (V_TEMP 0x161900) (BinOp OP_LSHIFT (Var (V_TEMP 0x161800)) (Word 12 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161700)) (Var (V_TEMP 0x161900))) $;
	Move (V_TEMP 0x161d00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xdfff 16)) $;
	Move (V_TEMP 0x161a00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 111 128)) $;
	Move (V_TEMP 0x161b00) (Extract 7 0 (Var (V_TEMP 0x161a00))) $;
	Move (V_TEMP 0x161c00) (BinOp OP_AND (Var (V_TEMP 0x161b00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161e00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161c00))) $;
	Move (V_TEMP 0x161f00) (BinOp OP_LSHIFT (Var (V_TEMP 0x161e00)) (Word 13 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161d00)) (Var (V_TEMP 0x161f00))) $;
	Move (V_TEMP 0x162300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xbfff 16)) $;
	Move (V_TEMP 0x162000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 119 128)) $;
	Move (V_TEMP 0x162100) (Extract 7 0 (Var (V_TEMP 0x162000))) $;
	Move (V_TEMP 0x162200) (BinOp OP_AND (Var (V_TEMP 0x162100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162200))) $;
	Move (V_TEMP 0x162500) (BinOp OP_LSHIFT (Var (V_TEMP 0x162400)) (Word 14 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162300)) (Var (V_TEMP 0x162500))) $;
	Move (V_TEMP 0x162900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0x7fff 16)) $;
	Move (V_TEMP 0x162600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 127 128)) $;
	Move (V_TEMP 0x162700) (Extract 7 0 (Var (V_TEMP 0x162600))) $;
	Move (V_TEMP 0x162800) (BinOp OP_AND (Var (V_TEMP 0x162700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162a00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162800))) $;
	Move (V_TEMP 0x162b00) (BinOp OP_LSHIFT (Var (V_TEMP 0x162a00)) (Word 15 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162900)) (Var (V_TEMP 0x162b00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x001c1996: TEST EAX,EAX *)
(*    1841558: TEST EAX,EAX *)
| 0x1c1996 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5b00) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5b00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c1998: JNZ 0x001c1a20 *)
(*    1841560: JNZ 0x001c1a20 *)
| 0x1c1998 => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x1c1a20 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c199e: MOVDQA XMM3,xmmword ptr [RDI + 0x20] *)
(*    1841566: MOVDQA XMM3,xmmword ptr [RDI + 0x20] *)
| 0x1c199e => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (Var (V_TEMP 0xd700)))
)

(* 0x001c19a3: PCMPEQB XMM3,XMM1 *)
(*    1841571: PCMPEQB XMM3,XMM1 *)
| 0x1c19a3 => Some (4,
	Move (V_TEMP 0x139500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM3)) (Extract 7 0 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 8 (Var R_YMM3)) (BinOp OP_TIMES (Var (V_TEMP 0x139500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x139700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM3)) (Extract 15 8 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 16 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x139900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM3)) (Extract 23 16 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 24 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x139b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM3)) (Extract 31 24 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 32 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x139d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM3)) (Extract 39 32 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 40 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x139f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM3)) (Extract 47 40 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 48 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13a100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM3)) (Extract 55 48 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 56 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13a300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM3)) (Extract 63 56 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 64 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13a500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM3)) (Extract 71 64 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 72 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13a700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM3)) (Extract 79 72 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 80 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13a900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM3)) (Extract 87 80 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 88 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13ab00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM3)) (Extract 95 88 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 96 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ab00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13ad00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM3)) (Extract 103 96 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 104 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ad00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13af00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM3)) (Extract 111 104 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 112 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13af00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13b100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM3)) (Extract 119 112 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 120 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x13b300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM3)) (Extract 127 120 (Var R_YMM1)))) $;
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM3))))
)

(* 0x001c19a7: PMOVMSKB EAX,XMM3 *)
(*    1841575: PMOVMSKB EAX,XMM3 *)
| 0x1c19a7 => Some (4,
	Move (V_TEMP 0x15cc00) (Word 0x0 16) $;
	Move (V_TEMP 0x15d000) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffe 16)) $;
	Move (V_TEMP 0x15cd00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 7 128)) $;
	Move (V_TEMP 0x15ce00) (Extract 7 0 (Var (V_TEMP 0x15cd00))) $;
	Move (V_TEMP 0x15cf00) (BinOp OP_AND (Var (V_TEMP 0x15ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d100) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15cf00))) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d000)) (Var (V_TEMP 0x15d100))) $;
	Move (V_TEMP 0x15d500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffd 16)) $;
	Move (V_TEMP 0x15d200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 15 128)) $;
	Move (V_TEMP 0x15d300) (Extract 7 0 (Var (V_TEMP 0x15d200))) $;
	Move (V_TEMP 0x15d400) (BinOp OP_AND (Var (V_TEMP 0x15d300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15d400))) $;
	Move (V_TEMP 0x15d700) (BinOp OP_LSHIFT (Var (V_TEMP 0x15d600)) (Word 1 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d500)) (Var (V_TEMP 0x15d700))) $;
	Move (V_TEMP 0x15db00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffb 16)) $;
	Move (V_TEMP 0x15d800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 23 128)) $;
	Move (V_TEMP 0x15d900) (Extract 7 0 (Var (V_TEMP 0x15d800))) $;
	Move (V_TEMP 0x15da00) (BinOp OP_AND (Var (V_TEMP 0x15d900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15dc00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15da00))) $;
	Move (V_TEMP 0x15dd00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15dc00)) (Word 2 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15db00)) (Var (V_TEMP 0x15dd00))) $;
	Move (V_TEMP 0x15e100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfff7 16)) $;
	Move (V_TEMP 0x15de00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 31 128)) $;
	Move (V_TEMP 0x15df00) (Extract 7 0 (Var (V_TEMP 0x15de00))) $;
	Move (V_TEMP 0x15e000) (BinOp OP_AND (Var (V_TEMP 0x15df00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e000))) $;
	Move (V_TEMP 0x15e300) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e200)) (Word 3 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e100)) (Var (V_TEMP 0x15e300))) $;
	Move (V_TEMP 0x15e700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffef 16)) $;
	Move (V_TEMP 0x15e400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 39 128)) $;
	Move (V_TEMP 0x15e500) (Extract 7 0 (Var (V_TEMP 0x15e400))) $;
	Move (V_TEMP 0x15e600) (BinOp OP_AND (Var (V_TEMP 0x15e500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e600))) $;
	Move (V_TEMP 0x15e900) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e800)) (Word 4 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e700)) (Var (V_TEMP 0x15e900))) $;
	Move (V_TEMP 0x15ed00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffdf 16)) $;
	Move (V_TEMP 0x15ea00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 47 128)) $;
	Move (V_TEMP 0x15eb00) (Extract 7 0 (Var (V_TEMP 0x15ea00))) $;
	Move (V_TEMP 0x15ec00) (BinOp OP_AND (Var (V_TEMP 0x15eb00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15ee00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15ec00))) $;
	Move (V_TEMP 0x15ef00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15ee00)) (Word 5 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ed00)) (Var (V_TEMP 0x15ef00))) $;
	Move (V_TEMP 0x15f300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffbf 16)) $;
	Move (V_TEMP 0x15f000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 55 128)) $;
	Move (V_TEMP 0x15f100) (Extract 7 0 (Var (V_TEMP 0x15f000))) $;
	Move (V_TEMP 0x15f200) (BinOp OP_AND (Var (V_TEMP 0x15f100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15f400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f200))) $;
	Move (V_TEMP 0x15f500) (BinOp OP_LSHIFT (Var (V_TEMP 0x15f400)) (Word 6 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f300)) (Var (V_TEMP 0x15f500))) $;
	Move (V_TEMP 0x15f900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xff7f 16)) $;
	Move (V_TEMP 0x15f600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 63 128)) $;
	Move (V_TEMP 0x15f700) (Extract 7 0 (Var (V_TEMP 0x15f600))) $;
	Move (V_TEMP 0x15f800) (BinOp OP_AND (Var (V_TEMP 0x15f700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15fa00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f800))) $;
	Move (V_TEMP 0x15fb00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15fa00)) (Word 7 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f900)) (Var (V_TEMP 0x15fb00))) $;
	Move (V_TEMP 0x15ff00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfeff 16)) $;
	Move (V_TEMP 0x15fc00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 71 128)) $;
	Move (V_TEMP 0x15fd00) (Extract 7 0 (Var (V_TEMP 0x15fc00))) $;
	Move (V_TEMP 0x15fe00) (BinOp OP_AND (Var (V_TEMP 0x15fd00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160000) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15fe00))) $;
	Move (V_TEMP 0x160100) (BinOp OP_LSHIFT (Var (V_TEMP 0x160000)) (Word 8 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ff00)) (Var (V_TEMP 0x160100))) $;
	Move (V_TEMP 0x160500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfdff 16)) $;
	Move (V_TEMP 0x160200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 79 128)) $;
	Move (V_TEMP 0x160300) (Extract 7 0 (Var (V_TEMP 0x160200))) $;
	Move (V_TEMP 0x160400) (BinOp OP_AND (Var (V_TEMP 0x160300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160400))) $;
	Move (V_TEMP 0x160700) (BinOp OP_LSHIFT (Var (V_TEMP 0x160600)) (Word 9 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160500)) (Var (V_TEMP 0x160700))) $;
	Move (V_TEMP 0x160b00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfbff 16)) $;
	Move (V_TEMP 0x160800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 87 128)) $;
	Move (V_TEMP 0x160900) (Extract 7 0 (Var (V_TEMP 0x160800))) $;
	Move (V_TEMP 0x160a00) (BinOp OP_AND (Var (V_TEMP 0x160900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160c00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160a00))) $;
	Move (V_TEMP 0x160d00) (BinOp OP_LSHIFT (Var (V_TEMP 0x160c00)) (Word 10 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160b00)) (Var (V_TEMP 0x160d00))) $;
	Move (V_TEMP 0x161100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xf7ff 16)) $;
	Move (V_TEMP 0x160e00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 95 128)) $;
	Move (V_TEMP 0x160f00) (Extract 7 0 (Var (V_TEMP 0x160e00))) $;
	Move (V_TEMP 0x161000) (BinOp OP_AND (Var (V_TEMP 0x160f00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161000))) $;
	Move (V_TEMP 0x161300) (BinOp OP_LSHIFT (Var (V_TEMP 0x161200)) (Word 11 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161100)) (Var (V_TEMP 0x161300))) $;
	Move (V_TEMP 0x161700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xefff 16)) $;
	Move (V_TEMP 0x161400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 103 128)) $;
	Move (V_TEMP 0x161500) (Extract 7 0 (Var (V_TEMP 0x161400))) $;
	Move (V_TEMP 0x161600) (BinOp OP_AND (Var (V_TEMP 0x161500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161600))) $;
	Move (V_TEMP 0x161900) (BinOp OP_LSHIFT (Var (V_TEMP 0x161800)) (Word 12 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161700)) (Var (V_TEMP 0x161900))) $;
	Move (V_TEMP 0x161d00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xdfff 16)) $;
	Move (V_TEMP 0x161a00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 111 128)) $;
	Move (V_TEMP 0x161b00) (Extract 7 0 (Var (V_TEMP 0x161a00))) $;
	Move (V_TEMP 0x161c00) (BinOp OP_AND (Var (V_TEMP 0x161b00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161e00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161c00))) $;
	Move (V_TEMP 0x161f00) (BinOp OP_LSHIFT (Var (V_TEMP 0x161e00)) (Word 13 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161d00)) (Var (V_TEMP 0x161f00))) $;
	Move (V_TEMP 0x162300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xbfff 16)) $;
	Move (V_TEMP 0x162000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 119 128)) $;
	Move (V_TEMP 0x162100) (Extract 7 0 (Var (V_TEMP 0x162000))) $;
	Move (V_TEMP 0x162200) (BinOp OP_AND (Var (V_TEMP 0x162100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162200))) $;
	Move (V_TEMP 0x162500) (BinOp OP_LSHIFT (Var (V_TEMP 0x162400)) (Word 14 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162300)) (Var (V_TEMP 0x162500))) $;
	Move (V_TEMP 0x162900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0x7fff 16)) $;
	Move (V_TEMP 0x162600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM3)) (Word 127 128)) $;
	Move (V_TEMP 0x162700) (Extract 7 0 (Var (V_TEMP 0x162600))) $;
	Move (V_TEMP 0x162800) (BinOp OP_AND (Var (V_TEMP 0x162700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162a00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162800))) $;
	Move (V_TEMP 0x162b00) (BinOp OP_LSHIFT (Var (V_TEMP 0x162a00)) (Word 15 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162900)) (Var (V_TEMP 0x162b00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x001c19ab: TEST EAX,EAX *)
(*    1841579: TEST EAX,EAX *)
| 0x1c19ab => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5b00) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5b00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c19ad: JNZ 0x001c1a60 *)
(*    1841581: JNZ 0x001c1a60 *)
| 0x1c19ad => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x1c1a60 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c19b3: SUB EDX,0x10 *)
(*    1841587: SUB EDX,0x10 *)
| 0x1c19b3 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RDX)) (Word 0x10 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RDX)) (Word 0x10 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RDX)) (Word 0x10 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x10 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RDX)) (Word 0x10 32))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RDX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c19b6: JLE 0x001c1a80 *)
(*    1841590: JLE 0x001c1a80 *)
| 0x1c19b6 => Some (6,
	Move (V_TEMP 0x25d00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Cast CAST_UNSIGNED 8 (Var R_OF)) (Cast CAST_UNSIGNED 8 (Var R_SF)))) $;
	Move (V_TEMP 0x25f00) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Var (V_TEMP 0x25d00))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25f00))) (
		Jmp (Word 0x1c1a80 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c19bc: PCMPEQB XMM1,xmmword ptr [RDI + 0x30] *)
(*    1841596: PCMPEQB XMM1,xmmword ptr [RDI + 0x30] *)
| 0x1c19bc => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x30 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x137400) (Var (V_TEMP 0xd700)) $;
	Move (V_TEMP 0x137500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM1)) (Extract 7 0 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 8 (Var R_YMM1)) (BinOp OP_TIMES (Var (V_TEMP 0x137500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x137700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM1)) (Extract 15 8 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 16 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x137900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM1)) (Extract 23 16 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 24 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x137b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM1)) (Extract 31 24 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 32 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x137d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM1)) (Extract 39 32 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 40 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x137f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM1)) (Extract 47 40 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 48 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x138100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM1)) (Extract 55 48 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 56 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x138300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM1)) (Extract 63 56 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 64 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x138500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM1)) (Extract 71 64 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 72 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x138700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM1)) (Extract 79 72 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 80 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x138900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM1)) (Extract 87 80 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 88 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x138b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM1)) (Extract 95 88 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 96 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138b00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x138d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM1)) (Extract 103 96 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 104 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138d00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x138f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM1)) (Extract 111 104 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 112 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138f00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x139100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM1)) (Extract 119 112 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 120 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x139300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM1)) (Extract 127 120 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM1))))
)

(* 0x001c19c1: PMOVMSKB EAX,XMM1 *)
(*    1841601: PMOVMSKB EAX,XMM1 *)
| 0x1c19c1 => Some (4,
	Move (V_TEMP 0x15cc00) (Word 0x0 16) $;
	Move (V_TEMP 0x15d000) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffe 16)) $;
	Move (V_TEMP 0x15cd00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 7 128)) $;
	Move (V_TEMP 0x15ce00) (Extract 7 0 (Var (V_TEMP 0x15cd00))) $;
	Move (V_TEMP 0x15cf00) (BinOp OP_AND (Var (V_TEMP 0x15ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d100) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15cf00))) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d000)) (Var (V_TEMP 0x15d100))) $;
	Move (V_TEMP 0x15d500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffd 16)) $;
	Move (V_TEMP 0x15d200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 15 128)) $;
	Move (V_TEMP 0x15d300) (Extract 7 0 (Var (V_TEMP 0x15d200))) $;
	Move (V_TEMP 0x15d400) (BinOp OP_AND (Var (V_TEMP 0x15d300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15d400))) $;
	Move (V_TEMP 0x15d700) (BinOp OP_LSHIFT (Var (V_TEMP 0x15d600)) (Word 1 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d500)) (Var (V_TEMP 0x15d700))) $;
	Move (V_TEMP 0x15db00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffb 16)) $;
	Move (V_TEMP 0x15d800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 23 128)) $;
	Move (V_TEMP 0x15d900) (Extract 7 0 (Var (V_TEMP 0x15d800))) $;
	Move (V_TEMP 0x15da00) (BinOp OP_AND (Var (V_TEMP 0x15d900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15dc00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15da00))) $;
	Move (V_TEMP 0x15dd00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15dc00)) (Word 2 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15db00)) (Var (V_TEMP 0x15dd00))) $;
	Move (V_TEMP 0x15e100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfff7 16)) $;
	Move (V_TEMP 0x15de00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 31 128)) $;
	Move (V_TEMP 0x15df00) (Extract 7 0 (Var (V_TEMP 0x15de00))) $;
	Move (V_TEMP 0x15e000) (BinOp OP_AND (Var (V_TEMP 0x15df00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e000))) $;
	Move (V_TEMP 0x15e300) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e200)) (Word 3 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e100)) (Var (V_TEMP 0x15e300))) $;
	Move (V_TEMP 0x15e700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffef 16)) $;
	Move (V_TEMP 0x15e400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 39 128)) $;
	Move (V_TEMP 0x15e500) (Extract 7 0 (Var (V_TEMP 0x15e400))) $;
	Move (V_TEMP 0x15e600) (BinOp OP_AND (Var (V_TEMP 0x15e500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e600))) $;
	Move (V_TEMP 0x15e900) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e800)) (Word 4 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e700)) (Var (V_TEMP 0x15e900))) $;
	Move (V_TEMP 0x15ed00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffdf 16)) $;
	Move (V_TEMP 0x15ea00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 47 128)) $;
	Move (V_TEMP 0x15eb00) (Extract 7 0 (Var (V_TEMP 0x15ea00))) $;
	Move (V_TEMP 0x15ec00) (BinOp OP_AND (Var (V_TEMP 0x15eb00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15ee00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15ec00))) $;
	Move (V_TEMP 0x15ef00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15ee00)) (Word 5 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ed00)) (Var (V_TEMP 0x15ef00))) $;
	Move (V_TEMP 0x15f300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffbf 16)) $;
	Move (V_TEMP 0x15f000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 55 128)) $;
	Move (V_TEMP 0x15f100) (Extract 7 0 (Var (V_TEMP 0x15f000))) $;
	Move (V_TEMP 0x15f200) (BinOp OP_AND (Var (V_TEMP 0x15f100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15f400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f200))) $;
	Move (V_TEMP 0x15f500) (BinOp OP_LSHIFT (Var (V_TEMP 0x15f400)) (Word 6 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f300)) (Var (V_TEMP 0x15f500))) $;
	Move (V_TEMP 0x15f900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xff7f 16)) $;
	Move (V_TEMP 0x15f600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 63 128)) $;
	Move (V_TEMP 0x15f700) (Extract 7 0 (Var (V_TEMP 0x15f600))) $;
	Move (V_TEMP 0x15f800) (BinOp OP_AND (Var (V_TEMP 0x15f700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15fa00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f800))) $;
	Move (V_TEMP 0x15fb00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15fa00)) (Word 7 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f900)) (Var (V_TEMP 0x15fb00))) $;
	Move (V_TEMP 0x15ff00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfeff 16)) $;
	Move (V_TEMP 0x15fc00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 71 128)) $;
	Move (V_TEMP 0x15fd00) (Extract 7 0 (Var (V_TEMP 0x15fc00))) $;
	Move (V_TEMP 0x15fe00) (BinOp OP_AND (Var (V_TEMP 0x15fd00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160000) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15fe00))) $;
	Move (V_TEMP 0x160100) (BinOp OP_LSHIFT (Var (V_TEMP 0x160000)) (Word 8 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ff00)) (Var (V_TEMP 0x160100))) $;
	Move (V_TEMP 0x160500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfdff 16)) $;
	Move (V_TEMP 0x160200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 79 128)) $;
	Move (V_TEMP 0x160300) (Extract 7 0 (Var (V_TEMP 0x160200))) $;
	Move (V_TEMP 0x160400) (BinOp OP_AND (Var (V_TEMP 0x160300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160400))) $;
	Move (V_TEMP 0x160700) (BinOp OP_LSHIFT (Var (V_TEMP 0x160600)) (Word 9 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160500)) (Var (V_TEMP 0x160700))) $;
	Move (V_TEMP 0x160b00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfbff 16)) $;
	Move (V_TEMP 0x160800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 87 128)) $;
	Move (V_TEMP 0x160900) (Extract 7 0 (Var (V_TEMP 0x160800))) $;
	Move (V_TEMP 0x160a00) (BinOp OP_AND (Var (V_TEMP 0x160900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160c00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160a00))) $;
	Move (V_TEMP 0x160d00) (BinOp OP_LSHIFT (Var (V_TEMP 0x160c00)) (Word 10 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160b00)) (Var (V_TEMP 0x160d00))) $;
	Move (V_TEMP 0x161100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xf7ff 16)) $;
	Move (V_TEMP 0x160e00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 95 128)) $;
	Move (V_TEMP 0x160f00) (Extract 7 0 (Var (V_TEMP 0x160e00))) $;
	Move (V_TEMP 0x161000) (BinOp OP_AND (Var (V_TEMP 0x160f00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161000))) $;
	Move (V_TEMP 0x161300) (BinOp OP_LSHIFT (Var (V_TEMP 0x161200)) (Word 11 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161100)) (Var (V_TEMP 0x161300))) $;
	Move (V_TEMP 0x161700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xefff 16)) $;
	Move (V_TEMP 0x161400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 103 128)) $;
	Move (V_TEMP 0x161500) (Extract 7 0 (Var (V_TEMP 0x161400))) $;
	Move (V_TEMP 0x161600) (BinOp OP_AND (Var (V_TEMP 0x161500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161600))) $;
	Move (V_TEMP 0x161900) (BinOp OP_LSHIFT (Var (V_TEMP 0x161800)) (Word 12 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161700)) (Var (V_TEMP 0x161900))) $;
	Move (V_TEMP 0x161d00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xdfff 16)) $;
	Move (V_TEMP 0x161a00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 111 128)) $;
	Move (V_TEMP 0x161b00) (Extract 7 0 (Var (V_TEMP 0x161a00))) $;
	Move (V_TEMP 0x161c00) (BinOp OP_AND (Var (V_TEMP 0x161b00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161e00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161c00))) $;
	Move (V_TEMP 0x161f00) (BinOp OP_LSHIFT (Var (V_TEMP 0x161e00)) (Word 13 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161d00)) (Var (V_TEMP 0x161f00))) $;
	Move (V_TEMP 0x162300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xbfff 16)) $;
	Move (V_TEMP 0x162000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 119 128)) $;
	Move (V_TEMP 0x162100) (Extract 7 0 (Var (V_TEMP 0x162000))) $;
	Move (V_TEMP 0x162200) (BinOp OP_AND (Var (V_TEMP 0x162100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162200))) $;
	Move (V_TEMP 0x162500) (BinOp OP_LSHIFT (Var (V_TEMP 0x162400)) (Word 14 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162300)) (Var (V_TEMP 0x162500))) $;
	Move (V_TEMP 0x162900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0x7fff 16)) $;
	Move (V_TEMP 0x162600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 127 128)) $;
	Move (V_TEMP 0x162700) (Extract 7 0 (Var (V_TEMP 0x162600))) $;
	Move (V_TEMP 0x162800) (BinOp OP_AND (Var (V_TEMP 0x162700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162a00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162800))) $;
	Move (V_TEMP 0x162b00) (BinOp OP_LSHIFT (Var (V_TEMP 0x162a00)) (Word 15 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162900)) (Var (V_TEMP 0x162b00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x001c19c5: TEST EAX,EAX *)
(*    1841605: TEST EAX,EAX *)
| 0x1c19c5 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5b00) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5b00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c19c7: JNZ 0x001c1a70 *)
(*    1841607: JNZ 0x001c1a70 *)
| 0x1c19c7 => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x1c1a70 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c19cd: XOR EAX,EAX *)
(*    1841613: XOR EAX,EAX *)
| 0x1c19cd => Some (2,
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

(* 0x001c19cf: RET *)
(*    1841615: RET *)
| 0x1c19cf => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001c19d0: ADD EDX,0x20 *)
(*    1841616: ADD EDX,0x20 *)
| 0x1c19d0 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_RDX)) (Word 0x20 32)) (Extract 31 0 (Var R_RDX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RDX)) (Word 0x20 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x20 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RDX)) (Word 0x20 32))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RDX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c19d3: MOVDQA XMM0,xmmword ptr [RDI] *)
(*    1841619: MOVDQA XMM0,xmmword ptr [RDI] *)
| 0x1c19d3 => Some (4,
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var R_RDI) LittleE 16) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Var (V_TEMP 0xd700)))
)

(* 0x001c19d7: PCMPEQB XMM0,XMM1 *)
(*    1841623: PCMPEQB XMM0,XMM1 *)
| 0x1c19d7 => Some (4,
	Move (V_TEMP 0x139500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 8 (Var R_YMM0)) (BinOp OP_TIMES (Var (V_TEMP 0x139500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x139700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 16 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 24 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 32 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 40 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 48 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 56 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 64 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 72 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 80 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 88 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13ab00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 96 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ab00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13ad00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 104 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ad00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13af00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 112 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13af00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13b100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 120 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13b300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var R_YMM1)))) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM0))))
)

(* 0x001c19db: PMOVMSKB EAX,XMM0 *)
(*    1841627: PMOVMSKB EAX,XMM0 *)
| 0x1c19db => Some (4,
	Move (V_TEMP 0x15cc00) (Word 0x0 16) $;
	Move (V_TEMP 0x15d000) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffe 16)) $;
	Move (V_TEMP 0x15cd00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 7 128)) $;
	Move (V_TEMP 0x15ce00) (Extract 7 0 (Var (V_TEMP 0x15cd00))) $;
	Move (V_TEMP 0x15cf00) (BinOp OP_AND (Var (V_TEMP 0x15ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d100) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15cf00))) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d000)) (Var (V_TEMP 0x15d100))) $;
	Move (V_TEMP 0x15d500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffd 16)) $;
	Move (V_TEMP 0x15d200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 15 128)) $;
	Move (V_TEMP 0x15d300) (Extract 7 0 (Var (V_TEMP 0x15d200))) $;
	Move (V_TEMP 0x15d400) (BinOp OP_AND (Var (V_TEMP 0x15d300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15d400))) $;
	Move (V_TEMP 0x15d700) (BinOp OP_LSHIFT (Var (V_TEMP 0x15d600)) (Word 1 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d500)) (Var (V_TEMP 0x15d700))) $;
	Move (V_TEMP 0x15db00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffb 16)) $;
	Move (V_TEMP 0x15d800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 23 128)) $;
	Move (V_TEMP 0x15d900) (Extract 7 0 (Var (V_TEMP 0x15d800))) $;
	Move (V_TEMP 0x15da00) (BinOp OP_AND (Var (V_TEMP 0x15d900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15dc00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15da00))) $;
	Move (V_TEMP 0x15dd00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15dc00)) (Word 2 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15db00)) (Var (V_TEMP 0x15dd00))) $;
	Move (V_TEMP 0x15e100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfff7 16)) $;
	Move (V_TEMP 0x15de00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 31 128)) $;
	Move (V_TEMP 0x15df00) (Extract 7 0 (Var (V_TEMP 0x15de00))) $;
	Move (V_TEMP 0x15e000) (BinOp OP_AND (Var (V_TEMP 0x15df00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e000))) $;
	Move (V_TEMP 0x15e300) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e200)) (Word 3 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e100)) (Var (V_TEMP 0x15e300))) $;
	Move (V_TEMP 0x15e700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffef 16)) $;
	Move (V_TEMP 0x15e400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 39 128)) $;
	Move (V_TEMP 0x15e500) (Extract 7 0 (Var (V_TEMP 0x15e400))) $;
	Move (V_TEMP 0x15e600) (BinOp OP_AND (Var (V_TEMP 0x15e500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e600))) $;
	Move (V_TEMP 0x15e900) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e800)) (Word 4 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e700)) (Var (V_TEMP 0x15e900))) $;
	Move (V_TEMP 0x15ed00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffdf 16)) $;
	Move (V_TEMP 0x15ea00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 47 128)) $;
	Move (V_TEMP 0x15eb00) (Extract 7 0 (Var (V_TEMP 0x15ea00))) $;
	Move (V_TEMP 0x15ec00) (BinOp OP_AND (Var (V_TEMP 0x15eb00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15ee00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15ec00))) $;
	Move (V_TEMP 0x15ef00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15ee00)) (Word 5 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ed00)) (Var (V_TEMP 0x15ef00))) $;
	Move (V_TEMP 0x15f300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffbf 16)) $;
	Move (V_TEMP 0x15f000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 55 128)) $;
	Move (V_TEMP 0x15f100) (Extract 7 0 (Var (V_TEMP 0x15f000))) $;
	Move (V_TEMP 0x15f200) (BinOp OP_AND (Var (V_TEMP 0x15f100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15f400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f200))) $;
	Move (V_TEMP 0x15f500) (BinOp OP_LSHIFT (Var (V_TEMP 0x15f400)) (Word 6 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f300)) (Var (V_TEMP 0x15f500))) $;
	Move (V_TEMP 0x15f900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xff7f 16)) $;
	Move (V_TEMP 0x15f600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 63 128)) $;
	Move (V_TEMP 0x15f700) (Extract 7 0 (Var (V_TEMP 0x15f600))) $;
	Move (V_TEMP 0x15f800) (BinOp OP_AND (Var (V_TEMP 0x15f700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15fa00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f800))) $;
	Move (V_TEMP 0x15fb00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15fa00)) (Word 7 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f900)) (Var (V_TEMP 0x15fb00))) $;
	Move (V_TEMP 0x15ff00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfeff 16)) $;
	Move (V_TEMP 0x15fc00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 71 128)) $;
	Move (V_TEMP 0x15fd00) (Extract 7 0 (Var (V_TEMP 0x15fc00))) $;
	Move (V_TEMP 0x15fe00) (BinOp OP_AND (Var (V_TEMP 0x15fd00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160000) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15fe00))) $;
	Move (V_TEMP 0x160100) (BinOp OP_LSHIFT (Var (V_TEMP 0x160000)) (Word 8 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ff00)) (Var (V_TEMP 0x160100))) $;
	Move (V_TEMP 0x160500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfdff 16)) $;
	Move (V_TEMP 0x160200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 79 128)) $;
	Move (V_TEMP 0x160300) (Extract 7 0 (Var (V_TEMP 0x160200))) $;
	Move (V_TEMP 0x160400) (BinOp OP_AND (Var (V_TEMP 0x160300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160400))) $;
	Move (V_TEMP 0x160700) (BinOp OP_LSHIFT (Var (V_TEMP 0x160600)) (Word 9 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160500)) (Var (V_TEMP 0x160700))) $;
	Move (V_TEMP 0x160b00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfbff 16)) $;
	Move (V_TEMP 0x160800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 87 128)) $;
	Move (V_TEMP 0x160900) (Extract 7 0 (Var (V_TEMP 0x160800))) $;
	Move (V_TEMP 0x160a00) (BinOp OP_AND (Var (V_TEMP 0x160900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160c00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160a00))) $;
	Move (V_TEMP 0x160d00) (BinOp OP_LSHIFT (Var (V_TEMP 0x160c00)) (Word 10 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160b00)) (Var (V_TEMP 0x160d00))) $;
	Move (V_TEMP 0x161100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xf7ff 16)) $;
	Move (V_TEMP 0x160e00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 95 128)) $;
	Move (V_TEMP 0x160f00) (Extract 7 0 (Var (V_TEMP 0x160e00))) $;
	Move (V_TEMP 0x161000) (BinOp OP_AND (Var (V_TEMP 0x160f00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161000))) $;
	Move (V_TEMP 0x161300) (BinOp OP_LSHIFT (Var (V_TEMP 0x161200)) (Word 11 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161100)) (Var (V_TEMP 0x161300))) $;
	Move (V_TEMP 0x161700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xefff 16)) $;
	Move (V_TEMP 0x161400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 103 128)) $;
	Move (V_TEMP 0x161500) (Extract 7 0 (Var (V_TEMP 0x161400))) $;
	Move (V_TEMP 0x161600) (BinOp OP_AND (Var (V_TEMP 0x161500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161600))) $;
	Move (V_TEMP 0x161900) (BinOp OP_LSHIFT (Var (V_TEMP 0x161800)) (Word 12 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161700)) (Var (V_TEMP 0x161900))) $;
	Move (V_TEMP 0x161d00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xdfff 16)) $;
	Move (V_TEMP 0x161a00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 111 128)) $;
	Move (V_TEMP 0x161b00) (Extract 7 0 (Var (V_TEMP 0x161a00))) $;
	Move (V_TEMP 0x161c00) (BinOp OP_AND (Var (V_TEMP 0x161b00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161e00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161c00))) $;
	Move (V_TEMP 0x161f00) (BinOp OP_LSHIFT (Var (V_TEMP 0x161e00)) (Word 13 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161d00)) (Var (V_TEMP 0x161f00))) $;
	Move (V_TEMP 0x162300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xbfff 16)) $;
	Move (V_TEMP 0x162000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 119 128)) $;
	Move (V_TEMP 0x162100) (Extract 7 0 (Var (V_TEMP 0x162000))) $;
	Move (V_TEMP 0x162200) (BinOp OP_AND (Var (V_TEMP 0x162100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162200))) $;
	Move (V_TEMP 0x162500) (BinOp OP_LSHIFT (Var (V_TEMP 0x162400)) (Word 14 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162300)) (Var (V_TEMP 0x162500))) $;
	Move (V_TEMP 0x162900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0x7fff 16)) $;
	Move (V_TEMP 0x162600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM0)) (Word 127 128)) $;
	Move (V_TEMP 0x162700) (Extract 7 0 (Var (V_TEMP 0x162600))) $;
	Move (V_TEMP 0x162800) (BinOp OP_AND (Var (V_TEMP 0x162700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162a00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162800))) $;
	Move (V_TEMP 0x162b00) (BinOp OP_LSHIFT (Var (V_TEMP 0x162a00)) (Word 15 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162900)) (Var (V_TEMP 0x162b00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x001c19df: TEST EAX,EAX *)
(*    1841631: TEST EAX,EAX *)
| 0x1c19df => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5b00) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5b00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c19e1: JNZ 0x001c1a40 *)
(*    1841633: JNZ 0x001c1a40 *)
| 0x1c19e1 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x1c1a40 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c19e3: SUB EDX,0x10 *)
(*    1841635: SUB EDX,0x10 *)
| 0x1c19e3 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RDX)) (Word 0x10 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RDX)) (Word 0x10 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RDX)) (Word 0x10 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x10 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RDX)) (Word 0x10 32))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RDX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c19e6: JBE 0x001c1a80 *)
(*    1841638: JBE 0x001c1a80 *)
| 0x1c19e6 => Some (6,
	Move (V_TEMP 0x25100) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25100))) (
		Jmp (Word 0x1c1a80 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c19ec: PCMPEQB XMM1,xmmword ptr [RDI + 0x10] *)
(*    1841644: PCMPEQB XMM1,xmmword ptr [RDI + 0x10] *)
| 0x1c19ec => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x137400) (Var (V_TEMP 0xd700)) $;
	Move (V_TEMP 0x137500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM1)) (Extract 7 0 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 8 (Var R_YMM1)) (BinOp OP_TIMES (Var (V_TEMP 0x137500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x137700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM1)) (Extract 15 8 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 16 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x137900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM1)) (Extract 23 16 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 24 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x137b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM1)) (Extract 31 24 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 32 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x137d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM1)) (Extract 39 32 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 40 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x137f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM1)) (Extract 47 40 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 48 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x138100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM1)) (Extract 55 48 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 56 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x138300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM1)) (Extract 63 56 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 64 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x138500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM1)) (Extract 71 64 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 72 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x138700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM1)) (Extract 79 72 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 80 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x138900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM1)) (Extract 87 80 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 88 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x138b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM1)) (Extract 95 88 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 96 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138b00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x138d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM1)) (Extract 103 96 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 104 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138d00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x138f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM1)) (Extract 111 104 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 112 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138f00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x139100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM1)) (Extract 119 112 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 120 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM1)))) $;
	Move (V_TEMP 0x139300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM1)) (Extract 127 120 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM1))))
)

(* 0x001c19f1: PMOVMSKB EAX,XMM1 *)
(*    1841649: PMOVMSKB EAX,XMM1 *)
| 0x1c19f1 => Some (4,
	Move (V_TEMP 0x15cc00) (Word 0x0 16) $;
	Move (V_TEMP 0x15d000) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffe 16)) $;
	Move (V_TEMP 0x15cd00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 7 128)) $;
	Move (V_TEMP 0x15ce00) (Extract 7 0 (Var (V_TEMP 0x15cd00))) $;
	Move (V_TEMP 0x15cf00) (BinOp OP_AND (Var (V_TEMP 0x15ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d100) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15cf00))) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d000)) (Var (V_TEMP 0x15d100))) $;
	Move (V_TEMP 0x15d500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffd 16)) $;
	Move (V_TEMP 0x15d200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 15 128)) $;
	Move (V_TEMP 0x15d300) (Extract 7 0 (Var (V_TEMP 0x15d200))) $;
	Move (V_TEMP 0x15d400) (BinOp OP_AND (Var (V_TEMP 0x15d300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15d600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15d400))) $;
	Move (V_TEMP 0x15d700) (BinOp OP_LSHIFT (Var (V_TEMP 0x15d600)) (Word 1 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15d500)) (Var (V_TEMP 0x15d700))) $;
	Move (V_TEMP 0x15db00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfffb 16)) $;
	Move (V_TEMP 0x15d800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 23 128)) $;
	Move (V_TEMP 0x15d900) (Extract 7 0 (Var (V_TEMP 0x15d800))) $;
	Move (V_TEMP 0x15da00) (BinOp OP_AND (Var (V_TEMP 0x15d900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15dc00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15da00))) $;
	Move (V_TEMP 0x15dd00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15dc00)) (Word 2 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15db00)) (Var (V_TEMP 0x15dd00))) $;
	Move (V_TEMP 0x15e100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfff7 16)) $;
	Move (V_TEMP 0x15de00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 31 128)) $;
	Move (V_TEMP 0x15df00) (Extract 7 0 (Var (V_TEMP 0x15de00))) $;
	Move (V_TEMP 0x15e000) (BinOp OP_AND (Var (V_TEMP 0x15df00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e000))) $;
	Move (V_TEMP 0x15e300) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e200)) (Word 3 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e100)) (Var (V_TEMP 0x15e300))) $;
	Move (V_TEMP 0x15e700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffef 16)) $;
	Move (V_TEMP 0x15e400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 39 128)) $;
	Move (V_TEMP 0x15e500) (Extract 7 0 (Var (V_TEMP 0x15e400))) $;
	Move (V_TEMP 0x15e600) (BinOp OP_AND (Var (V_TEMP 0x15e500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15e800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15e600))) $;
	Move (V_TEMP 0x15e900) (BinOp OP_LSHIFT (Var (V_TEMP 0x15e800)) (Word 4 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15e700)) (Var (V_TEMP 0x15e900))) $;
	Move (V_TEMP 0x15ed00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffdf 16)) $;
	Move (V_TEMP 0x15ea00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 47 128)) $;
	Move (V_TEMP 0x15eb00) (Extract 7 0 (Var (V_TEMP 0x15ea00))) $;
	Move (V_TEMP 0x15ec00) (BinOp OP_AND (Var (V_TEMP 0x15eb00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15ee00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15ec00))) $;
	Move (V_TEMP 0x15ef00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15ee00)) (Word 5 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ed00)) (Var (V_TEMP 0x15ef00))) $;
	Move (V_TEMP 0x15f300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xffbf 16)) $;
	Move (V_TEMP 0x15f000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 55 128)) $;
	Move (V_TEMP 0x15f100) (Extract 7 0 (Var (V_TEMP 0x15f000))) $;
	Move (V_TEMP 0x15f200) (BinOp OP_AND (Var (V_TEMP 0x15f100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15f400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f200))) $;
	Move (V_TEMP 0x15f500) (BinOp OP_LSHIFT (Var (V_TEMP 0x15f400)) (Word 6 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f300)) (Var (V_TEMP 0x15f500))) $;
	Move (V_TEMP 0x15f900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xff7f 16)) $;
	Move (V_TEMP 0x15f600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 63 128)) $;
	Move (V_TEMP 0x15f700) (Extract 7 0 (Var (V_TEMP 0x15f600))) $;
	Move (V_TEMP 0x15f800) (BinOp OP_AND (Var (V_TEMP 0x15f700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x15fa00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15f800))) $;
	Move (V_TEMP 0x15fb00) (BinOp OP_LSHIFT (Var (V_TEMP 0x15fa00)) (Word 7 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15f900)) (Var (V_TEMP 0x15fb00))) $;
	Move (V_TEMP 0x15ff00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfeff 16)) $;
	Move (V_TEMP 0x15fc00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 71 128)) $;
	Move (V_TEMP 0x15fd00) (Extract 7 0 (Var (V_TEMP 0x15fc00))) $;
	Move (V_TEMP 0x15fe00) (BinOp OP_AND (Var (V_TEMP 0x15fd00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160000) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x15fe00))) $;
	Move (V_TEMP 0x160100) (BinOp OP_LSHIFT (Var (V_TEMP 0x160000)) (Word 8 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x15ff00)) (Var (V_TEMP 0x160100))) $;
	Move (V_TEMP 0x160500) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfdff 16)) $;
	Move (V_TEMP 0x160200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 79 128)) $;
	Move (V_TEMP 0x160300) (Extract 7 0 (Var (V_TEMP 0x160200))) $;
	Move (V_TEMP 0x160400) (BinOp OP_AND (Var (V_TEMP 0x160300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160400))) $;
	Move (V_TEMP 0x160700) (BinOp OP_LSHIFT (Var (V_TEMP 0x160600)) (Word 9 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160500)) (Var (V_TEMP 0x160700))) $;
	Move (V_TEMP 0x160b00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xfbff 16)) $;
	Move (V_TEMP 0x160800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 87 128)) $;
	Move (V_TEMP 0x160900) (Extract 7 0 (Var (V_TEMP 0x160800))) $;
	Move (V_TEMP 0x160a00) (BinOp OP_AND (Var (V_TEMP 0x160900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x160c00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x160a00))) $;
	Move (V_TEMP 0x160d00) (BinOp OP_LSHIFT (Var (V_TEMP 0x160c00)) (Word 10 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x160b00)) (Var (V_TEMP 0x160d00))) $;
	Move (V_TEMP 0x161100) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xf7ff 16)) $;
	Move (V_TEMP 0x160e00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 95 128)) $;
	Move (V_TEMP 0x160f00) (Extract 7 0 (Var (V_TEMP 0x160e00))) $;
	Move (V_TEMP 0x161000) (BinOp OP_AND (Var (V_TEMP 0x160f00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161000))) $;
	Move (V_TEMP 0x161300) (BinOp OP_LSHIFT (Var (V_TEMP 0x161200)) (Word 11 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161100)) (Var (V_TEMP 0x161300))) $;
	Move (V_TEMP 0x161700) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xefff 16)) $;
	Move (V_TEMP 0x161400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 103 128)) $;
	Move (V_TEMP 0x161500) (Extract 7 0 (Var (V_TEMP 0x161400))) $;
	Move (V_TEMP 0x161600) (BinOp OP_AND (Var (V_TEMP 0x161500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161600))) $;
	Move (V_TEMP 0x161900) (BinOp OP_LSHIFT (Var (V_TEMP 0x161800)) (Word 12 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161700)) (Var (V_TEMP 0x161900))) $;
	Move (V_TEMP 0x161d00) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xdfff 16)) $;
	Move (V_TEMP 0x161a00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 111 128)) $;
	Move (V_TEMP 0x161b00) (Extract 7 0 (Var (V_TEMP 0x161a00))) $;
	Move (V_TEMP 0x161c00) (BinOp OP_AND (Var (V_TEMP 0x161b00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x161e00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x161c00))) $;
	Move (V_TEMP 0x161f00) (BinOp OP_LSHIFT (Var (V_TEMP 0x161e00)) (Word 13 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x161d00)) (Var (V_TEMP 0x161f00))) $;
	Move (V_TEMP 0x162300) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0xbfff 16)) $;
	Move (V_TEMP 0x162000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 119 128)) $;
	Move (V_TEMP 0x162100) (Extract 7 0 (Var (V_TEMP 0x162000))) $;
	Move (V_TEMP 0x162200) (BinOp OP_AND (Var (V_TEMP 0x162100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162200))) $;
	Move (V_TEMP 0x162500) (BinOp OP_LSHIFT (Var (V_TEMP 0x162400)) (Word 14 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162300)) (Var (V_TEMP 0x162500))) $;
	Move (V_TEMP 0x162900) (BinOp OP_AND (Var (V_TEMP 0x15cc00)) (Word 0x7fff 16)) $;
	Move (V_TEMP 0x162600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM1)) (Word 127 128)) $;
	Move (V_TEMP 0x162700) (Extract 7 0 (Var (V_TEMP 0x162600))) $;
	Move (V_TEMP 0x162800) (BinOp OP_AND (Var (V_TEMP 0x162700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x162a00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x162800))) $;
	Move (V_TEMP 0x162b00) (BinOp OP_LSHIFT (Var (V_TEMP 0x162a00)) (Word 15 16)) $;
	Move (V_TEMP 0x15cc00) (BinOp OP_OR (Var (V_TEMP 0x162900)) (Var (V_TEMP 0x162b00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x001c19f5: TEST EAX,EAX *)
(*    1841653: TEST EAX,EAX *)
| 0x1c19f5 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5b00) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5b00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c19f7: JNZ 0x001c1a50 *)
(*    1841655: JNZ 0x001c1a50 *)
| 0x1c19f7 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x1c1a50 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c19f9: XOR EAX,EAX *)
(*    1841657: XOR EAX,EAX *)
| 0x1c19f9 => Some (2,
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

(* 0x001c19fb: RET *)
(*    1841659: RET *)
| 0x1c19fb => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001c1a00: BSF EAX,EAX *)
(*    1841664: BSF EAX,EAX *)
| 0x1c1a00 => Some (3,
	Move (V_TEMP 0x68200) (Word 0x0 32) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x68400) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 0x1 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x68400))) (
		Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x68200))) $;
		Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
	) (* else *) (
		Rep (Word 33 32) (
				Move (V_TEMP 0x68200) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND ((BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Var (V_TEMP 0x68200)))) (Word 0x1 32))) (Word 0x0 32))))) (Var (V_TEMP 0x68200)) (BinOp OP_PLUS (Var (V_TEMP 0x68200)) (Word 0x1 32)))
			) $;
		Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x68200))) $;
		Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
	)
)

(* 0x001c1a03: LEA RAX,[RAX + RDI*0x1 + -0x10] *)
(*    1841667: LEA RAX,[RAX + RDI*0x1 + -0x10] *)
| 0x1c1a03 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffff0 64) (Var R_RAX)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDI) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move R_RAX (Var (V_TEMP 0xa100))
)

(* 0x001c1a08: RET *)
(*    1841672: RET *)
| 0x1c1a08 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001c1a10: BSF EAX,EAX *)
(*    1841680: BSF EAX,EAX *)
| 0x1c1a10 => Some (3,
	Move (V_TEMP 0x68200) (Word 0x0 32) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x68400) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 0x1 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x68400))) (
		Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x68200))) $;
		Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
	) (* else *) (
		Rep (Word 33 32) (
				Move (V_TEMP 0x68200) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND ((BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Var (V_TEMP 0x68200)))) (Word 0x1 32))) (Word 0x0 32))))) (Var (V_TEMP 0x68200)) (BinOp OP_PLUS (Var (V_TEMP 0x68200)) (Word 0x1 32)))
			) $;
		Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x68200))) $;
		Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
	)
)

(* 0x001c1a13: ADD RAX,RDI *)
(*    1841683: ADD RAX,RDI *)
| 0x1c1a13 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RAX) (Var R_RDI)) (Var R_RAX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RAX) (Var R_RDI)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_PLUS (Var R_RAX) (Var R_RDI)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c1a16: RET *)
(*    1841686: RET *)
| 0x1c1a16 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001c1a20: BSF EAX,EAX *)
(*    1841696: BSF EAX,EAX *)
| 0x1c1a20 => Some (3,
	Move (V_TEMP 0x68200) (Word 0x0 32) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x68400) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 0x1 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x68400))) (
		Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x68200))) $;
		Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
	) (* else *) (
		Rep (Word 33 32) (
				Move (V_TEMP 0x68200) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND ((BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Var (V_TEMP 0x68200)))) (Word 0x1 32))) (Word 0x0 32))))) (Var (V_TEMP 0x68200)) (BinOp OP_PLUS (Var (V_TEMP 0x68200)) (Word 0x1 32)))
			) $;
		Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x68200))) $;
		Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
	)
)

(* 0x001c1a23: LEA RAX,[RAX + RDI*0x1 + 0x10] *)
(*    1841699: LEA RAX,[RAX + RDI*0x1 + 0x10] *)
| 0x1c1a23 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x10 64) (Var R_RAX)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDI) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move R_RAX (Var (V_TEMP 0xa100))
)

(* 0x001c1a28: RET *)
(*    1841704: RET *)
| 0x1c1a28 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001c1a30: BSF EAX,EAX *)
(*    1841712: BSF EAX,EAX *)
| 0x1c1a30 => Some (3,
	Move (V_TEMP 0x68200) (Word 0x0 32) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x68400) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 0x1 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x68400))) (
		Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x68200))) $;
		Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
	) (* else *) (
		Rep (Word 33 32) (
				Move (V_TEMP 0x68200) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND ((BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Var (V_TEMP 0x68200)))) (Word 0x1 32))) (Word 0x0 32))))) (Var (V_TEMP 0x68200)) (BinOp OP_PLUS (Var (V_TEMP 0x68200)) (Word 0x1 32)))
			) $;
		Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x68200))) $;
		Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
	)
)

(* 0x001c1a33: LEA RAX,[RAX + RDI*0x1 + 0x20] *)
(*    1841715: LEA RAX,[RAX + RDI*0x1 + 0x20] *)
| 0x1c1a33 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x20 64) (Var R_RAX)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDI) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move R_RAX (Var (V_TEMP 0xa100))
)

(* 0x001c1a38: RET *)
(*    1841720: RET *)
| 0x1c1a38 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001c1a40: BSF EAX,EAX *)
(*    1841728: BSF EAX,EAX *)
| 0x1c1a40 => Some (3,
	Move (V_TEMP 0x68200) (Word 0x0 32) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x68400) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 0x1 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x68400))) (
		Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x68200))) $;
		Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
	) (* else *) (
		Rep (Word 33 32) (
				Move (V_TEMP 0x68200) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND ((BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Var (V_TEMP 0x68200)))) (Word 0x1 32))) (Word 0x0 32))))) (Var (V_TEMP 0x68200)) (BinOp OP_PLUS (Var (V_TEMP 0x68200)) (Word 0x1 32)))
			) $;
		Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x68200))) $;
		Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
	)
)

(* 0x001c1a43: SUB RDX,RAX *)
(*    1841731: SUB RDX,RAX *)
| 0x1c1a43 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDX) (Var R_RAX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Var R_RAX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Var R_RAX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDX (BinOp OP_MINUS (Var R_RDX) (Var R_RAX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c1a46: JBE 0x001c1a80 *)
(*    1841734: JBE 0x001c1a80 *)
| 0x1c1a46 => Some (2,
	Move (V_TEMP 0x25100) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25100))) (
		Jmp (Word 0x1c1a80 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c1a48: ADD RAX,RDI *)
(*    1841736: ADD RAX,RDI *)
| 0x1c1a48 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RAX) (Var R_RDI)) (Var R_RAX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RAX) (Var R_RDI)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_PLUS (Var R_RAX) (Var R_RDI)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c1a4b: RET *)
(*    1841739: RET *)
| 0x1c1a4b => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001c1a50: BSF EAX,EAX *)
(*    1841744: BSF EAX,EAX *)
| 0x1c1a50 => Some (3,
	Move (V_TEMP 0x68200) (Word 0x0 32) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x68400) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 0x1 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x68400))) (
		Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x68200))) $;
		Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
	) (* else *) (
		Rep (Word 33 32) (
				Move (V_TEMP 0x68200) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND ((BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Var (V_TEMP 0x68200)))) (Word 0x1 32))) (Word 0x0 32))))) (Var (V_TEMP 0x68200)) (BinOp OP_PLUS (Var (V_TEMP 0x68200)) (Word 0x1 32)))
			) $;
		Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x68200))) $;
		Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
	)
)

(* 0x001c1a53: SUB RDX,RAX *)
(*    1841747: SUB RDX,RAX *)
| 0x1c1a53 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDX) (Var R_RAX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Var R_RAX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Var R_RAX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDX (BinOp OP_MINUS (Var R_RDX) (Var R_RAX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c1a56: JBE 0x001c1a80 *)
(*    1841750: JBE 0x001c1a80 *)
| 0x1c1a56 => Some (2,
	Move (V_TEMP 0x25100) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25100))) (
		Jmp (Word 0x1c1a80 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c1a58: LEA RAX,[RDI + RAX*0x1 + 0x10] *)
(*    1841752: LEA RAX,[RDI + RAX*0x1 + 0x10] *)
| 0x1c1a58 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x10 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move R_RAX (Var (V_TEMP 0xa100))
)

(* 0x001c1a5d: RET *)
(*    1841757: RET *)
| 0x1c1a5d => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001c1a60: BSF EAX,EAX *)
(*    1841760: BSF EAX,EAX *)
| 0x1c1a60 => Some (3,
	Move (V_TEMP 0x68200) (Word 0x0 32) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x68400) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 0x1 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x68400))) (
		Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x68200))) $;
		Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
	) (* else *) (
		Rep (Word 33 32) (
				Move (V_TEMP 0x68200) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND ((BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Var (V_TEMP 0x68200)))) (Word 0x1 32))) (Word 0x0 32))))) (Var (V_TEMP 0x68200)) (BinOp OP_PLUS (Var (V_TEMP 0x68200)) (Word 0x1 32)))
			) $;
		Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x68200))) $;
		Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
	)
)

(* 0x001c1a63: SUB RDX,RAX *)
(*    1841763: SUB RDX,RAX *)
| 0x1c1a63 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDX) (Var R_RAX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Var R_RAX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Var R_RAX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDX (BinOp OP_MINUS (Var R_RDX) (Var R_RAX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c1a66: JBE 0x001c1a80 *)
(*    1841766: JBE 0x001c1a80 *)
| 0x1c1a66 => Some (2,
	Move (V_TEMP 0x25100) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25100))) (
		Jmp (Word 0x1c1a80 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c1a68: LEA RAX,[RDI + RAX*0x1 + 0x20] *)
(*    1841768: LEA RAX,[RDI + RAX*0x1 + 0x20] *)
| 0x1c1a68 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x20 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move R_RAX (Var (V_TEMP 0xa100))
)

(* 0x001c1a6d: RET *)
(*    1841773: RET *)
| 0x1c1a6d => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001c1a70: BSF EAX,EAX *)
(*    1841776: BSF EAX,EAX *)
| 0x1c1a70 => Some (3,
	Move (V_TEMP 0x68200) (Word 0x0 32) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x68400) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 0x1 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x68400))) (
		Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x68200))) $;
		Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
	) (* else *) (
		Rep (Word 33 32) (
				Move (V_TEMP 0x68200) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND ((BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Var (V_TEMP 0x68200)))) (Word 0x1 32))) (Word 0x0 32))))) (Var (V_TEMP 0x68200)) (BinOp OP_PLUS (Var (V_TEMP 0x68200)) (Word 0x1 32)))
			) $;
		Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x68200))) $;
		Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
	)
)

(* 0x001c1a73: SUB RDX,RAX *)
(*    1841779: SUB RDX,RAX *)
| 0x1c1a73 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDX) (Var R_RAX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Var R_RAX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Var R_RAX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDX (BinOp OP_MINUS (Var R_RDX) (Var R_RAX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c1a76: JBE 0x001c1a80 *)
(*    1841782: JBE 0x001c1a80 *)
| 0x1c1a76 => Some (2,
	Move (V_TEMP 0x25100) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25100))) (
		Jmp (Word 0x1c1a80 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c1a78: LEA RAX,[RDI + RAX*0x1 + 0x30] *)
(*    1841784: LEA RAX,[RDI + RAX*0x1 + 0x30] *)
| 0x1c1a78 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x30 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move R_RAX (Var (V_TEMP 0xa100))
)

(* 0x001c1a7d: RET *)
(*    1841789: RET *)
| 0x1c1a7d => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001c1a80: XOR EAX,EAX *)
(*    1841792: XOR EAX,EAX *)
| 0x1c1a80 => Some (2,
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

(* 0x001c1a82: RET *)
(*    1841794: RET *)
| 0x1c1a82 => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx memchr_sse2_amd64.
Proof. Picinae_typecheck. Qed.
