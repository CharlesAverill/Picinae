(* Automatically generated with pcode2coq
arch: amd64
file: libc.so.6
SHA256: 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
function: memcpy
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition memcpy_amd64 : program := fun _ a => match a with

(* 0x001c2030: ENDBR64 *)
(*    1843248: ENDBR64 *)
| 0x1c2030 => Some (4,
	Nop
)

(* 0x001c2034: MOV RAX,RDI *)
(*    1843252: MOV RAX,RDI *)
| 0x1c2034 => Some (3,
	Move R_RAX (Var R_RDI)
)

(* 0x001c2037: CMP RDX,0x10 *)
(*    1843255: CMP RDX,0x10 *)
| 0x1c2037 => Some (4,
	Move (V_TEMP 0x7d400) (Var R_RDX) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d400)) (Word 0x10 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d400)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0x10 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0x10 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x10 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7d600) (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0x10 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d600)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d600)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d600)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c203b: JC 0x001c20f0 *)
(*    1843259: JC 0x001c20f0 *)
| 0x1c203b => Some (6,
	If (Var R_CF) (
		Jmp (Word 0x1c20f0 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c2041: MOVUPS XMM0,xmmword ptr [RSI] *)
(*    1843265: MOVUPS XMM0,xmmword ptr [RSI] *)
| 0x1c2041 => Some (3,
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var R_RSI) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM0 (Concat (Extract 255 32 (Var R_YMM0)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM0 (Concat (Extract 255 64 (Var R_YMM0)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM0)))) $;
	Move R_YMM0 (Concat (Extract 255 96 (Var R_YMM0)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM0)))) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM0))))
)

(* 0x001c2044: CMP RDX,0x20 *)
(*    1843268: CMP RDX,0x20 *)
| 0x1c2044 => Some (4,
	Move (V_TEMP 0x7d400) (Var R_RDX) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d400)) (Word 0x20 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d400)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0x20 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0x20 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x20 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7d600) (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0x20 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d600)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d600)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d600)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c2048: JA 0x001c215d *)
(*    1843272: JA 0x001c215d *)
| 0x1c2048 => Some (6,
	Move (V_TEMP 0x25200) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x25400) (BinOp OP_XOR (Var (V_TEMP 0x25200)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25400))) (
		Jmp (Word 0x1c215d 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c204e: MOVUPS XMM1,xmmword ptr [RSI + RDX*0x1 + -0x10] *)
(*    1843278: MOVUPS XMM1,xmmword ptr [RSI + RDX*0x1 + -0x10] *)
| 0x1c204e => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffff0 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM1 (Concat (Extract 255 32 (Var R_YMM1)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM1 (Concat (Extract 255 64 (Var R_YMM1)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 96 (Var R_YMM1)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM1))))
)

(* 0x001c2053: MOVUPS xmmword ptr [RDI],XMM0 *)
(*    1843283: MOVUPS xmmword ptr [RDI],XMM0 *)
| 0x1c2053 => Some (3,
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDI) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c2056: MOVUPS xmmword ptr [RDI + RDX*0x1 + -0x10],XMM1 *)
(*    1843286: MOVUPS xmmword ptr [RDI + RDX*0x1 + -0x10],XMM1 *)
| 0x1c2056 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffff0 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM1)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0xa100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c205b: RET *)
(*    1843291: RET *)
| 0x1c205b => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001c20c0: ENDBR64 *)
(*    1843392: ENDBR64 *)
| 0x1c20c0 => Some (4,
	Nop
)

(* 0x001c20c4: MOV RAX,RDI *)
(*    1843396: MOV RAX,RDI *)
| 0x1c20c4 => Some (3,
	Move R_RAX (Var R_RDI)
)

(* 0x001c20c7: CMP RDX,0x10 *)
(*    1843399: CMP RDX,0x10 *)
| 0x1c20c7 => Some (4,
	Move (V_TEMP 0x7d400) (Var R_RDX) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d400)) (Word 0x10 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d400)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0x10 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0x10 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x10 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7d600) (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0x10 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d600)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d600)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d600)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c20cb: JC 0x001c20f0 *)
(*    1843403: JC 0x001c20f0 *)
| 0x1c20cb => Some (2,
	If (Var R_CF) (
		Jmp (Word 0x1c20f0 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c20cd: MOVUPS XMM0,xmmword ptr [RSI] *)
(*    1843405: MOVUPS XMM0,xmmword ptr [RSI] *)
| 0x1c20cd => Some (3,
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var R_RSI) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM0 (Concat (Extract 255 32 (Var R_YMM0)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM0 (Concat (Extract 255 64 (Var R_YMM0)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM0)))) $;
	Move R_YMM0 (Concat (Extract 255 96 (Var R_YMM0)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM0)))) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM0))))
)

(* 0x001c20d0: CMP RDX,0x20 *)
(*    1843408: CMP RDX,0x20 *)
| 0x1c20d0 => Some (4,
	Move (V_TEMP 0x7d400) (Var R_RDX) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d400)) (Word 0x20 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d400)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0x20 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0x20 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x20 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7d600) (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0x20 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d600)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d600)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d600)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c20d4: JA 0x001c2150 *)
(*    1843412: JA 0x001c2150 *)
| 0x1c20d4 => Some (2,
	Move (V_TEMP 0x25200) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x25400) (BinOp OP_XOR (Var (V_TEMP 0x25200)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25400))) (
		Jmp (Word 0x1c2150 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c20d6: MOVUPS XMM1,xmmword ptr [RSI + RDX*0x1 + -0x10] *)
(*    1843414: MOVUPS XMM1,xmmword ptr [RSI + RDX*0x1 + -0x10] *)
| 0x1c20d6 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffff0 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM1 (Concat (Extract 255 32 (Var R_YMM1)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM1 (Concat (Extract 255 64 (Var R_YMM1)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 96 (Var R_YMM1)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM1))))
)

(* 0x001c20db: MOVUPS xmmword ptr [RDI],XMM0 *)
(*    1843419: MOVUPS xmmword ptr [RDI],XMM0 *)
| 0x1c20db => Some (3,
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDI) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c20de: MOVUPS xmmword ptr [RDI + RDX*0x1 + -0x10],XMM1 *)
(*    1843422: MOVUPS xmmword ptr [RDI + RDX*0x1 + -0x10],XMM1 *)
| 0x1c20de => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffff0 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM1)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0xa100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c20e3: RET *)
(*    1843427: RET *)
| 0x1c20e3 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001c20f0: CMP EDX,0x8 *)
(*    1843440: CMP EDX,0x8 *)
| 0x1c20f0 => Some (3,
	Move (V_TEMP 0x7d100) (Extract 31 0 (Var R_RDX)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d100)) (Word 0x8 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d100)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x8 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x8 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x8 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x7d300) (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x8 32)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d300)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c20f3: JNC 0x001c2120 *)
(*    1843443: JNC 0x001c2120 *)
| 0x1c20f3 => Some (2,
	Move (V_TEMP 0x24d00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24d00))) (
		Jmp (Word 0x1c2120 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c20f5: CMP EDX,0x4 *)
(*    1843445: CMP EDX,0x4 *)
| 0x1c20f5 => Some (3,
	Move (V_TEMP 0x7d100) (Extract 31 0 (Var R_RDX)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d100)) (Word 0x4 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d100)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x4 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x4 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x4 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x7d300) (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x4 32)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d300)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c20f8: JNC 0x001c2110 *)
(*    1843448: JNC 0x001c2110 *)
| 0x1c20f8 => Some (2,
	Move (V_TEMP 0x24d00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24d00))) (
		Jmp (Word 0x1c2110 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c20fa: CMP EDX,0x1 *)
(*    1843450: CMP EDX,0x1 *)
| 0x1c20fa => Some (3,
	Move (V_TEMP 0x7d100) (Extract 31 0 (Var R_RDX)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d100)) (Word 0x1 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d100)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x1 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x1 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x7d300) (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x1 32)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d300)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c20fd: JL 0x001c210f *)
(*    1843453: JL 0x001c210f *)
| 0x1c20fd => Some (2,
	Move (V_TEMP 0x25a00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Cast CAST_UNSIGNED 8 (Var R_OF)) (Cast CAST_UNSIGNED 8 (Var R_SF)))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25a00))) (
		Jmp (Word 0x1c210f 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c20ff: MOV CL,byte ptr [RSI] *)
(*    1843455: MOV CL,byte ptr [RSI] *)
| 0x1c20ff => Some (2,
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var R_RSI) LittleE 1) $;
	Move R_RCX (Concat (Extract 63 8 (Var R_RCX)) (Var (V_TEMP 0x23b00)))
)

(* 0x001c2101: JZ 0x001c210d *)
(*    1843457: JZ 0x001c210d *)
| 0x1c2101 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x1c210d 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c2103: MOVZX ESI,word ptr [RSI + RDX*0x1 + -0x2] *)
(*    1843459: MOVZX ESI,word ptr [RSI + RDX*0x1 + -0x2] *)
| 0x1c2103 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffffe 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23c00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 2) $;
	Move R_RSI (Concat (Extract 63 32 (Var R_RSI)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23c00)))) $;
	Move R_RSI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RSI)))
)

(* 0x001c2108: MOV word ptr [RDI + RDX*0x1 + -0x2],SI *)
(*    1843464: MOV word ptr [RDI + RDX*0x1 + -0x2],SI *)
| 0x1c2108 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffffe 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd300) (Extract 15 0 (Var R_RSI)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0xa100)) (Var (V_TEMP 0xd300)) LittleE 2)
)

(* 0x001c210d: MOV byte ptr [RDI],CL *)
(*    1843469: MOV byte ptr [RDI],CL *)
| 0x1c210d => Some (2,
	Move (V_TEMP 0xd200) (Extract 7 0 (Var R_RCX)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDI) (Var (V_TEMP 0xd200)) LittleE 1)
)

(* 0x001c210f: RET *)
(*    1843471: RET *)
| 0x1c210f => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001c2110: MOV ECX,dword ptr [RSI + RDX*0x1 + -0x4] *)
(*    1843472: MOV ECX,dword ptr [RSI + RDX*0x1 + -0x4] *)
| 0x1c2110 => Some (4,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffffc 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23d00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 4) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Var (V_TEMP 0x23d00))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x001c2114: MOV ESI,dword ptr [RSI] *)
(*    1843476: MOV ESI,dword ptr [RSI] *)
| 0x1c2114 => Some (2,
	Move (V_TEMP 0x23d00) (Load (Var V_MEM64) (Var R_RSI) LittleE 4) $;
	Move R_RSI (Concat (Extract 63 32 (Var R_RSI)) (Var (V_TEMP 0x23d00))) $;
	Move R_RSI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RSI)))
)

(* 0x001c2116: MOV dword ptr [RDI + RDX*0x1 + -0x4],ECX *)
(*    1843478: MOV dword ptr [RDI + RDX*0x1 + -0x4],ECX *)
| 0x1c2116 => Some (4,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffffc 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd400) (Extract 31 0 (Var R_RCX)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0xa100)) (Var (V_TEMP 0xd400)) LittleE 4)
)

(* 0x001c211a: MOV dword ptr [RDI],ESI *)
(*    1843482: MOV dword ptr [RDI],ESI *)
| 0x1c211a => Some (2,
	Move (V_TEMP 0xd400) (Extract 31 0 (Var R_RSI)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDI) (Var (V_TEMP 0xd400)) LittleE 4)
)

(* 0x001c211c: RET *)
(*    1843484: RET *)
| 0x1c211c => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001c2120: MOV RCX,qword ptr [RSI + RDX*0x1 + -0x8] *)
(*    1843488: MOV RCX,qword ptr [RSI + RDX*0x1 + -0x8] *)
| 0x1c2120 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffff8 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 8) $;
	Move R_RCX (Var (V_TEMP 0x23e00))
)

(* 0x001c2125: MOV RSI,qword ptr [RSI] *)
(*    1843493: MOV RSI,qword ptr [RSI] *)
| 0x1c2125 => Some (3,
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var R_RSI) LittleE 8) $;
	Move R_RSI (Var (V_TEMP 0x23e00))
)

(* 0x001c2128: MOV qword ptr [RDI],RSI *)
(*    1843496: MOV qword ptr [RDI],RSI *)
| 0x1c2128 => Some (3,
	Move (V_TEMP 0xd500) (Var R_RSI) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDI) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0x001c212b: MOV qword ptr [RDI + RDX*0x1 + -0x8],RCX *)
(*    1843499: MOV qword ptr [RDI + RDX*0x1 + -0x8],RCX *)
| 0x1c212b => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffff8 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd500) (Var R_RCX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0xa100)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0x001c2130: RET *)
(*    1843504: RET *)
| 0x1c2130 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001c2131: MOVUPS XMM2,xmmword ptr [RSI + RDX*0x1 + -0x10] *)
(*    1843505: MOVUPS XMM2,xmmword ptr [RSI + RDX*0x1 + -0x10] *)
| 0x1c2131 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffff0 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM2 (Concat (Extract 255 32 (Var R_YMM2)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM2 (Concat (Extract 255 64 (Var R_YMM2)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM2)))) $;
	Move R_YMM2 (Concat (Extract 255 96 (Var R_YMM2)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM2)))) $;
	Move R_YMM2 (Concat (Extract 255 128 (Var R_YMM2)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM2))))
)

(* 0x001c2136: MOVUPS XMM3,xmmword ptr [RSI + RDX*0x1 + -0x20] *)
(*    1843510: MOVUPS XMM3,xmmword ptr [RSI + RDX*0x1 + -0x20] *)
| 0x1c2136 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffe0 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM3 (Concat (Extract 255 32 (Var R_YMM3)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM3 (Concat (Extract 255 64 (Var R_YMM3)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM3)))) $;
	Move R_YMM3 (Concat (Extract 255 96 (Var R_YMM3)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM3)))) $;
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM3))))
)

(* 0x001c213b: MOVUPS xmmword ptr [RDI],XMM0 *)
(*    1843515: MOVUPS xmmword ptr [RDI],XMM0 *)
| 0x1c213b => Some (3,
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDI) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c213e: MOVUPS xmmword ptr [RDI + 0x10],XMM1 *)
(*    1843518: MOVUPS xmmword ptr [RDI + 0x10],XMM1 *)
| 0x1c213e => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM1)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c2142: MOVUPS xmmword ptr [RDI + RDX*0x1 + -0x10],XMM2 *)
(*    1843522: MOVUPS xmmword ptr [RDI + RDX*0x1 + -0x10],XMM2 *)
| 0x1c2142 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffff0 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM2)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0xa100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c2147: MOVUPS xmmword ptr [RDI + RDX*0x1 + -0x20],XMM3 *)
(*    1843527: MOVUPS xmmword ptr [RDI + RDX*0x1 + -0x20],XMM3 *)
| 0x1c2147 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffe0 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM3)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0xa100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c214c: RET *)
(*    1843532: RET *)
| 0x1c214c => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001c2150: CMP RDX,qword ptr [0x00318218] *)
(*    1843536: CMP RDX,qword ptr [0x00318218] *)
| 0x1c2150 => Some (7,
	Move (V_TEMP 0x7ef00) (Load (Var V_MEM64) (Word 0x318218 64) LittleE 8) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDX) (Var (V_TEMP 0x7ef00))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Var (V_TEMP 0x7ef00))) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Var (V_TEMP 0x7ef00))) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7ef00)) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7f100) (BinOp OP_MINUS (Var R_RDX) (Var (V_TEMP 0x7ef00))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7f100)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7f100)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7f100)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c2157: JA 0x001c22c1 *)
(*    1843543: JA 0x001c22c1 *)
| 0x1c2157 => Some (6,
	Move (V_TEMP 0x25200) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x25400) (BinOp OP_XOR (Var (V_TEMP 0x25200)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25400))) (
		Jmp (Word 0x1c22c1 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c215d: CMP RDX,0x80 *)
(*    1843549: CMP RDX,0x80 *)
| 0x1c215d => Some (7,
	Move (V_TEMP 0x7cb00) (Var R_RDX) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7cb00)) (Word 0x80 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7cb00)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7cb00)) (Word 0x80 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7cb00)) (Word 0x80 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x80 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7cd00) (BinOp OP_MINUS (Var (V_TEMP 0x7cb00)) (Word 0x80 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7cd00)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7cd00)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7cd00)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c2164: JA 0x001c21b0 *)
(*    1843556: JA 0x001c21b0 *)
| 0x1c2164 => Some (2,
	Move (V_TEMP 0x25200) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x25400) (BinOp OP_XOR (Var (V_TEMP 0x25200)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25400))) (
		Jmp (Word 0x1c21b0 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c2166: MOVUPS XMM1,xmmword ptr [RSI + 0x10] *)
(*    1843558: MOVUPS XMM1,xmmword ptr [RSI + 0x10] *)
| 0x1c2166 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x10 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM1 (Concat (Extract 255 32 (Var R_YMM1)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM1 (Concat (Extract 255 64 (Var R_YMM1)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 96 (Var R_YMM1)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM1))))
)

(* 0x001c216a: CMP RDX,0x40 *)
(*    1843562: CMP RDX,0x40 *)
| 0x1c216a => Some (4,
	Move (V_TEMP 0x7d400) (Var R_RDX) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d400)) (Word 0x40 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d400)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0x40 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0x40 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x40 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7d600) (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0x40 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d600)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d600)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d600)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c216e: JBE 0x001c2131 *)
(*    1843566: JBE 0x001c2131 *)
| 0x1c216e => Some (2,
	Move (V_TEMP 0x25100) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25100))) (
		Jmp (Word 0x1c2131 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c2170: MOVUPS XMM2,xmmword ptr [RSI + 0x20] *)
(*    1843568: MOVUPS XMM2,xmmword ptr [RSI + 0x20] *)
| 0x1c2170 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM2 (Concat (Extract 255 32 (Var R_YMM2)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM2 (Concat (Extract 255 64 (Var R_YMM2)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM2)))) $;
	Move R_YMM2 (Concat (Extract 255 96 (Var R_YMM2)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM2)))) $;
	Move R_YMM2 (Concat (Extract 255 128 (Var R_YMM2)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM2))))
)

(* 0x001c2174: MOVUPS XMM3,xmmword ptr [RSI + 0x30] *)
(*    1843572: MOVUPS XMM3,xmmword ptr [RSI + 0x30] *)
| 0x1c2174 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x30 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM3 (Concat (Extract 255 32 (Var R_YMM3)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM3 (Concat (Extract 255 64 (Var R_YMM3)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM3)))) $;
	Move R_YMM3 (Concat (Extract 255 96 (Var R_YMM3)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM3)))) $;
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM3))))
)

(* 0x001c2178: MOVUPS XMM4,xmmword ptr [RSI + RDX*0x1 + -0x10] *)
(*    1843576: MOVUPS XMM4,xmmword ptr [RSI + RDX*0x1 + -0x10] *)
| 0x1c2178 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffff0 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM4 (Concat (Extract 255 32 (Var R_YMM4)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM4 (Concat (Extract 255 64 (Var R_YMM4)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM4)))) $;
	Move R_YMM4 (Concat (Extract 255 96 (Var R_YMM4)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM4)))) $;
	Move R_YMM4 (Concat (Extract 255 128 (Var R_YMM4)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM4))))
)

(* 0x001c217d: MOVUPS XMM5,xmmword ptr [RSI + RDX*0x1 + -0x20] *)
(*    1843581: MOVUPS XMM5,xmmword ptr [RSI + RDX*0x1 + -0x20] *)
| 0x1c217d => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffe0 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM5 (Concat (Extract 255 32 (Var R_YMM5)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM5 (Concat (Extract 255 64 (Var R_YMM5)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM5)))) $;
	Move R_YMM5 (Concat (Extract 255 96 (Var R_YMM5)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM5)))) $;
	Move R_YMM5 (Concat (Extract 255 128 (Var R_YMM5)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM5))))
)

(* 0x001c2182: MOVUPS XMM6,xmmword ptr [RSI + RDX*0x1 + -0x30] *)
(*    1843586: MOVUPS XMM6,xmmword ptr [RSI + RDX*0x1 + -0x30] *)
| 0x1c2182 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffd0 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM6 (Concat (Extract 255 32 (Var R_YMM6)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM6 (Concat (Extract 255 64 (Var R_YMM6)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM6)))) $;
	Move R_YMM6 (Concat (Extract 255 96 (Var R_YMM6)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM6)))) $;
	Move R_YMM6 (Concat (Extract 255 128 (Var R_YMM6)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM6))))
)

(* 0x001c2187: MOVUPS XMM7,xmmword ptr [RSI + RDX*0x1 + -0x40] *)
(*    1843591: MOVUPS XMM7,xmmword ptr [RSI + RDX*0x1 + -0x40] *)
| 0x1c2187 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffc0 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM7 (Concat (Extract 255 32 (Var R_YMM7)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM7 (Concat (Extract 255 64 (Var R_YMM7)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM7)))) $;
	Move R_YMM7 (Concat (Extract 255 96 (Var R_YMM7)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM7)))) $;
	Move R_YMM7 (Concat (Extract 255 128 (Var R_YMM7)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM7))))
)

(* 0x001c218c: MOVUPS xmmword ptr [RDI],XMM0 *)
(*    1843596: MOVUPS xmmword ptr [RDI],XMM0 *)
| 0x1c218c => Some (3,
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDI) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c218f: MOVUPS xmmword ptr [RDI + 0x10],XMM1 *)
(*    1843599: MOVUPS xmmword ptr [RDI + 0x10],XMM1 *)
| 0x1c218f => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM1)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c2193: MOVUPS xmmword ptr [RDI + 0x20],XMM2 *)
(*    1843603: MOVUPS xmmword ptr [RDI + 0x20],XMM2 *)
| 0x1c2193 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM2)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c2197: MOVUPS xmmword ptr [RDI + 0x30],XMM3 *)
(*    1843607: MOVUPS xmmword ptr [RDI + 0x30],XMM3 *)
| 0x1c2197 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x30 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM3)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c219b: MOVUPS xmmword ptr [RDI + RDX*0x1 + -0x10],XMM4 *)
(*    1843611: MOVUPS xmmword ptr [RDI + RDX*0x1 + -0x10],XMM4 *)
| 0x1c219b => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffff0 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM4)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0xa100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c21a0: MOVUPS xmmword ptr [RDI + RDX*0x1 + -0x20],XMM5 *)
(*    1843616: MOVUPS xmmword ptr [RDI + RDX*0x1 + -0x20],XMM5 *)
| 0x1c21a0 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffe0 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM5)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0xa100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c21a5: MOVUPS xmmword ptr [RDI + RDX*0x1 + -0x30],XMM6 *)
(*    1843621: MOVUPS xmmword ptr [RDI + RDX*0x1 + -0x30],XMM6 *)
| 0x1c21a5 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffd0 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM6)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0xa100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c21aa: MOVUPS xmmword ptr [RDI + RDX*0x1 + -0x40],XMM7 *)
(*    1843626: MOVUPS xmmword ptr [RDI + RDX*0x1 + -0x40],XMM7 *)
| 0x1c21aa => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffc0 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM7)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0xa100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c21af: RET *)
(*    1843631: RET *)
| 0x1c21af => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001c21b0: MOV RCX,RDI *)
(*    1843632: MOV RCX,RDI *)
| 0x1c21b0 => Some (3,
	Move R_RCX (Var R_RDI)
)

(* 0x001c21b3: SUB RCX,RSI *)
(*    1843635: SUB RCX,RSI *)
| 0x1c21b3 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RCX) (Var R_RSI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RCX) (Var R_RSI)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RCX) (Var R_RSI)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RCX (BinOp OP_MINUS (Var R_RCX) (Var R_RSI)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c21b6: CMP RCX,RDX *)
(*    1843638: CMP RCX,RDX *)
| 0x1c21b6 => Some (3,
	Move (V_TEMP 0x7e000) (Var R_RCX) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7e000)) (Var R_RDX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e000)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RDX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RDX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7e200) (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RDX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e200)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c21b9: JC 0x001c2250 *)
(*    1843641: JC 0x001c2250 *)
| 0x1c21b9 => Some (6,
	If (Var R_CF) (
		Jmp (Word 0x1c2250 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c21bf: CMP RDX,qword ptr [0x0031f298] *)
(*    1843647: CMP RDX,qword ptr [0x0031f298] *)
| 0x1c21bf => Some (7,
	Move (V_TEMP 0x7ef00) (Load (Var V_MEM64) (Word 0x31f298 64) LittleE 8) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDX) (Var (V_TEMP 0x7ef00))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Var (V_TEMP 0x7ef00))) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Var (V_TEMP 0x7ef00))) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7ef00)) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7f100) (BinOp OP_MINUS (Var R_RDX) (Var (V_TEMP 0x7ef00))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7f100)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7f100)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7f100)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c21c6: JA 0x001c22e0 *)
(*    1843654: JA 0x001c22e0 *)
| 0x1c21c6 => Some (6,
	Move (V_TEMP 0x25200) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x25400) (BinOp OP_XOR (Var (V_TEMP 0x25200)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25400))) (
		Jmp (Word 0x1c22e0 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c21cc: LEA R8,[RCX + RDX*0x1] *)
(*    1843660: LEA R8,[RCX + RDX*0x1] *)
| 0x1c21cc => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RCX) (Var (V_TEMP 0x9300))) $;
	Move R_R8 (Var (V_TEMP 0x9500))
)

(* 0x001c21d0: XOR R8,RCX *)
(*    1843664: XOR R8,RCX *)
| 0x1c21d0 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_R8 (BinOp OP_XOR (Var R_R8) (Var R_RCX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_R8) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_R8) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_R8) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c21d3: SHR R8,0x3f *)
(*    1843667: SHR R8,0x3f *)
| 0x1c21d3 => Some (4,
	Move (V_TEMP 0xe2200) (BinOp OP_AND (Word 0x3f 32) (Word 0x3f 32)) $;
	Move (V_TEMP 0xe2300) (Var R_R8) $;
	Move R_R8 (BinOp OP_RSHIFT (Var R_R8) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xe2200)))) $;
	Move (V_TEMP 0x5ed00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xe2200)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5ee00) (BinOp OP_MINUS (Var (V_TEMP 0xe2200)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5ef00) (BinOp OP_RSHIFT (Var (V_TEMP 0xe2300)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x5ee00)))) $;
	Move (V_TEMP 0x5f000) (BinOp OP_AND (Var (V_TEMP 0x5ef00)) (Word 0x1 64)) $;
	Move (V_TEMP 0x5f200) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5f000)) (Word 0x0 64))) $;
	Move (V_TEMP 0x5f300) (BinOp OP_XOR (Var (V_TEMP 0x5ed00)) (Word 1 8)) $;
	Move (V_TEMP 0x5f400) (BinOp OP_AND (Var (V_TEMP 0x5f300)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5f500) (BinOp OP_AND (Var (V_TEMP 0x5ed00)) (Var (V_TEMP 0x5f200))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5f400)) (Var (V_TEMP 0x5f500)))) $;
	Move (V_TEMP 0x5f800) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe2200)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5fa00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe2300)) (Word 0x0 64))) $;
	Move (V_TEMP 0x5fb00) (BinOp OP_XOR (Var (V_TEMP 0x5f800)) (Word 1 8)) $;
	Move (V_TEMP 0x5fc00) (BinOp OP_AND (Var (V_TEMP 0x5fb00)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5fd00) (BinOp OP_AND (Var (V_TEMP 0x5f800)) (Var (V_TEMP 0x5fa00))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5fc00)) (Var (V_TEMP 0x5fd00)))) $;
	Move (V_TEMP 0x58800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xe2200)) (Word 0x0 32))) $;
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_R8) (Word 0x0 64))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_R8) (Word 0x0 64))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Var R_R8) (Word 0xff 64)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0x001c21d7: AND ECX,0xf00 *)
(*    1843671: AND ECX,0xf00 *)
| 0x1c21d7 => Some (6,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xf00 32))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c21dd: ADD ECX,R8D *)
(*    1843677: ADD ECX,R8D *)
| 0x1c21dd => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_RCX)) (Extract 31 0 (Var R_R8))) (Extract 31 0 (Var R_RCX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RCX)) (Extract 31 0 (Var R_R8))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_R8)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RCX)) (Extract 31 0 (Var R_R8)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c21e0: JZ 0x001c2255 *)
(*    1843680: JZ 0x001c2255 *)
| 0x1c21e0 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x1c2255 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c21e2: MOVUPS XMM5,xmmword ptr [RSI + RDX*0x1 + -0x10] *)
(*    1843682: MOVUPS XMM5,xmmword ptr [RSI + RDX*0x1 + -0x10] *)
| 0x1c21e2 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffff0 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM5 (Concat (Extract 255 32 (Var R_YMM5)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM5 (Concat (Extract 255 64 (Var R_YMM5)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM5)))) $;
	Move R_YMM5 (Concat (Extract 255 96 (Var R_YMM5)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM5)))) $;
	Move R_YMM5 (Concat (Extract 255 128 (Var R_YMM5)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM5))))
)

(* 0x001c21e7: MOVUPS XMM6,xmmword ptr [RSI + RDX*0x1 + -0x20] *)
(*    1843687: MOVUPS XMM6,xmmword ptr [RSI + RDX*0x1 + -0x20] *)
| 0x1c21e7 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffe0 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM6 (Concat (Extract 255 32 (Var R_YMM6)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM6 (Concat (Extract 255 64 (Var R_YMM6)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM6)))) $;
	Move R_YMM6 (Concat (Extract 255 96 (Var R_YMM6)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM6)))) $;
	Move R_YMM6 (Concat (Extract 255 128 (Var R_YMM6)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM6))))
)

(* 0x001c21ec: MOV RCX,RDI *)
(*    1843692: MOV RCX,RDI *)
| 0x1c21ec => Some (3,
	Move R_RCX (Var R_RDI)
)

(* 0x001c21ef: OR RDI,0xf *)
(*    1843695: OR RDI,0xf *)
| 0x1c21ef => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RDI (BinOp OP_OR (Var R_RDI) (Word 0xf 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c21f3: MOVUPS XMM7,xmmword ptr [RSI + RDX*0x1 + -0x30] *)
(*    1843699: MOVUPS XMM7,xmmword ptr [RSI + RDX*0x1 + -0x30] *)
| 0x1c21f3 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffd0 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM7 (Concat (Extract 255 32 (Var R_YMM7)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM7 (Concat (Extract 255 64 (Var R_YMM7)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM7)))) $;
	Move R_YMM7 (Concat (Extract 255 96 (Var R_YMM7)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM7)))) $;
	Move R_YMM7 (Concat (Extract 255 128 (Var R_YMM7)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM7))))
)

(* 0x001c21f8: MOVUPS XMM8,xmmword ptr [RSI + RDX*0x1 + -0x40] *)
(*    1843704: MOVUPS XMM8,xmmword ptr [RSI + RDX*0x1 + -0x40] *)
| 0x1c21f8 => Some (6,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffc0 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM8 (Concat (Extract 255 32 (Var R_YMM8)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM8 (Concat (Extract 255 64 (Var R_YMM8)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM8)))) $;
	Move R_YMM8 (Concat (Extract 255 96 (Var R_YMM8)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM8)))) $;
	Move R_YMM8 (Concat (Extract 255 128 (Var R_YMM8)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM8))))
)

(* 0x001c21fe: SUB RSI,RCX *)
(*    1843710: SUB RSI,RCX *)
| 0x1c21fe => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RSI) (Var R_RCX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RSI) (Var R_RCX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RSI) (Var R_RCX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSI (BinOp OP_MINUS (Var R_RSI) (Var R_RCX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RSI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RSI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RSI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c2201: INC RDI *)
(*    1843713: INC RDI *)
| 0x1c2201 => Some (3,
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDI) (Word 0x1 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_PLUS (Var R_RDI) (Word 0x1 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c2204: ADD RSI,RDI *)
(*    1843716: ADD RSI,RDI *)
| 0x1c2204 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RSI) (Var R_RDI)) (Var R_RSI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RSI) (Var R_RDI)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSI (BinOp OP_PLUS (Var R_RSI) (Var R_RDI)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RSI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RSI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RSI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c2207: LEA RDX,[RCX + RDX*0x1 + -0x40] *)
(*    1843719: LEA RDX,[RCX + RDX*0x1 + -0x40] *)
| 0x1c2207 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffc0 64) (Var R_RCX)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move R_RDX (Var (V_TEMP 0xa100))
)

(* 0x001c220c: NOP dword ptr [RAX] *)
(*    1843724: NOP dword ptr [RAX] *)
| 0x1c220c => Some (4,
	Nop
)

(* 0x001c2210: MOVUPS XMM1,xmmword ptr [RSI] *)
(*    1843728: MOVUPS XMM1,xmmword ptr [RSI] *)
| 0x1c2210 => Some (3,
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var R_RSI) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM1 (Concat (Extract 255 32 (Var R_YMM1)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM1 (Concat (Extract 255 64 (Var R_YMM1)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 96 (Var R_YMM1)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM1))))
)

(* 0x001c2213: MOVUPS XMM2,xmmword ptr [RSI + 0x10] *)
(*    1843731: MOVUPS XMM2,xmmword ptr [RSI + 0x10] *)
| 0x1c2213 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x10 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM2 (Concat (Extract 255 32 (Var R_YMM2)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM2 (Concat (Extract 255 64 (Var R_YMM2)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM2)))) $;
	Move R_YMM2 (Concat (Extract 255 96 (Var R_YMM2)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM2)))) $;
	Move R_YMM2 (Concat (Extract 255 128 (Var R_YMM2)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM2))))
)

(* 0x001c2217: MOVUPS XMM3,xmmword ptr [RSI + 0x20] *)
(*    1843735: MOVUPS XMM3,xmmword ptr [RSI + 0x20] *)
| 0x1c2217 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM3 (Concat (Extract 255 32 (Var R_YMM3)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM3 (Concat (Extract 255 64 (Var R_YMM3)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM3)))) $;
	Move R_YMM3 (Concat (Extract 255 96 (Var R_YMM3)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM3)))) $;
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM3))))
)

(* 0x001c221b: MOVUPS XMM4,xmmword ptr [RSI + 0x30] *)
(*    1843739: MOVUPS XMM4,xmmword ptr [RSI + 0x30] *)
| 0x1c221b => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x30 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM4 (Concat (Extract 255 32 (Var R_YMM4)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM4 (Concat (Extract 255 64 (Var R_YMM4)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM4)))) $;
	Move R_YMM4 (Concat (Extract 255 96 (Var R_YMM4)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM4)))) $;
	Move R_YMM4 (Concat (Extract 255 128 (Var R_YMM4)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM4))))
)

(* 0x001c221f: SUB RSI,-0x40 *)
(*    1843743: SUB RSI,-0x40 *)
| 0x1c221f => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RSI) (Word 0xffffffffffffffc0 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RSI) (Word 0xffffffffffffffc0 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RSI) (Word 0xffffffffffffffc0 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xffffffffffffffc0 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSI (BinOp OP_MINUS (Var R_RSI) (Word 0xffffffffffffffc0 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RSI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RSI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RSI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c2223: MOVAPS xmmword ptr [RDI],XMM1 *)
(*    1843747: MOVAPS xmmword ptr [RDI],XMM1 *)
| 0x1c2223 => Some (3,
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM1)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDI) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c2226: MOVAPS xmmword ptr [RDI + 0x10],XMM2 *)
(*    1843750: MOVAPS xmmword ptr [RDI + 0x10],XMM2 *)
| 0x1c2226 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM2)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c222a: MOVAPS xmmword ptr [RDI + 0x20],XMM3 *)
(*    1843754: MOVAPS xmmword ptr [RDI + 0x20],XMM3 *)
| 0x1c222a => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM3)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c222e: MOVAPS xmmword ptr [RDI + 0x30],XMM4 *)
(*    1843758: MOVAPS xmmword ptr [RDI + 0x30],XMM4 *)
| 0x1c222e => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x30 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM4)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c2232: SUB RDI,-0x40 *)
(*    1843762: SUB RDI,-0x40 *)
| 0x1c2232 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDI) (Word 0xffffffffffffffc0 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDI) (Word 0xffffffffffffffc0 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDI) (Word 0xffffffffffffffc0 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xffffffffffffffc0 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_MINUS (Var R_RDI) (Word 0xffffffffffffffc0 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c2236: CMP RDX,RDI *)
(*    1843766: CMP RDX,RDI *)
| 0x1c2236 => Some (3,
	Move (V_TEMP 0x7e000) (Var R_RDX) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7e000)) (Var R_RDI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e000)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RDI)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RDI)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7e200) (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RDI)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e200)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c2239: JA 0x001c2210 *)
(*    1843769: JA 0x001c2210 *)
| 0x1c2239 => Some (2,
	Move (V_TEMP 0x25200) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x25400) (BinOp OP_XOR (Var (V_TEMP 0x25200)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25400))) (
		Jmp (Word 0x1c2210 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c223b: MOVUPS xmmword ptr [RDX + 0x30],XMM5 *)
(*    1843771: MOVUPS xmmword ptr [RDX + 0x30],XMM5 *)
| 0x1c223b => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x30 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM5)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c223f: MOVUPS xmmword ptr [RDX + 0x20],XMM6 *)
(*    1843775: MOVUPS xmmword ptr [RDX + 0x20],XMM6 *)
| 0x1c223f => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x20 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM6)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c2243: MOVUPS xmmword ptr [RDX + 0x10],XMM7 *)
(*    1843779: MOVUPS xmmword ptr [RDX + 0x10],XMM7 *)
| 0x1c2243 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x10 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM7)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c2247: MOVUPS xmmword ptr [RDX],XMM8 *)
(*    1843783: MOVUPS xmmword ptr [RDX],XMM8 *)
| 0x1c2247 => Some (4,
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM8)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDX) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c224b: MOVUPS xmmword ptr [RCX],XMM0 *)
(*    1843787: MOVUPS xmmword ptr [RCX],XMM0 *)
| 0x1c224b => Some (3,
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RCX) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c224e: RET *)
(*    1843790: RET *)
| 0x1c224e => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001c2250: TEST RCX,RCX *)
(*    1843792: TEST RCX,RCX *)
| 0x1c2250 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5d00) (BinOp OP_AND (Var R_RCX) (Var R_RCX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5d00)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c2253: JZ 0x001c224e *)
(*    1843795: JZ 0x001c224e *)
| 0x1c2253 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x1c224e 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c2255: MOVUPS XMM5,xmmword ptr [RSI + 0x10] *)
(*    1843797: MOVUPS XMM5,xmmword ptr [RSI + 0x10] *)
| 0x1c2255 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x10 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM5 (Concat (Extract 255 32 (Var R_YMM5)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM5 (Concat (Extract 255 64 (Var R_YMM5)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM5)))) $;
	Move R_YMM5 (Concat (Extract 255 96 (Var R_YMM5)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM5)))) $;
	Move R_YMM5 (Concat (Extract 255 128 (Var R_YMM5)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM5))))
)

(* 0x001c2259: MOVUPS XMM6,xmmword ptr [RSI + 0x20] *)
(*    1843801: MOVUPS XMM6,xmmword ptr [RSI + 0x20] *)
| 0x1c2259 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM6 (Concat (Extract 255 32 (Var R_YMM6)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM6 (Concat (Extract 255 64 (Var R_YMM6)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM6)))) $;
	Move R_YMM6 (Concat (Extract 255 96 (Var R_YMM6)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM6)))) $;
	Move R_YMM6 (Concat (Extract 255 128 (Var R_YMM6)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM6))))
)

(* 0x001c225d: LEA RCX,[RDI + RDX*0x1 + -0x41] *)
(*    1843805: LEA RCX,[RDI + RDX*0x1 + -0x41] *)
| 0x1c225d => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffbf 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move R_RCX (Var (V_TEMP 0xa100))
)

(* 0x001c2262: MOVUPS XMM7,xmmword ptr [RSI + 0x30] *)
(*    1843810: MOVUPS XMM7,xmmword ptr [RSI + 0x30] *)
| 0x1c2262 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x30 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM7 (Concat (Extract 255 32 (Var R_YMM7)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM7 (Concat (Extract 255 64 (Var R_YMM7)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM7)))) $;
	Move R_YMM7 (Concat (Extract 255 96 (Var R_YMM7)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM7)))) $;
	Move R_YMM7 (Concat (Extract 255 128 (Var R_YMM7)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM7))))
)

(* 0x001c2266: MOVUPS XMM8,xmmword ptr [RSI + RDX*0x1 + -0x10] *)
(*    1843814: MOVUPS XMM8,xmmword ptr [RSI + RDX*0x1 + -0x10] *)
| 0x1c2266 => Some (6,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffff0 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM8 (Concat (Extract 255 32 (Var R_YMM8)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM8 (Concat (Extract 255 64 (Var R_YMM8)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM8)))) $;
	Move R_YMM8 (Concat (Extract 255 96 (Var R_YMM8)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM8)))) $;
	Move R_YMM8 (Concat (Extract 255 128 (Var R_YMM8)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM8))))
)

(* 0x001c226c: SUB RSI,RDI *)
(*    1843820: SUB RSI,RDI *)
| 0x1c226c => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RSI) (Var R_RDI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RSI) (Var R_RDI)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RSI) (Var R_RDI)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSI (BinOp OP_MINUS (Var R_RSI) (Var R_RDI)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RSI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RSI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RSI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c226f: AND RCX,-0x10 *)
(*    1843823: AND RCX,-0x10 *)
| 0x1c226f => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RCX (BinOp OP_AND (Var R_RCX) (Word 0xfffffffffffffff0 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c2273: ADD RSI,RCX *)
(*    1843827: ADD RSI,RCX *)
| 0x1c2273 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RSI) (Var R_RCX)) (Var R_RSI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RSI) (Var R_RCX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSI (BinOp OP_PLUS (Var R_RSI) (Var R_RCX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RSI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RSI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RSI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c2276: NOP word ptr CS:[RAX + RAX*0x1] *)
(*    1843830: NOP word ptr CS:[RAX + RAX*0x1] *)
| 0x1c2276 => Some (10,
	Move (V_TEMP 0xab00) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xad00) (BinOp OP_PLUS (Var R_RAX) (Var (V_TEMP 0xab00)))
)

(* 0x001c2280: MOVUPS XMM1,xmmword ptr [RSI + 0x30] *)
(*    1843840: MOVUPS XMM1,xmmword ptr [RSI + 0x30] *)
| 0x1c2280 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x30 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM1 (Concat (Extract 255 32 (Var R_YMM1)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM1 (Concat (Extract 255 64 (Var R_YMM1)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 96 (Var R_YMM1)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM1))))
)

(* 0x001c2284: MOVUPS XMM2,xmmword ptr [RSI + 0x20] *)
(*    1843844: MOVUPS XMM2,xmmword ptr [RSI + 0x20] *)
| 0x1c2284 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM2 (Concat (Extract 255 32 (Var R_YMM2)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM2 (Concat (Extract 255 64 (Var R_YMM2)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM2)))) $;
	Move R_YMM2 (Concat (Extract 255 96 (Var R_YMM2)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM2)))) $;
	Move R_YMM2 (Concat (Extract 255 128 (Var R_YMM2)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM2))))
)

(* 0x001c2288: MOVUPS XMM3,xmmword ptr [RSI + 0x10] *)
(*    1843848: MOVUPS XMM3,xmmword ptr [RSI + 0x10] *)
| 0x1c2288 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x10 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM3 (Concat (Extract 255 32 (Var R_YMM3)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM3 (Concat (Extract 255 64 (Var R_YMM3)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM3)))) $;
	Move R_YMM3 (Concat (Extract 255 96 (Var R_YMM3)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM3)))) $;
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM3))))
)

(* 0x001c228c: MOVUPS XMM4,xmmword ptr [RSI] *)
(*    1843852: MOVUPS XMM4,xmmword ptr [RSI] *)
| 0x1c228c => Some (3,
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var R_RSI) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM4 (Concat (Extract 255 32 (Var R_YMM4)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM4 (Concat (Extract 255 64 (Var R_YMM4)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM4)))) $;
	Move R_YMM4 (Concat (Extract 255 96 (Var R_YMM4)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM4)))) $;
	Move R_YMM4 (Concat (Extract 255 128 (Var R_YMM4)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM4))))
)

(* 0x001c228f: ADD RSI,-0x40 *)
(*    1843855: ADD RSI,-0x40 *)
| 0x1c228f => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RSI) (Word 0xffffffffffffffc0 64)) (Var R_RSI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RSI) (Word 0xffffffffffffffc0 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xffffffffffffffc0 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSI (BinOp OP_PLUS (Var R_RSI) (Word 0xffffffffffffffc0 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RSI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RSI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RSI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c2293: MOVAPS xmmword ptr [RCX + 0x30],XMM1 *)
(*    1843859: MOVAPS xmmword ptr [RCX + 0x30],XMM1 *)
| 0x1c2293 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RCX) (Word 0x30 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM1)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c2297: MOVAPS xmmword ptr [RCX + 0x20],XMM2 *)
(*    1843863: MOVAPS xmmword ptr [RCX + 0x20],XMM2 *)
| 0x1c2297 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RCX) (Word 0x20 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM2)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c229b: MOVAPS xmmword ptr [RCX + 0x10],XMM3 *)
(*    1843867: MOVAPS xmmword ptr [RCX + 0x10],XMM3 *)
| 0x1c229b => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RCX) (Word 0x10 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM3)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c229f: MOVAPS xmmword ptr [RCX],XMM4 *)
(*    1843871: MOVAPS xmmword ptr [RCX],XMM4 *)
| 0x1c229f => Some (3,
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM4)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RCX) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c22a2: ADD RCX,-0x40 *)
(*    1843874: ADD RCX,-0x40 *)
| 0x1c22a2 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RCX) (Word 0xffffffffffffffc0 64)) (Var R_RCX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RCX) (Word 0xffffffffffffffc0 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xffffffffffffffc0 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RCX (BinOp OP_PLUS (Var R_RCX) (Word 0xffffffffffffffc0 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c22a6: CMP RDI,RCX *)
(*    1843878: CMP RDI,RCX *)
| 0x1c22a6 => Some (3,
	Move (V_TEMP 0x7e000) (Var R_RDI) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7e000)) (Var R_RCX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e000)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RCX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RCX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7e200) (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RCX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e200)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c22a9: JC 0x001c2280 *)
(*    1843881: JC 0x001c2280 *)
| 0x1c22a9 => Some (2,
	If (Var R_CF) (
		Jmp (Word 0x1c2280 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c22ab: MOVUPS xmmword ptr [RDI],XMM0 *)
(*    1843883: MOVUPS xmmword ptr [RDI],XMM0 *)
| 0x1c22ab => Some (3,
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDI) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c22ae: MOVUPS xmmword ptr [RDI + 0x10],XMM5 *)
(*    1843886: MOVUPS xmmword ptr [RDI + 0x10],XMM5 *)
| 0x1c22ae => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM5)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c22b2: MOVUPS xmmword ptr [RDI + 0x20],XMM6 *)
(*    1843890: MOVUPS xmmword ptr [RDI + 0x20],XMM6 *)
| 0x1c22b2 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM6)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c22b6: MOVUPS xmmword ptr [RDI + 0x30],XMM7 *)
(*    1843894: MOVUPS xmmword ptr [RDI + 0x30],XMM7 *)
| 0x1c22b6 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x30 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM7)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c22ba: MOVUPS xmmword ptr [RDX + RDI*0x1 + -0x10],XMM8 *)
(*    1843898: MOVUPS xmmword ptr [RDX + RDI*0x1 + -0x10],XMM8 *)
| 0x1c22ba => Some (6,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffff0 64) (Var R_RDX)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDI) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM8)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0xa100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c22c0: RET *)
(*    1843904: RET *)
| 0x1c22c0 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001c22c1: MOV RCX,RDI *)
(*    1843905: MOV RCX,RDI *)
| 0x1c22c1 => Some (3,
	Move R_RCX (Var R_RDI)
)

(* 0x001c22c4: SUB RCX,RSI *)
(*    1843908: SUB RCX,RSI *)
| 0x1c22c4 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RCX) (Var R_RSI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RCX) (Var R_RSI)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RCX) (Var R_RSI)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RCX (BinOp OP_MINUS (Var R_RCX) (Var R_RSI)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c22c7: CMP RCX,RDX *)
(*    1843911: CMP RCX,RDX *)
| 0x1c22c7 => Some (3,
	Move (V_TEMP 0x7e000) (Var R_RCX) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7e000)) (Var R_RDX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e000)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RDX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RDX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7e200) (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RDX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e200)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c22ca: JC 0x001c2250 *)
(*    1843914: JC 0x001c2250 *)
| 0x1c22ca => Some (2,
	If (Var R_CF) (
		Jmp (Word 0x1c2250 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c22cc: CMP RDX,qword ptr [0x0031f288] *)
(*    1843916: CMP RDX,qword ptr [0x0031f288] *)
| 0x1c22cc => Some (7,
	Move (V_TEMP 0x7ef00) (Load (Var V_MEM64) (Word 0x31f288 64) LittleE 8) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDX) (Var (V_TEMP 0x7ef00))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Var (V_TEMP 0x7ef00))) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Var (V_TEMP 0x7ef00))) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7ef00)) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7f100) (BinOp OP_MINUS (Var R_RDX) (Var (V_TEMP 0x7ef00))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7f100)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7f100)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7f100)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c22d3: JNC 0x001c22e0 *)
(*    1843923: JNC 0x001c22e0 *)
| 0x1c22d3 => Some (2,
	Move (V_TEMP 0x24d00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24d00))) (
		Jmp (Word 0x1c22e0 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c22d5: MOV RCX,RDX *)
(*    1843925: MOV RCX,RDX *)
| 0x1c22d5 => Some (3,
	Move R_RCX (Var R_RDX)
)

(* 0x001c22d8: MOVSB.REP RDI,RSI *)
(*    1843928: MOVSB.REP RDI,RSI *)
| 0x1c22d8 => Some (2,
	Move (V_TEMP 0x26800) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x26800))) (
		Jmp (Word 0x1c22da 64)
	) (* else *) (
		Nop
	) $;
	Move R_RCX (BinOp OP_MINUS (Var R_RCX) (Word 0x1 64)) $;
	Move (V_TEMP 0x22300) (Var R_RDI) $;
	Move (V_TEMP 0x22400) (BinOp OP_PLUS (Var R_RDI) (Word 0x1 64)) $;
	Move (V_TEMP 0x22500) (Cast CAST_UNSIGNED 64 (Cast CAST_UNSIGNED 8 (Var R_DF))) $;
	Move (V_TEMP 0x22600) (BinOp OP_TIMES (Word 0x2 64) (Var (V_TEMP 0x22500))) $;
	Move R_RDI (BinOp OP_MINUS (Var (V_TEMP 0x22400)) (Var (V_TEMP 0x22600))) $;
	Move (V_TEMP 0x20b00) (Var R_RSI) $;
	Move (V_TEMP 0x20c00) (BinOp OP_PLUS (Var R_RSI) (Word 0x1 64)) $;
	Move (V_TEMP 0x20d00) (Cast CAST_UNSIGNED 64 (Cast CAST_UNSIGNED 8 (Var R_DF))) $;
	Move (V_TEMP 0x20e00) (BinOp OP_TIMES (Word 0x2 64) (Var (V_TEMP 0x20d00))) $;
	Move R_RSI (BinOp OP_MINUS (Var (V_TEMP 0x20c00)) (Var (V_TEMP 0x20e00))) $;
	Move (V_TEMP 0x21000) (Load (Var V_MEM64) (Var (V_TEMP 0x20b00)) LittleE 1) $;
	Move (V_TEMP 0x22800) (Var (V_TEMP 0x21000)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x22300)) (Var (V_TEMP 0x22800)) LittleE 1) $;
	Jmp (Word 0x1c22d8 64)
)

(* 0x001c22da: RET *)
(*    1843930: RET *)
| 0x1c22da => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001c22e0: MOV R11,qword ptr [0x0031f298] *)
(*    1843936: MOV R11,qword ptr [0x0031f298] *)
| 0x1c22e0 => Some (7,
	Move R_R11 (Load (Var V_MEM64) (Word 0x31f298 64) LittleE 8)
)

(* 0x001c22e7: CMP RDX,R11 *)
(*    1843943: CMP RDX,R11 *)
| 0x1c22e7 => Some (3,
	Move (V_TEMP 0x7e000) (Var R_RDX) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7e000)) (Var R_R11)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e000)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_R11)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_R11)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R11) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7e200) (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_R11)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e200)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c22ea: JC 0x001c21cc *)
(*    1843946: JC 0x001c21cc *)
| 0x1c22ea => Some (6,
	If (Var R_CF) (
		Jmp (Word 0x1c21cc 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c22f0: NEG RCX *)
(*    1843952: NEG RCX *)
| 0x1c22f0 => Some (3,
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

(* 0x001c22f3: CMP RDX,RCX *)
(*    1843955: CMP RDX,RCX *)
| 0x1c22f3 => Some (3,
	Move (V_TEMP 0x7e000) (Var R_RDX) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7e000)) (Var R_RCX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e000)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RCX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RCX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7e200) (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RCX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e200)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c22f6: JA 0x001c21e2 *)
(*    1843958: JA 0x001c21e2 *)
| 0x1c22f6 => Some (6,
	Move (V_TEMP 0x25200) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x25400) (BinOp OP_XOR (Var (V_TEMP 0x25200)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25400))) (
		Jmp (Word 0x1c21e2 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c22fc: MOVUPS XMM1,xmmword ptr [RSI + 0x10] *)
(*    1843964: MOVUPS XMM1,xmmword ptr [RSI + 0x10] *)
| 0x1c22fc => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x10 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM1 (Concat (Extract 255 32 (Var R_YMM1)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM1 (Concat (Extract 255 64 (Var R_YMM1)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 96 (Var R_YMM1)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM1))))
)

(* 0x001c2300: MOVUPS XMM2,xmmword ptr [RSI + 0x20] *)
(*    1843968: MOVUPS XMM2,xmmword ptr [RSI + 0x20] *)
| 0x1c2300 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM2 (Concat (Extract 255 32 (Var R_YMM2)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM2 (Concat (Extract 255 64 (Var R_YMM2)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM2)))) $;
	Move R_YMM2 (Concat (Extract 255 96 (Var R_YMM2)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM2)))) $;
	Move R_YMM2 (Concat (Extract 255 128 (Var R_YMM2)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM2))))
)

(* 0x001c2304: MOVUPS XMM3,xmmword ptr [RSI + 0x30] *)
(*    1843972: MOVUPS XMM3,xmmword ptr [RSI + 0x30] *)
| 0x1c2304 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x30 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM3 (Concat (Extract 255 32 (Var R_YMM3)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM3 (Concat (Extract 255 64 (Var R_YMM3)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM3)))) $;
	Move R_YMM3 (Concat (Extract 255 96 (Var R_YMM3)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM3)))) $;
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM3))))
)

(* 0x001c2308: MOVUPS xmmword ptr [RDI],XMM0 *)
(*    1843976: MOVUPS xmmword ptr [RDI],XMM0 *)
| 0x1c2308 => Some (3,
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDI) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c230b: MOVUPS xmmword ptr [RDI + 0x10],XMM1 *)
(*    1843979: MOVUPS xmmword ptr [RDI + 0x10],XMM1 *)
| 0x1c230b => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM1)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c230f: MOVUPS xmmword ptr [RDI + 0x20],XMM2 *)
(*    1843983: MOVUPS xmmword ptr [RDI + 0x20],XMM2 *)
| 0x1c230f => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM2)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c2313: MOVUPS xmmword ptr [RDI + 0x30],XMM3 *)
(*    1843987: MOVUPS xmmword ptr [RDI + 0x30],XMM3 *)
| 0x1c2313 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x30 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM3)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c2317: MOV R8,RDI *)
(*    1843991: MOV R8,RDI *)
| 0x1c2317 => Some (3,
	Move R_R8 (Var R_RDI)
)

(* 0x001c231a: AND R8,0x3f *)
(*    1843994: AND R8,0x3f *)
| 0x1c231a => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_R8 (BinOp OP_AND (Var R_R8) (Word 0x3f 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_R8) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_R8) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_R8) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c231e: SUB R8,0x40 *)
(*    1843998: SUB R8,0x40 *)
| 0x1c231e => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_R8) (Word 0x40 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R8) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R8) (Word 0x40 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R8) (Word 0x40 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x40 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_R8 (BinOp OP_MINUS (Var R_R8) (Word 0x40 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_R8) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_R8) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_R8) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c2322: SUB RSI,R8 *)
(*    1844002: SUB RSI,R8 *)
| 0x1c2322 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RSI) (Var R_R8)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RSI) (Var R_R8)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RSI) (Var R_R8)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R8) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSI (BinOp OP_MINUS (Var R_RSI) (Var R_R8)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RSI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RSI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RSI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c2325: SUB RDI,R8 *)
(*    1844005: SUB RDI,R8 *)
| 0x1c2325 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDI) (Var R_R8)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDI) (Var R_R8)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDI) (Var R_R8)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R8) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_MINUS (Var R_RDI) (Var R_R8)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c2328: ADD RDX,R8 *)
(*    1844008: ADD RDX,R8 *)
| 0x1c2328 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDX) (Var R_R8)) (Var R_RDX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDX) (Var R_R8)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R8) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDX (BinOp OP_PLUS (Var R_RDX) (Var R_R8)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c232b: NOT ECX *)
(*    1844011: NOT ECX *)
| 0x1c232b => Some (2,
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (UnOp OP_NOT (Extract 31 0 (Var R_RCX)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x001c232d: MOV R10,RDX *)
(*    1844013: MOV R10,RDX *)
| 0x1c232d => Some (3,
	Move R_R10 (Var R_RDX)
)

(* 0x001c2330: TEST ECX,0xf80 *)
(*    1844016: TEST ECX,0xf80 *)
| 0x1c2330 => Some (6,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5300) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xf80 32)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5300)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5300)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5300)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c2336: JZ 0x001c2470 *)
(*    1844022: JZ 0x001c2470 *)
| 0x1c2336 => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0x1c2470 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c233c: SHL R11,0x4 *)
(*    1844028: SHL R11,0x4 *)
| 0x1c233c => Some (4,
	Move (V_TEMP 0xda300) (BinOp OP_AND (Word 0x4 32) (Word 0x3f 32)) $;
	Move (V_TEMP 0xda400) (Var R_R11) $;
	Move R_R11 (BinOp OP_LSHIFT (Var R_R11) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xda300)))) $;
	Move (V_TEMP 0x5cb00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xda300)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5cc00) (BinOp OP_MINUS (Var (V_TEMP 0xda300)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5cd00) (BinOp OP_LSHIFT (Var (V_TEMP 0xda400)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x5cc00)))) $;
	Move (V_TEMP 0x5cf00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x5cd00)) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d000) (BinOp OP_XOR (Var (V_TEMP 0x5cb00)) (Word 1 8)) $;
	Move (V_TEMP 0x5d100) (BinOp OP_AND (Var (V_TEMP 0x5d000)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5d200) (BinOp OP_AND (Var (V_TEMP 0x5cb00)) (Var (V_TEMP 0x5cf00))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5d100)) (Var (V_TEMP 0x5d200)))) $;
	Move (V_TEMP 0x5d500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xda300)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5d600) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_R11) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d800) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Var (V_TEMP 0x5d600))) $;
	Move (V_TEMP 0x5d900) (BinOp OP_XOR (Var (V_TEMP 0x5d500)) (Word 1 8)) $;
	Move (V_TEMP 0x5da00) (BinOp OP_AND (Var (V_TEMP 0x5d900)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5db00) (BinOp OP_AND (Var (V_TEMP 0x5d500)) (Var (V_TEMP 0x5d800))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5da00)) (Var (V_TEMP 0x5db00)))) $;
	Move (V_TEMP 0x58800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xda300)) (Word 0x0 32))) $;
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_R11) (Word 0x0 64))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_R11) (Word 0x0 64))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Var R_R11) (Word 0xff 64)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0x001c2340: CMP RDX,R11 *)
(*    1844032: CMP RDX,R11 *)
| 0x1c2340 => Some (3,
	Move (V_TEMP 0x7e000) (Var R_RDX) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7e000)) (Var R_R11)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e000)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_R11)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_R11)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R11) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7e200) (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_R11)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e200)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c2343: JNC 0x001c2470 *)
(*    1844035: JNC 0x001c2470 *)
| 0x1c2343 => Some (6,
	Move (V_TEMP 0x24d00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24d00))) (
		Jmp (Word 0x1c2470 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c2349: AND EDX,0x1fff *)
(*    1844041: AND EDX,0x1fff *)
| 0x1c2349 => Some (6,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (BinOp OP_AND (Extract 31 0 (Var R_RDX)) (Word 0x1fff 32))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RDX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c234f: SHR R10,0xd *)
(*    1844047: SHR R10,0xd *)
| 0x1c234f => Some (4,
	Move (V_TEMP 0xe2200) (BinOp OP_AND (Word 0xd 32) (Word 0x3f 32)) $;
	Move (V_TEMP 0xe2300) (Var R_R10) $;
	Move R_R10 (BinOp OP_RSHIFT (Var R_R10) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xe2200)))) $;
	Move (V_TEMP 0x5ed00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xe2200)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5ee00) (BinOp OP_MINUS (Var (V_TEMP 0xe2200)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5ef00) (BinOp OP_RSHIFT (Var (V_TEMP 0xe2300)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x5ee00)))) $;
	Move (V_TEMP 0x5f000) (BinOp OP_AND (Var (V_TEMP 0x5ef00)) (Word 0x1 64)) $;
	Move (V_TEMP 0x5f200) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5f000)) (Word 0x0 64))) $;
	Move (V_TEMP 0x5f300) (BinOp OP_XOR (Var (V_TEMP 0x5ed00)) (Word 1 8)) $;
	Move (V_TEMP 0x5f400) (BinOp OP_AND (Var (V_TEMP 0x5f300)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5f500) (BinOp OP_AND (Var (V_TEMP 0x5ed00)) (Var (V_TEMP 0x5f200))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5f400)) (Var (V_TEMP 0x5f500)))) $;
	Move (V_TEMP 0x5f800) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe2200)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5fa00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe2300)) (Word 0x0 64))) $;
	Move (V_TEMP 0x5fb00) (BinOp OP_XOR (Var (V_TEMP 0x5f800)) (Word 1 8)) $;
	Move (V_TEMP 0x5fc00) (BinOp OP_AND (Var (V_TEMP 0x5fb00)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5fd00) (BinOp OP_AND (Var (V_TEMP 0x5f800)) (Var (V_TEMP 0x5fa00))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5fc00)) (Var (V_TEMP 0x5fd00)))) $;
	Move (V_TEMP 0x58800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xe2200)) (Word 0x0 32))) $;
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_R10) (Word 0x0 64))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_R10) (Word 0x0 64))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Var R_R10) (Word 0xff 64)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0x001c2353: NOP *)
(*    1844051: NOP *)
| 0x1c2353 => Some (2,
	Nop
)

(* 0x001c2355: NOP dword ptr CS:[RAX + RAX*0x1] *)
(*    1844053: NOP dword ptr CS:[RAX + RAX*0x1] *)
| 0x1c2355 => Some (11,
	Move (V_TEMP 0xab00) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xad00) (BinOp OP_PLUS (Var R_RAX) (Var (V_TEMP 0xab00)))
)

(* 0x001c2360: MOV ECX,0x40 *)
(*    1844064: MOV ECX,0x40 *)
| 0x1c2360 => Some (5,
	Move R_RCX (Word 0x40 64)
)

(* 0x001c2365: NOP dword ptr [RSI + 0x40] *)
(*    1844069: NOP dword ptr [RSI + 0x40] *)
| 0x1c2365 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x40 64))
)

(* 0x001c2369: NOP dword ptr [RSI + 0x80] *)
(*    1844073: NOP dword ptr [RSI + 0x80] *)
| 0x1c2369 => Some (7,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RSI) (Word 0x80 64))
)

(* 0x001c2370: NOP dword ptr [RSI + 0x1040] *)
(*    1844080: NOP dword ptr [RSI + 0x1040] *)
| 0x1c2370 => Some (7,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RSI) (Word 0x1040 64))
)

(* 0x001c2377: NOP dword ptr [RSI + 0x1080] *)
(*    1844087: NOP dword ptr [RSI + 0x1080] *)
| 0x1c2377 => Some (7,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RSI) (Word 0x1080 64))
)

(* 0x001c237e: MOVUPS XMM0,xmmword ptr [RSI] *)
(*    1844094: MOVUPS XMM0,xmmword ptr [RSI] *)
| 0x1c237e => Some (3,
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var R_RSI) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM0 (Concat (Extract 255 32 (Var R_YMM0)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM0 (Concat (Extract 255 64 (Var R_YMM0)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM0)))) $;
	Move R_YMM0 (Concat (Extract 255 96 (Var R_YMM0)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM0)))) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM0))))
)

(* 0x001c2381: MOVUPS XMM1,xmmword ptr [RSI + 0x10] *)
(*    1844097: MOVUPS XMM1,xmmword ptr [RSI + 0x10] *)
| 0x1c2381 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x10 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM1 (Concat (Extract 255 32 (Var R_YMM1)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM1 (Concat (Extract 255 64 (Var R_YMM1)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 96 (Var R_YMM1)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM1))))
)

(* 0x001c2385: MOVUPS XMM2,xmmword ptr [RSI + 0x20] *)
(*    1844101: MOVUPS XMM2,xmmword ptr [RSI + 0x20] *)
| 0x1c2385 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM2 (Concat (Extract 255 32 (Var R_YMM2)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM2 (Concat (Extract 255 64 (Var R_YMM2)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM2)))) $;
	Move R_YMM2 (Concat (Extract 255 96 (Var R_YMM2)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM2)))) $;
	Move R_YMM2 (Concat (Extract 255 128 (Var R_YMM2)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM2))))
)

(* 0x001c2389: MOVUPS XMM3,xmmword ptr [RSI + 0x30] *)
(*    1844105: MOVUPS XMM3,xmmword ptr [RSI + 0x30] *)
| 0x1c2389 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x30 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM3 (Concat (Extract 255 32 (Var R_YMM3)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM3 (Concat (Extract 255 64 (Var R_YMM3)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM3)))) $;
	Move R_YMM3 (Concat (Extract 255 96 (Var R_YMM3)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM3)))) $;
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM3))))
)

(* 0x001c238d: MOVUPS XMM4,xmmword ptr [RSI + 0x1000] *)
(*    1844109: MOVUPS XMM4,xmmword ptr [RSI + 0x1000] *)
| 0x1c238d => Some (7,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RSI) (Word 0x1000 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x9100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM4 (Concat (Extract 255 32 (Var R_YMM4)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM4 (Concat (Extract 255 64 (Var R_YMM4)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM4)))) $;
	Move R_YMM4 (Concat (Extract 255 96 (Var R_YMM4)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM4)))) $;
	Move R_YMM4 (Concat (Extract 255 128 (Var R_YMM4)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM4))))
)

(* 0x001c2394: MOVUPS XMM5,xmmword ptr [RSI + 0x1010] *)
(*    1844116: MOVUPS XMM5,xmmword ptr [RSI + 0x1010] *)
| 0x1c2394 => Some (7,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RSI) (Word 0x1010 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x9100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM5 (Concat (Extract 255 32 (Var R_YMM5)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM5 (Concat (Extract 255 64 (Var R_YMM5)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM5)))) $;
	Move R_YMM5 (Concat (Extract 255 96 (Var R_YMM5)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM5)))) $;
	Move R_YMM5 (Concat (Extract 255 128 (Var R_YMM5)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM5))))
)

(* 0x001c239b: MOVUPS XMM6,xmmword ptr [RSI + 0x1020] *)
(*    1844123: MOVUPS XMM6,xmmword ptr [RSI + 0x1020] *)
| 0x1c239b => Some (7,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RSI) (Word 0x1020 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x9100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM6 (Concat (Extract 255 32 (Var R_YMM6)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM6 (Concat (Extract 255 64 (Var R_YMM6)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM6)))) $;
	Move R_YMM6 (Concat (Extract 255 96 (Var R_YMM6)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM6)))) $;
	Move R_YMM6 (Concat (Extract 255 128 (Var R_YMM6)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM6))))
)

(* 0x001c23a2: MOVUPS XMM7,xmmword ptr [RSI + 0x1030] *)
(*    1844130: MOVUPS XMM7,xmmword ptr [RSI + 0x1030] *)
| 0x1c23a2 => Some (7,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RSI) (Word 0x1030 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x9100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM7 (Concat (Extract 255 32 (Var R_YMM7)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM7 (Concat (Extract 255 64 (Var R_YMM7)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM7)))) $;
	Move R_YMM7 (Concat (Extract 255 96 (Var R_YMM7)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM7)))) $;
	Move R_YMM7 (Concat (Extract 255 128 (Var R_YMM7)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM7))))
)

(* 0x001c23a9: SUB RSI,-0x40 *)
(*    1844137: SUB RSI,-0x40 *)
| 0x1c23a9 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RSI) (Word 0xffffffffffffffc0 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RSI) (Word 0xffffffffffffffc0 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RSI) (Word 0xffffffffffffffc0 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xffffffffffffffc0 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSI (BinOp OP_MINUS (Var R_RSI) (Word 0xffffffffffffffc0 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RSI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RSI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RSI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c23ad: MOVNTDQ xmmword ptr [RDI],XMM0 *)
(*    1844141: MOVNTDQ xmmword ptr [RDI],XMM0 *)
| 0x1c23ad => Some (4,
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDI) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c23b1: MOVNTDQ xmmword ptr [RDI + 0x10],XMM1 *)
(*    1844145: MOVNTDQ xmmword ptr [RDI + 0x10],XMM1 *)
| 0x1c23b1 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM1)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c23b6: MOVNTDQ xmmword ptr [RDI + 0x20],XMM2 *)
(*    1844150: MOVNTDQ xmmword ptr [RDI + 0x20],XMM2 *)
| 0x1c23b6 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM2)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c23bb: MOVNTDQ xmmword ptr [RDI + 0x30],XMM3 *)
(*    1844155: MOVNTDQ xmmword ptr [RDI + 0x30],XMM3 *)
| 0x1c23bb => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x30 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM3)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c23c0: MOVNTDQ xmmword ptr [RDI + 0x1000],XMM4 *)
(*    1844160: MOVNTDQ xmmword ptr [RDI + 0x1000],XMM4 *)
| 0x1c23c0 => Some (8,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RDI) (Word 0x1000 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM4)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x9100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c23c8: MOVNTDQ xmmword ptr [RDI + 0x1010],XMM5 *)
(*    1844168: MOVNTDQ xmmword ptr [RDI + 0x1010],XMM5 *)
| 0x1c23c8 => Some (8,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RDI) (Word 0x1010 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM5)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x9100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c23d0: MOVNTDQ xmmword ptr [RDI + 0x1020],XMM6 *)
(*    1844176: MOVNTDQ xmmword ptr [RDI + 0x1020],XMM6 *)
| 0x1c23d0 => Some (8,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RDI) (Word 0x1020 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM6)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x9100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c23d8: MOVNTDQ xmmword ptr [RDI + 0x1030],XMM7 *)
(*    1844184: MOVNTDQ xmmword ptr [RDI + 0x1030],XMM7 *)
| 0x1c23d8 => Some (8,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RDI) (Word 0x1030 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM7)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x9100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c23e0: SUB RDI,-0x40 *)
(*    1844192: SUB RDI,-0x40 *)
| 0x1c23e0 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDI) (Word 0xffffffffffffffc0 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDI) (Word 0xffffffffffffffc0 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDI) (Word 0xffffffffffffffc0 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xffffffffffffffc0 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_MINUS (Var R_RDI) (Word 0xffffffffffffffc0 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c23e4: DEC ECX *)
(*    1844196: DEC ECX *)
| 0x1c23e4 => Some (2,
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RCX)) (Word 0x1 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RCX)) (Word 0x1 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RCX)) (Word 0x1 32))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c23e6: JNZ 0x001c2365 *)
(*    1844198: JNZ 0x001c2365 *)
| 0x1c23e6 => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x1c2365 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c23ec: ADD RDI,0x1000 *)
(*    1844204: ADD RDI,0x1000 *)
| 0x1c23ec => Some (7,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDI) (Word 0x1000 64)) (Var R_RDI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDI) (Word 0x1000 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1000 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_PLUS (Var R_RDI) (Word 0x1000 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c23f3: ADD RSI,0x1000 *)
(*    1844211: ADD RSI,0x1000 *)
| 0x1c23f3 => Some (7,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RSI) (Word 0x1000 64)) (Var R_RSI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RSI) (Word 0x1000 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1000 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSI (BinOp OP_PLUS (Var R_RSI) (Word 0x1000 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RSI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RSI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RSI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c23fa: DEC R10 *)
(*    1844218: DEC R10 *)
| 0x1c23fa => Some (3,
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R10) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R10) (Word 0x1 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R10) (Word 0x1 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_R10 (BinOp OP_MINUS (Var R_R10) (Word 0x1 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_R10) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_R10) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_R10) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c23fd: JNZ 0x001c2360 *)
(*    1844221: JNZ 0x001c2360 *)
| 0x1c23fd => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x1c2360 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c2403: SFENCE *)
(*    1844227: SFENCE *)
| 0x1c2403 => Some (3,
	Nop
)

(* 0x001c2406: CMP EDX,0x40 *)
(*    1844230: CMP EDX,0x40 *)
| 0x1c2406 => Some (3,
	Move (V_TEMP 0x7d100) (Extract 31 0 (Var R_RDX)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d100)) (Word 0x40 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d100)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x40 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x40 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x40 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x7d300) (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x40 32)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d300)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c2409: JBE 0x001c2441 *)
(*    1844233: JBE 0x001c2441 *)
| 0x1c2409 => Some (2,
	Move (V_TEMP 0x25100) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25100))) (
		Jmp (Word 0x1c2441 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c240b: NOP dword ptr [RSI + 0x40] *)
(*    1844235: NOP dword ptr [RSI + 0x40] *)
| 0x1c240b => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x40 64))
)

(* 0x001c240f: NOP dword ptr [RDI + 0x40] *)
(*    1844239: NOP dword ptr [RDI + 0x40] *)
| 0x1c240f => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x40 64))
)

(* 0x001c2413: MOVUPS XMM0,xmmword ptr [RSI] *)
(*    1844243: MOVUPS XMM0,xmmword ptr [RSI] *)
| 0x1c2413 => Some (3,
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var R_RSI) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM0 (Concat (Extract 255 32 (Var R_YMM0)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM0 (Concat (Extract 255 64 (Var R_YMM0)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM0)))) $;
	Move R_YMM0 (Concat (Extract 255 96 (Var R_YMM0)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM0)))) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM0))))
)

(* 0x001c2416: MOVUPS XMM1,xmmword ptr [RSI + 0x10] *)
(*    1844246: MOVUPS XMM1,xmmword ptr [RSI + 0x10] *)
| 0x1c2416 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x10 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM1 (Concat (Extract 255 32 (Var R_YMM1)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM1 (Concat (Extract 255 64 (Var R_YMM1)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 96 (Var R_YMM1)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM1))))
)

(* 0x001c241a: MOVUPS XMM2,xmmword ptr [RSI + 0x20] *)
(*    1844250: MOVUPS XMM2,xmmword ptr [RSI + 0x20] *)
| 0x1c241a => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM2 (Concat (Extract 255 32 (Var R_YMM2)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM2 (Concat (Extract 255 64 (Var R_YMM2)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM2)))) $;
	Move R_YMM2 (Concat (Extract 255 96 (Var R_YMM2)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM2)))) $;
	Move R_YMM2 (Concat (Extract 255 128 (Var R_YMM2)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM2))))
)

(* 0x001c241e: MOVUPS XMM3,xmmword ptr [RSI + 0x30] *)
(*    1844254: MOVUPS XMM3,xmmword ptr [RSI + 0x30] *)
| 0x1c241e => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x30 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM3 (Concat (Extract 255 32 (Var R_YMM3)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM3 (Concat (Extract 255 64 (Var R_YMM3)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM3)))) $;
	Move R_YMM3 (Concat (Extract 255 96 (Var R_YMM3)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM3)))) $;
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM3))))
)

(* 0x001c2422: SUB RSI,-0x40 *)
(*    1844258: SUB RSI,-0x40 *)
| 0x1c2422 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RSI) (Word 0xffffffffffffffc0 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RSI) (Word 0xffffffffffffffc0 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RSI) (Word 0xffffffffffffffc0 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xffffffffffffffc0 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSI (BinOp OP_MINUS (Var R_RSI) (Word 0xffffffffffffffc0 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RSI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RSI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RSI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c2426: ADD EDX,-0x40 *)
(*    1844262: ADD EDX,-0x40 *)
| 0x1c2426 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_RDX)) (Word 0xffffffc0 32)) (Extract 31 0 (Var R_RDX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RDX)) (Word 0xffffffc0 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xffffffc0 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RDX)) (Word 0xffffffc0 32))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RDX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c2429: MOVAPS xmmword ptr [RDI],XMM0 *)
(*    1844265: MOVAPS xmmword ptr [RDI],XMM0 *)
| 0x1c2429 => Some (3,
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDI) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c242c: MOVAPS xmmword ptr [RDI + 0x10],XMM1 *)
(*    1844268: MOVAPS xmmword ptr [RDI + 0x10],XMM1 *)
| 0x1c242c => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM1)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c2430: MOVAPS xmmword ptr [RDI + 0x20],XMM2 *)
(*    1844272: MOVAPS xmmword ptr [RDI + 0x20],XMM2 *)
| 0x1c2430 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM2)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c2434: MOVAPS xmmword ptr [RDI + 0x30],XMM3 *)
(*    1844276: MOVAPS xmmword ptr [RDI + 0x30],XMM3 *)
| 0x1c2434 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x30 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM3)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c2438: SUB RDI,-0x40 *)
(*    1844280: SUB RDI,-0x40 *)
| 0x1c2438 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDI) (Word 0xffffffffffffffc0 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDI) (Word 0xffffffffffffffc0 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDI) (Word 0xffffffffffffffc0 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xffffffffffffffc0 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_MINUS (Var R_RDI) (Word 0xffffffffffffffc0 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c243c: CMP EDX,0x40 *)
(*    1844284: CMP EDX,0x40 *)
| 0x1c243c => Some (3,
	Move (V_TEMP 0x7d100) (Extract 31 0 (Var R_RDX)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d100)) (Word 0x40 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d100)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x40 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x40 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x40 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x7d300) (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x40 32)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d300)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c243f: JA 0x001c240b *)
(*    1844287: JA 0x001c240b *)
| 0x1c243f => Some (2,
	Move (V_TEMP 0x25200) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x25400) (BinOp OP_XOR (Var (V_TEMP 0x25200)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25400))) (
		Jmp (Word 0x1c240b 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c2441: MOVUPS XMM0,xmmword ptr [RSI + RDX*0x1 + -0x40] *)
(*    1844289: MOVUPS XMM0,xmmword ptr [RSI + RDX*0x1 + -0x40] *)
| 0x1c2441 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffc0 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM0 (Concat (Extract 255 32 (Var R_YMM0)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM0 (Concat (Extract 255 64 (Var R_YMM0)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM0)))) $;
	Move R_YMM0 (Concat (Extract 255 96 (Var R_YMM0)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM0)))) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM0))))
)

(* 0x001c2446: MOVUPS XMM1,xmmword ptr [RSI + RDX*0x1 + -0x30] *)
(*    1844294: MOVUPS XMM1,xmmword ptr [RSI + RDX*0x1 + -0x30] *)
| 0x1c2446 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffd0 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM1 (Concat (Extract 255 32 (Var R_YMM1)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM1 (Concat (Extract 255 64 (Var R_YMM1)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 96 (Var R_YMM1)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM1))))
)

(* 0x001c244b: MOVUPS XMM2,xmmword ptr [RSI + RDX*0x1 + -0x20] *)
(*    1844299: MOVUPS XMM2,xmmword ptr [RSI + RDX*0x1 + -0x20] *)
| 0x1c244b => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffe0 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM2 (Concat (Extract 255 32 (Var R_YMM2)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM2 (Concat (Extract 255 64 (Var R_YMM2)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM2)))) $;
	Move R_YMM2 (Concat (Extract 255 96 (Var R_YMM2)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM2)))) $;
	Move R_YMM2 (Concat (Extract 255 128 (Var R_YMM2)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM2))))
)

(* 0x001c2450: MOVUPS XMM3,xmmword ptr [RSI + RDX*0x1 + -0x10] *)
(*    1844304: MOVUPS XMM3,xmmword ptr [RSI + RDX*0x1 + -0x10] *)
| 0x1c2450 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffff0 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM3 (Concat (Extract 255 32 (Var R_YMM3)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM3 (Concat (Extract 255 64 (Var R_YMM3)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM3)))) $;
	Move R_YMM3 (Concat (Extract 255 96 (Var R_YMM3)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM3)))) $;
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM3))))
)

(* 0x001c2455: MOVUPS xmmword ptr [RDI + RDX*0x1 + -0x40],XMM0 *)
(*    1844309: MOVUPS xmmword ptr [RDI + RDX*0x1 + -0x40],XMM0 *)
| 0x1c2455 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffc0 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0xa100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c245a: MOVUPS xmmword ptr [RDI + RDX*0x1 + -0x30],XMM1 *)
(*    1844314: MOVUPS xmmword ptr [RDI + RDX*0x1 + -0x30],XMM1 *)
| 0x1c245a => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffd0 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM1)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0xa100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c245f: MOVUPS xmmword ptr [RDI + RDX*0x1 + -0x20],XMM2 *)
(*    1844319: MOVUPS xmmword ptr [RDI + RDX*0x1 + -0x20],XMM2 *)
| 0x1c245f => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffe0 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM2)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0xa100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c2464: MOVUPS xmmword ptr [RDI + RDX*0x1 + -0x10],XMM3 *)
(*    1844324: MOVUPS xmmword ptr [RDI + RDX*0x1 + -0x10],XMM3 *)
| 0x1c2464 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffff0 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM3)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0xa100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c2469: RET *)
(*    1844329: RET *)
| 0x1c2469 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001c2470: AND EDX,0x3fff *)
(*    1844336: AND EDX,0x3fff *)
| 0x1c2470 => Some (6,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (BinOp OP_AND (Extract 31 0 (Var R_RDX)) (Word 0x3fff 32))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RDX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c2476: SHR R10,0xe *)
(*    1844342: SHR R10,0xe *)
| 0x1c2476 => Some (4,
	Move (V_TEMP 0xe2200) (BinOp OP_AND (Word 0xe 32) (Word 0x3f 32)) $;
	Move (V_TEMP 0xe2300) (Var R_R10) $;
	Move R_R10 (BinOp OP_RSHIFT (Var R_R10) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xe2200)))) $;
	Move (V_TEMP 0x5ed00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xe2200)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5ee00) (BinOp OP_MINUS (Var (V_TEMP 0xe2200)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5ef00) (BinOp OP_RSHIFT (Var (V_TEMP 0xe2300)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x5ee00)))) $;
	Move (V_TEMP 0x5f000) (BinOp OP_AND (Var (V_TEMP 0x5ef00)) (Word 0x1 64)) $;
	Move (V_TEMP 0x5f200) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5f000)) (Word 0x0 64))) $;
	Move (V_TEMP 0x5f300) (BinOp OP_XOR (Var (V_TEMP 0x5ed00)) (Word 1 8)) $;
	Move (V_TEMP 0x5f400) (BinOp OP_AND (Var (V_TEMP 0x5f300)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5f500) (BinOp OP_AND (Var (V_TEMP 0x5ed00)) (Var (V_TEMP 0x5f200))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5f400)) (Var (V_TEMP 0x5f500)))) $;
	Move (V_TEMP 0x5f800) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe2200)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5fa00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe2300)) (Word 0x0 64))) $;
	Move (V_TEMP 0x5fb00) (BinOp OP_XOR (Var (V_TEMP 0x5f800)) (Word 1 8)) $;
	Move (V_TEMP 0x5fc00) (BinOp OP_AND (Var (V_TEMP 0x5fb00)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5fd00) (BinOp OP_AND (Var (V_TEMP 0x5f800)) (Var (V_TEMP 0x5fa00))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5fc00)) (Var (V_TEMP 0x5fd00)))) $;
	Move (V_TEMP 0x58800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xe2200)) (Word 0x0 32))) $;
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_R10) (Word 0x0 64))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_R10) (Word 0x0 64))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Var R_R10) (Word 0xff 64)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0x001c247a: NOP word ptr [RAX + RAX*0x1] *)
(*    1844346: NOP word ptr [RAX + RAX*0x1] *)
| 0x1c247a => Some (6,
	Move (V_TEMP 0xa200) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa400) (BinOp OP_PLUS (Var R_RAX) (Var (V_TEMP 0xa200)))
)

(* 0x001c2480: MOV ECX,0x40 *)
(*    1844352: MOV ECX,0x40 *)
| 0x1c2480 => Some (5,
	Move R_RCX (Word 0x40 64)
)

(* 0x001c2485: NOP dword ptr [RSI + 0x40] *)
(*    1844357: NOP dword ptr [RSI + 0x40] *)
| 0x1c2485 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x40 64))
)

(* 0x001c2489: NOP dword ptr [RSI + 0x1040] *)
(*    1844361: NOP dword ptr [RSI + 0x1040] *)
| 0x1c2489 => Some (7,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RSI) (Word 0x1040 64))
)

(* 0x001c2490: NOP dword ptr [RSI + 0x2040] *)
(*    1844368: NOP dword ptr [RSI + 0x2040] *)
| 0x1c2490 => Some (7,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RSI) (Word 0x2040 64))
)

(* 0x001c2497: NOP dword ptr [RSI + 0x3040] *)
(*    1844375: NOP dword ptr [RSI + 0x3040] *)
| 0x1c2497 => Some (7,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RSI) (Word 0x3040 64))
)

(* 0x001c249e: MOVUPS XMM0,xmmword ptr [RSI] *)
(*    1844382: MOVUPS XMM0,xmmword ptr [RSI] *)
| 0x1c249e => Some (3,
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var R_RSI) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM0 (Concat (Extract 255 32 (Var R_YMM0)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM0 (Concat (Extract 255 64 (Var R_YMM0)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM0)))) $;
	Move R_YMM0 (Concat (Extract 255 96 (Var R_YMM0)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM0)))) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM0))))
)

(* 0x001c24a1: MOVUPS XMM1,xmmword ptr [RSI + 0x10] *)
(*    1844385: MOVUPS XMM1,xmmword ptr [RSI + 0x10] *)
| 0x1c24a1 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x10 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM1 (Concat (Extract 255 32 (Var R_YMM1)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM1 (Concat (Extract 255 64 (Var R_YMM1)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 96 (Var R_YMM1)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM1))))
)

(* 0x001c24a5: MOVUPS XMM2,xmmword ptr [RSI + 0x20] *)
(*    1844389: MOVUPS XMM2,xmmword ptr [RSI + 0x20] *)
| 0x1c24a5 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM2 (Concat (Extract 255 32 (Var R_YMM2)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM2 (Concat (Extract 255 64 (Var R_YMM2)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM2)))) $;
	Move R_YMM2 (Concat (Extract 255 96 (Var R_YMM2)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM2)))) $;
	Move R_YMM2 (Concat (Extract 255 128 (Var R_YMM2)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM2))))
)

(* 0x001c24a9: MOVUPS XMM3,xmmword ptr [RSI + 0x30] *)
(*    1844393: MOVUPS XMM3,xmmword ptr [RSI + 0x30] *)
| 0x1c24a9 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x30 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM3 (Concat (Extract 255 32 (Var R_YMM3)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM3 (Concat (Extract 255 64 (Var R_YMM3)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM3)))) $;
	Move R_YMM3 (Concat (Extract 255 96 (Var R_YMM3)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM3)))) $;
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM3))))
)

(* 0x001c24ad: MOVUPS XMM4,xmmword ptr [RSI + 0x1000] *)
(*    1844397: MOVUPS XMM4,xmmword ptr [RSI + 0x1000] *)
| 0x1c24ad => Some (7,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RSI) (Word 0x1000 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x9100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM4 (Concat (Extract 255 32 (Var R_YMM4)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM4 (Concat (Extract 255 64 (Var R_YMM4)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM4)))) $;
	Move R_YMM4 (Concat (Extract 255 96 (Var R_YMM4)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM4)))) $;
	Move R_YMM4 (Concat (Extract 255 128 (Var R_YMM4)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM4))))
)

(* 0x001c24b4: MOVUPS XMM5,xmmword ptr [RSI + 0x1010] *)
(*    1844404: MOVUPS XMM5,xmmword ptr [RSI + 0x1010] *)
| 0x1c24b4 => Some (7,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RSI) (Word 0x1010 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x9100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM5 (Concat (Extract 255 32 (Var R_YMM5)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM5 (Concat (Extract 255 64 (Var R_YMM5)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM5)))) $;
	Move R_YMM5 (Concat (Extract 255 96 (Var R_YMM5)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM5)))) $;
	Move R_YMM5 (Concat (Extract 255 128 (Var R_YMM5)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM5))))
)

(* 0x001c24bb: MOVUPS XMM6,xmmword ptr [RSI + 0x1020] *)
(*    1844411: MOVUPS XMM6,xmmword ptr [RSI + 0x1020] *)
| 0x1c24bb => Some (7,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RSI) (Word 0x1020 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x9100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM6 (Concat (Extract 255 32 (Var R_YMM6)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM6 (Concat (Extract 255 64 (Var R_YMM6)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM6)))) $;
	Move R_YMM6 (Concat (Extract 255 96 (Var R_YMM6)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM6)))) $;
	Move R_YMM6 (Concat (Extract 255 128 (Var R_YMM6)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM6))))
)

(* 0x001c24c2: MOVUPS XMM7,xmmword ptr [RSI + 0x1030] *)
(*    1844418: MOVUPS XMM7,xmmword ptr [RSI + 0x1030] *)
| 0x1c24c2 => Some (7,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RSI) (Word 0x1030 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x9100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM7 (Concat (Extract 255 32 (Var R_YMM7)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM7 (Concat (Extract 255 64 (Var R_YMM7)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM7)))) $;
	Move R_YMM7 (Concat (Extract 255 96 (Var R_YMM7)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM7)))) $;
	Move R_YMM7 (Concat (Extract 255 128 (Var R_YMM7)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM7))))
)

(* 0x001c24c9: MOVUPS XMM8,xmmword ptr [RSI + 0x2000] *)
(*    1844425: MOVUPS XMM8,xmmword ptr [RSI + 0x2000] *)
| 0x1c24c9 => Some (8,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RSI) (Word 0x2000 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x9100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM8 (Concat (Extract 255 32 (Var R_YMM8)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM8 (Concat (Extract 255 64 (Var R_YMM8)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM8)))) $;
	Move R_YMM8 (Concat (Extract 255 96 (Var R_YMM8)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM8)))) $;
	Move R_YMM8 (Concat (Extract 255 128 (Var R_YMM8)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM8))))
)

(* 0x001c24d1: MOVUPS XMM9,xmmword ptr [RSI + 0x2010] *)
(*    1844433: MOVUPS XMM9,xmmword ptr [RSI + 0x2010] *)
| 0x1c24d1 => Some (8,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RSI) (Word 0x2010 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x9100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM9 (Concat (Extract 255 32 (Var R_YMM9)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM9 (Concat (Extract 255 64 (Var R_YMM9)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM9)))) $;
	Move R_YMM9 (Concat (Extract 255 96 (Var R_YMM9)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM9)))) $;
	Move R_YMM9 (Concat (Extract 255 128 (Var R_YMM9)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM9))))
)

(* 0x001c24d9: MOVUPS XMM10,xmmword ptr [RSI + 0x2020] *)
(*    1844441: MOVUPS XMM10,xmmword ptr [RSI + 0x2020] *)
| 0x1c24d9 => Some (8,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RSI) (Word 0x2020 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x9100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM10 (Concat (Extract 255 32 (Var R_YMM10)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM10 (Concat (Extract 255 64 (Var R_YMM10)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM10)))) $;
	Move R_YMM10 (Concat (Extract 255 96 (Var R_YMM10)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM10)))) $;
	Move R_YMM10 (Concat (Extract 255 128 (Var R_YMM10)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM10))))
)

(* 0x001c24e1: MOVUPS XMM11,xmmword ptr [RSI + 0x2030] *)
(*    1844449: MOVUPS XMM11,xmmword ptr [RSI + 0x2030] *)
| 0x1c24e1 => Some (8,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RSI) (Word 0x2030 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x9100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM11 (Concat (Extract 255 32 (Var R_YMM11)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM11 (Concat (Extract 255 64 (Var R_YMM11)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM11)))) $;
	Move R_YMM11 (Concat (Extract 255 96 (Var R_YMM11)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM11)))) $;
	Move R_YMM11 (Concat (Extract 255 128 (Var R_YMM11)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM11))))
)

(* 0x001c24e9: MOVUPS XMM12,xmmword ptr [RSI + 0x3000] *)
(*    1844457: MOVUPS XMM12,xmmword ptr [RSI + 0x3000] *)
| 0x1c24e9 => Some (8,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RSI) (Word 0x3000 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x9100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM12 (Concat (Extract 255 32 (Var R_YMM12)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM12 (Concat (Extract 255 64 (Var R_YMM12)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM12)))) $;
	Move R_YMM12 (Concat (Extract 255 96 (Var R_YMM12)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM12)))) $;
	Move R_YMM12 (Concat (Extract 255 128 (Var R_YMM12)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM12))))
)

(* 0x001c24f1: MOVUPS XMM13,xmmword ptr [RSI + 0x3010] *)
(*    1844465: MOVUPS XMM13,xmmword ptr [RSI + 0x3010] *)
| 0x1c24f1 => Some (8,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RSI) (Word 0x3010 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x9100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM13 (Concat (Extract 255 32 (Var R_YMM13)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM13 (Concat (Extract 255 64 (Var R_YMM13)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM13)))) $;
	Move R_YMM13 (Concat (Extract 255 96 (Var R_YMM13)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM13)))) $;
	Move R_YMM13 (Concat (Extract 255 128 (Var R_YMM13)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM13))))
)

(* 0x001c24f9: MOVUPS XMM14,xmmword ptr [RSI + 0x3020] *)
(*    1844473: MOVUPS XMM14,xmmword ptr [RSI + 0x3020] *)
| 0x1c24f9 => Some (8,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RSI) (Word 0x3020 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x9100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM14 (Concat (Extract 255 32 (Var R_YMM14)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM14 (Concat (Extract 255 64 (Var R_YMM14)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM14)))) $;
	Move R_YMM14 (Concat (Extract 255 96 (Var R_YMM14)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM14)))) $;
	Move R_YMM14 (Concat (Extract 255 128 (Var R_YMM14)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM14))))
)

(* 0x001c2501: MOVUPS XMM15,xmmword ptr [RSI + 0x3030] *)
(*    1844481: MOVUPS XMM15,xmmword ptr [RSI + 0x3030] *)
| 0x1c2501 => Some (8,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RSI) (Word 0x3030 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x9100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM15 (Concat (Extract 255 32 (Var R_YMM15)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM15 (Concat (Extract 255 64 (Var R_YMM15)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM15)))) $;
	Move R_YMM15 (Concat (Extract 255 96 (Var R_YMM15)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM15)))) $;
	Move R_YMM15 (Concat (Extract 255 128 (Var R_YMM15)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM15))))
)

(* 0x001c2509: SUB RSI,-0x40 *)
(*    1844489: SUB RSI,-0x40 *)
| 0x1c2509 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RSI) (Word 0xffffffffffffffc0 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RSI) (Word 0xffffffffffffffc0 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RSI) (Word 0xffffffffffffffc0 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xffffffffffffffc0 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSI (BinOp OP_MINUS (Var R_RSI) (Word 0xffffffffffffffc0 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RSI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RSI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RSI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c250d: MOVNTDQ xmmword ptr [RDI],XMM0 *)
(*    1844493: MOVNTDQ xmmword ptr [RDI],XMM0 *)
| 0x1c250d => Some (4,
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDI) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c2511: MOVNTDQ xmmword ptr [RDI + 0x10],XMM1 *)
(*    1844497: MOVNTDQ xmmword ptr [RDI + 0x10],XMM1 *)
| 0x1c2511 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM1)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c2516: MOVNTDQ xmmword ptr [RDI + 0x20],XMM2 *)
(*    1844502: MOVNTDQ xmmword ptr [RDI + 0x20],XMM2 *)
| 0x1c2516 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM2)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c251b: MOVNTDQ xmmword ptr [RDI + 0x30],XMM3 *)
(*    1844507: MOVNTDQ xmmword ptr [RDI + 0x30],XMM3 *)
| 0x1c251b => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x30 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM3)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c2520: MOVNTDQ xmmword ptr [RDI + 0x1000],XMM4 *)
(*    1844512: MOVNTDQ xmmword ptr [RDI + 0x1000],XMM4 *)
| 0x1c2520 => Some (8,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RDI) (Word 0x1000 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM4)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x9100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c2528: MOVNTDQ xmmword ptr [RDI + 0x1010],XMM5 *)
(*    1844520: MOVNTDQ xmmword ptr [RDI + 0x1010],XMM5 *)
| 0x1c2528 => Some (8,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RDI) (Word 0x1010 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM5)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x9100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c2530: MOVNTDQ xmmword ptr [RDI + 0x1020],XMM6 *)
(*    1844528: MOVNTDQ xmmword ptr [RDI + 0x1020],XMM6 *)
| 0x1c2530 => Some (8,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RDI) (Word 0x1020 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM6)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x9100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c2538: MOVNTDQ xmmword ptr [RDI + 0x1030],XMM7 *)
(*    1844536: MOVNTDQ xmmword ptr [RDI + 0x1030],XMM7 *)
| 0x1c2538 => Some (8,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RDI) (Word 0x1030 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM7)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x9100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c2540: MOVNTDQ xmmword ptr [RDI + 0x2000],XMM8 *)
(*    1844544: MOVNTDQ xmmword ptr [RDI + 0x2000],XMM8 *)
| 0x1c2540 => Some (9,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RDI) (Word 0x2000 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM8)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x9100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c2549: MOVNTDQ xmmword ptr [RDI + 0x2010],XMM9 *)
(*    1844553: MOVNTDQ xmmword ptr [RDI + 0x2010],XMM9 *)
| 0x1c2549 => Some (9,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RDI) (Word 0x2010 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM9)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x9100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c2552: MOVNTDQ xmmword ptr [RDI + 0x2020],XMM10 *)
(*    1844562: MOVNTDQ xmmword ptr [RDI + 0x2020],XMM10 *)
| 0x1c2552 => Some (9,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RDI) (Word 0x2020 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM10)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x9100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c255b: MOVNTDQ xmmword ptr [RDI + 0x2030],XMM11 *)
(*    1844571: MOVNTDQ xmmword ptr [RDI + 0x2030],XMM11 *)
| 0x1c255b => Some (9,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RDI) (Word 0x2030 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM11)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x9100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c2564: MOVNTDQ xmmword ptr [RDI + 0x3000],XMM12 *)
(*    1844580: MOVNTDQ xmmword ptr [RDI + 0x3000],XMM12 *)
| 0x1c2564 => Some (9,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RDI) (Word 0x3000 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM12)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x9100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c256d: MOVNTDQ xmmword ptr [RDI + 0x3010],XMM13 *)
(*    1844589: MOVNTDQ xmmword ptr [RDI + 0x3010],XMM13 *)
| 0x1c256d => Some (9,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RDI) (Word 0x3010 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM13)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x9100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c2576: MOVNTDQ xmmword ptr [RDI + 0x3020],XMM14 *)
(*    1844598: MOVNTDQ xmmword ptr [RDI + 0x3020],XMM14 *)
| 0x1c2576 => Some (9,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RDI) (Word 0x3020 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM14)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x9100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c257f: MOVNTDQ xmmword ptr [RDI + 0x3030],XMM15 *)
(*    1844607: MOVNTDQ xmmword ptr [RDI + 0x3030],XMM15 *)
| 0x1c257f => Some (9,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RDI) (Word 0x3030 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM15)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x9100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c2588: SUB RDI,-0x40 *)
(*    1844616: SUB RDI,-0x40 *)
| 0x1c2588 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDI) (Word 0xffffffffffffffc0 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDI) (Word 0xffffffffffffffc0 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDI) (Word 0xffffffffffffffc0 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xffffffffffffffc0 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_MINUS (Var R_RDI) (Word 0xffffffffffffffc0 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c258c: DEC ECX *)
(*    1844620: DEC ECX *)
| 0x1c258c => Some (2,
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RCX)) (Word 0x1 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RCX)) (Word 0x1 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RCX)) (Word 0x1 32))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c258e: JNZ 0x001c2485 *)
(*    1844622: JNZ 0x001c2485 *)
| 0x1c258e => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x1c2485 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c2594: ADD RDI,0x3000 *)
(*    1844628: ADD RDI,0x3000 *)
| 0x1c2594 => Some (7,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDI) (Word 0x3000 64)) (Var R_RDI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDI) (Word 0x3000 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x3000 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_PLUS (Var R_RDI) (Word 0x3000 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c259b: ADD RSI,0x3000 *)
(*    1844635: ADD RSI,0x3000 *)
| 0x1c259b => Some (7,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RSI) (Word 0x3000 64)) (Var R_RSI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RSI) (Word 0x3000 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x3000 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSI (BinOp OP_PLUS (Var R_RSI) (Word 0x3000 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RSI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RSI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RSI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c25a2: DEC R10 *)
(*    1844642: DEC R10 *)
| 0x1c25a2 => Some (3,
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R10) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R10) (Word 0x1 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R10) (Word 0x1 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_R10 (BinOp OP_MINUS (Var R_R10) (Word 0x1 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_R10) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_R10) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_R10) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c25a5: JNZ 0x001c2480 *)
(*    1844645: JNZ 0x001c2480 *)
| 0x1c25a5 => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x1c2480 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c25ab: SFENCE *)
(*    1844651: SFENCE *)
| 0x1c25ab => Some (3,
	Nop
)

(* 0x001c25ae: CMP EDX,0x40 *)
(*    1844654: CMP EDX,0x40 *)
| 0x1c25ae => Some (3,
	Move (V_TEMP 0x7d100) (Extract 31 0 (Var R_RDX)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d100)) (Word 0x40 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d100)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x40 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x40 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x40 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x7d300) (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x40 32)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d300)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c25b1: JBE 0x001c25e9 *)
(*    1844657: JBE 0x001c25e9 *)
| 0x1c25b1 => Some (2,
	Move (V_TEMP 0x25100) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25100))) (
		Jmp (Word 0x1c25e9 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c25b3: NOP dword ptr [RSI + 0x40] *)
(*    1844659: NOP dword ptr [RSI + 0x40] *)
| 0x1c25b3 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x40 64))
)

(* 0x001c25b7: NOP dword ptr [RDI + 0x40] *)
(*    1844663: NOP dword ptr [RDI + 0x40] *)
| 0x1c25b7 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x40 64))
)

(* 0x001c25bb: MOVUPS XMM0,xmmword ptr [RSI] *)
(*    1844667: MOVUPS XMM0,xmmword ptr [RSI] *)
| 0x1c25bb => Some (3,
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var R_RSI) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM0 (Concat (Extract 255 32 (Var R_YMM0)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM0 (Concat (Extract 255 64 (Var R_YMM0)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM0)))) $;
	Move R_YMM0 (Concat (Extract 255 96 (Var R_YMM0)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM0)))) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM0))))
)

(* 0x001c25be: MOVUPS XMM1,xmmword ptr [RSI + 0x10] *)
(*    1844670: MOVUPS XMM1,xmmword ptr [RSI + 0x10] *)
| 0x1c25be => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x10 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM1 (Concat (Extract 255 32 (Var R_YMM1)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM1 (Concat (Extract 255 64 (Var R_YMM1)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 96 (Var R_YMM1)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM1))))
)

(* 0x001c25c2: MOVUPS XMM2,xmmword ptr [RSI + 0x20] *)
(*    1844674: MOVUPS XMM2,xmmword ptr [RSI + 0x20] *)
| 0x1c25c2 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM2 (Concat (Extract 255 32 (Var R_YMM2)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM2 (Concat (Extract 255 64 (Var R_YMM2)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM2)))) $;
	Move R_YMM2 (Concat (Extract 255 96 (Var R_YMM2)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM2)))) $;
	Move R_YMM2 (Concat (Extract 255 128 (Var R_YMM2)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM2))))
)

(* 0x001c25c6: MOVUPS XMM3,xmmword ptr [RSI + 0x30] *)
(*    1844678: MOVUPS XMM3,xmmword ptr [RSI + 0x30] *)
| 0x1c25c6 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x30 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM3 (Concat (Extract 255 32 (Var R_YMM3)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM3 (Concat (Extract 255 64 (Var R_YMM3)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM3)))) $;
	Move R_YMM3 (Concat (Extract 255 96 (Var R_YMM3)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM3)))) $;
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM3))))
)

(* 0x001c25ca: SUB RSI,-0x40 *)
(*    1844682: SUB RSI,-0x40 *)
| 0x1c25ca => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RSI) (Word 0xffffffffffffffc0 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RSI) (Word 0xffffffffffffffc0 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RSI) (Word 0xffffffffffffffc0 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xffffffffffffffc0 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSI (BinOp OP_MINUS (Var R_RSI) (Word 0xffffffffffffffc0 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RSI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RSI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RSI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c25ce: ADD EDX,-0x40 *)
(*    1844686: ADD EDX,-0x40 *)
| 0x1c25ce => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_RDX)) (Word 0xffffffc0 32)) (Extract 31 0 (Var R_RDX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RDX)) (Word 0xffffffc0 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xffffffc0 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RDX)) (Word 0xffffffc0 32))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RDX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c25d1: MOVAPS xmmword ptr [RDI],XMM0 *)
(*    1844689: MOVAPS xmmword ptr [RDI],XMM0 *)
| 0x1c25d1 => Some (3,
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDI) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c25d4: MOVAPS xmmword ptr [RDI + 0x10],XMM1 *)
(*    1844692: MOVAPS xmmword ptr [RDI + 0x10],XMM1 *)
| 0x1c25d4 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM1)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c25d8: MOVAPS xmmword ptr [RDI + 0x20],XMM2 *)
(*    1844696: MOVAPS xmmword ptr [RDI + 0x20],XMM2 *)
| 0x1c25d8 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM2)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c25dc: MOVAPS xmmword ptr [RDI + 0x30],XMM3 *)
(*    1844700: MOVAPS xmmword ptr [RDI + 0x30],XMM3 *)
| 0x1c25dc => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x30 64)) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM3)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c25e0: SUB RDI,-0x40 *)
(*    1844704: SUB RDI,-0x40 *)
| 0x1c25e0 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDI) (Word 0xffffffffffffffc0 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDI) (Word 0xffffffffffffffc0 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDI) (Word 0xffffffffffffffc0 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xffffffffffffffc0 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_MINUS (Var R_RDI) (Word 0xffffffffffffffc0 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c25e4: CMP EDX,0x40 *)
(*    1844708: CMP EDX,0x40 *)
| 0x1c25e4 => Some (3,
	Move (V_TEMP 0x7d100) (Extract 31 0 (Var R_RDX)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d100)) (Word 0x40 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d100)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x40 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x40 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x40 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x7d300) (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x40 32)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d300)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c25e7: JA 0x001c25b3 *)
(*    1844711: JA 0x001c25b3 *)
| 0x1c25e7 => Some (2,
	Move (V_TEMP 0x25200) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x25400) (BinOp OP_XOR (Var (V_TEMP 0x25200)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25400))) (
		Jmp (Word 0x1c25b3 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c25e9: MOVUPS XMM0,xmmword ptr [RSI + RDX*0x1 + -0x40] *)
(*    1844713: MOVUPS XMM0,xmmword ptr [RSI + RDX*0x1 + -0x40] *)
| 0x1c25e9 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffc0 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM0 (Concat (Extract 255 32 (Var R_YMM0)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM0 (Concat (Extract 255 64 (Var R_YMM0)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM0)))) $;
	Move R_YMM0 (Concat (Extract 255 96 (Var R_YMM0)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM0)))) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM0))))
)

(* 0x001c25ee: MOVUPS XMM1,xmmword ptr [RSI + RDX*0x1 + -0x30] *)
(*    1844718: MOVUPS XMM1,xmmword ptr [RSI + RDX*0x1 + -0x30] *)
| 0x1c25ee => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffd0 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM1 (Concat (Extract 255 32 (Var R_YMM1)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM1 (Concat (Extract 255 64 (Var R_YMM1)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 96 (Var R_YMM1)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM1))))
)

(* 0x001c25f3: MOVUPS XMM2,xmmword ptr [RSI + RDX*0x1 + -0x20] *)
(*    1844723: MOVUPS XMM2,xmmword ptr [RSI + RDX*0x1 + -0x20] *)
| 0x1c25f3 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffe0 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM2 (Concat (Extract 255 32 (Var R_YMM2)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM2 (Concat (Extract 255 64 (Var R_YMM2)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM2)))) $;
	Move R_YMM2 (Concat (Extract 255 96 (Var R_YMM2)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM2)))) $;
	Move R_YMM2 (Concat (Extract 255 128 (Var R_YMM2)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM2))))
)

(* 0x001c25f8: MOVUPS XMM3,xmmword ptr [RSI + RDX*0x1 + -0x10] *)
(*    1844728: MOVUPS XMM3,xmmword ptr [RSI + RDX*0x1 + -0x10] *)
| 0x1c25f8 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffff0 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 16) $;
	Move (V_TEMP 0x11e200) (Var (V_TEMP 0xd700)) $;
	Move R_YMM3 (Concat (Extract 255 32 (Var R_YMM3)) (Extract 31 0 (Var (V_TEMP 0x11e200)))) $;
	Move R_YMM3 (Concat (Extract 255 64 (Var R_YMM3)) (Concat (Extract 63 32 (Var (V_TEMP 0x11e200))) (Extract 31 0 (Var R_YMM3)))) $;
	Move R_YMM3 (Concat (Extract 255 96 (Var R_YMM3)) (Concat (Extract 95 64 (Var (V_TEMP 0x11e200))) (Extract 63 0 (Var R_YMM3)))) $;
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (Concat (Extract 127 96 (Var (V_TEMP 0x11e200))) (Extract 95 0 (Var R_YMM3))))
)

(* 0x001c25fd: MOVUPS xmmword ptr [RDI + RDX*0x1 + -0x40],XMM0 *)
(*    1844733: MOVUPS xmmword ptr [RDI + RDX*0x1 + -0x40],XMM0 *)
| 0x1c25fd => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffc0 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0xa100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c2602: MOVUPS xmmword ptr [RDI + RDX*0x1 + -0x30],XMM1 *)
(*    1844738: MOVUPS xmmword ptr [RDI + RDX*0x1 + -0x30],XMM1 *)
| 0x1c2602 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffd0 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM1)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0xa100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c2607: MOVUPS xmmword ptr [RDI + RDX*0x1 + -0x20],XMM2 *)
(*    1844743: MOVUPS xmmword ptr [RDI + RDX*0x1 + -0x20],XMM2 *)
| 0x1c2607 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffe0 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM2)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0xa100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c260c: MOVUPS xmmword ptr [RDI + RDX*0x1 + -0x10],XMM3 *)
(*    1844748: MOVUPS xmmword ptr [RDI + RDX*0x1 + -0x10],XMM3 *)
| 0x1c260c => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffff0 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM3)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0xa100)) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x001c2611: RET *)
(*    1844753: RET *)
| 0x1c2611 => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx memcpy_amd64.
Proof. Picinae_typecheck. Qed.
