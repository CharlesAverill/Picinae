(* Automatically generated with pcode2coq
arch: amd64
file: libc.so.6
SHA256: 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
function: FUN_001cede0
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition strnlen_sse2_amd64 : program := fun _ a => match a with

(* 0x001cede0: ENDBR64 *)
(*    1895904: ENDBR64 *)
| 0x1cede0 => Some (4,
	Nop
)

(* 0x001cede4: TEST RSI,RSI *)
(*    1895908: TEST RSI,RSI *)
| 0x1cede4 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5d00) (BinOp OP_AND (Var R_RSI) (Var R_RSI)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5d00)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cede7: JNZ 0x001ceded *)
(*    1895911: JNZ 0x001ceded *)
| 0x1cede7 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x1ceded 64)
	) (* else *) (
		Nop
	)
)

(* 0x001cede9: XOR RAX,RAX *)
(*    1895913: XOR RAX,RAX *)
| 0x1cede9 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (BinOp OP_XOR (Var R_RAX) (Var R_RAX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cedec: RET *)
(*    1895916: RET *)
| 0x1cedec => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001ceded: ADD RSI,RDI *)
(*    1895917: ADD RSI,RDI *)
| 0x1ceded => Some (3,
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

(* 0x001cedf0: MOV R10,RSI *)
(*    1895920: MOV R10,RSI *)
| 0x1cedf0 => Some (3,
	Move R_R10 (Var R_RSI)
)

(* 0x001cedf3: AND R10,-0x40 *)
(*    1895923: AND R10,-0x40 *)
| 0x1cedf3 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_R10 (BinOp OP_AND (Var R_R10) (Word 0xffffffffffffffc0 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_R10) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_R10) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_R10) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cedf7: MOV R11,RSI *)
(*    1895927: MOV R11,RSI *)
| 0x1cedf7 => Some (3,
	Move R_R11 (Var R_RSI)
)

(* 0x001cedfa: PXOR XMM0,XMM0 *)
(*    1895930: PXOR XMM0,XMM0 *)
| 0x1cedfa => Some (4,
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (BinOp OP_XOR (Extract 127 0 (Var R_YMM0)) (Extract 127 0 (Var R_YMM0))))
)

(* 0x001cedfe: PXOR XMM1,XMM1 *)
(*    1895934: PXOR XMM1,XMM1 *)
| 0x1cedfe => Some (4,
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (BinOp OP_XOR (Extract 127 0 (Var R_YMM1)) (Extract 127 0 (Var R_YMM1))))
)

(* 0x001cee02: PXOR XMM2,XMM2 *)
(*    1895938: PXOR XMM2,XMM2 *)
| 0x1cee02 => Some (4,
	Move R_YMM2 (Concat (Extract 255 128 (Var R_YMM2)) (BinOp OP_XOR (Extract 127 0 (Var R_YMM2)) (Extract 127 0 (Var R_YMM2))))
)

(* 0x001cee06: PXOR XMM3,XMM3 *)
(*    1895942: PXOR XMM3,XMM3 *)
| 0x1cee06 => Some (4,
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (BinOp OP_XOR (Extract 127 0 (Var R_YMM3)) (Extract 127 0 (Var R_YMM3))))
)

(* 0x001cee0a: MOV RAX,RDI *)
(*    1895946: MOV RAX,RDI *)
| 0x1cee0a => Some (3,
	Move R_RAX (Var R_RDI)
)

(* 0x001cee0d: MOV RCX,RDI *)
(*    1895949: MOV RCX,RDI *)
| 0x1cee0d => Some (3,
	Move R_RCX (Var R_RDI)
)

(* 0x001cee10: AND RCX,0xfff *)
(*    1895952: AND RCX,0xfff *)
| 0x1cee10 => Some (7,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RCX (BinOp OP_AND (Var R_RCX) (Word 0xfff 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cee17: CMP RCX,0xfcf *)
(*    1895959: CMP RCX,0xfcf *)
| 0x1cee17 => Some (7,
	Move (V_TEMP 0x7cb00) (Var R_RCX) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7cb00)) (Word 0xfcf 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7cb00)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7cb00)) (Word 0xfcf 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7cb00)) (Word 0xfcf 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xfcf 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7cd00) (BinOp OP_MINUS (Var (V_TEMP 0x7cb00)) (Word 0xfcf 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7cd00)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7cd00)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7cd00)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cee1e: JA 0x001cee90 *)
(*    1895966: JA 0x001cee90 *)
| 0x1cee1e => Some (2,
	Move (V_TEMP 0x25200) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x25400) (BinOp OP_XOR (Var (V_TEMP 0x25200)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25400))) (
		Jmp (Word 0x1cee90 64)
	) (* else *) (
		Nop
	)
)

(* 0x001cee20: AND RAX,-0x10 *)
(*    1895968: AND RAX,-0x10 *)
| 0x1cee20 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (BinOp OP_AND (Var R_RAX) (Word 0xfffffffffffffff0 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cee24: PCMPEQB XMM0,xmmword ptr [RAX] *)
(*    1895972: PCMPEQB XMM0,xmmword ptr [RAX] *)
| 0x1cee24 => Some (4,
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var R_RAX) LittleE 16) $;
	Move (V_TEMP 0x137400) (Var (V_TEMP 0xd700)) $;
	Move (V_TEMP 0x137500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 8 (Var R_YMM0)) (BinOp OP_TIMES (Var (V_TEMP 0x137500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x137700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 16 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x137900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 24 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x137b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 32 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x137d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 40 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x137f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 48 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x138100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 56 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x138300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 64 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x138500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 72 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x138700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 80 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x138900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 88 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x138b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 96 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138b00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x138d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 104 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138d00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x138f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 112 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138f00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 120 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM0))))
)

(* 0x001cee28: PCMPEQB XMM1,xmmword ptr [RAX + 0x10] *)
(*    1895976: PCMPEQB XMM1,xmmword ptr [RAX + 0x10] *)
| 0x1cee28 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x10 64)) $;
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

(* 0x001cee2d: PCMPEQB XMM2,xmmword ptr [RAX + 0x20] *)
(*    1895981: PCMPEQB XMM2,xmmword ptr [RAX + 0x20] *)
| 0x1cee2d => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x20 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x137400) (Var (V_TEMP 0xd700)) $;
	Move (V_TEMP 0x137500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM2)) (Extract 7 0 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 8 (Var R_YMM2)) (BinOp OP_TIMES (Var (V_TEMP 0x137500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x137700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM2)) (Extract 15 8 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 16 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x137900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM2)) (Extract 23 16 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 24 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x137b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM2)) (Extract 31 24 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 32 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x137d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM2)) (Extract 39 32 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 40 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x137f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM2)) (Extract 47 40 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 48 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x138100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM2)) (Extract 55 48 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 56 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x138300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM2)) (Extract 63 56 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 64 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x138500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM2)) (Extract 71 64 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 72 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x138700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM2)) (Extract 79 72 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 80 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x138900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM2)) (Extract 87 80 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 88 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x138b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM2)) (Extract 95 88 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 96 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138b00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x138d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM2)) (Extract 103 96 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 104 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138d00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x138f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM2)) (Extract 111 104 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 112 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138f00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x139100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM2)) (Extract 119 112 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 120 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x139300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM2)) (Extract 127 120 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 128 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM2))))
)

(* 0x001cee32: PCMPEQB XMM3,xmmword ptr [RAX + 0x30] *)
(*    1895986: PCMPEQB XMM3,xmmword ptr [RAX + 0x30] *)
| 0x1cee32 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x30 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x137400) (Var (V_TEMP 0xd700)) $;
	Move (V_TEMP 0x137500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM3)) (Extract 7 0 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 8 (Var R_YMM3)) (BinOp OP_TIMES (Var (V_TEMP 0x137500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x137700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM3)) (Extract 15 8 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 16 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x137900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM3)) (Extract 23 16 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 24 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x137b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM3)) (Extract 31 24 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 32 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x137d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM3)) (Extract 39 32 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 40 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x137f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM3)) (Extract 47 40 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 48 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x138100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM3)) (Extract 55 48 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 56 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x138300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM3)) (Extract 63 56 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 64 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x138500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM3)) (Extract 71 64 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 72 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x138700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM3)) (Extract 79 72 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 80 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x138900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM3)) (Extract 87 80 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 88 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x138b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM3)) (Extract 95 88 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 96 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138b00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x138d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM3)) (Extract 103 96 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 104 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138d00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x138f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM3)) (Extract 111 104 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 112 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138f00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x139100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM3)) (Extract 119 112 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 120 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x139300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM3)) (Extract 127 120 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM3))))
)

(* 0x001cee37: PMOVMSKB ESI,XMM0 *)
(*    1895991: PMOVMSKB ESI,XMM0 *)
| 0x1cee37 => Some (4,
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
	Move R_RSI (Concat (Extract 63 32 (Var R_RSI)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RSI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RSI)))
)

(* 0x001cee3b: PMOVMSKB EDX,XMM1 *)
(*    1895995: PMOVMSKB EDX,XMM1 *)
| 0x1cee3b => Some (4,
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
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX)))
)

(* 0x001cee3f: PMOVMSKB R8D,XMM2 *)
(*    1895999: PMOVMSKB R8D,XMM2 *)
| 0x1cee3f => Some (5,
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
	Move R_R8 (Concat (Extract 63 32 (Var R_R8)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_R8 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R8)))
)

(* 0x001cee44: PMOVMSKB ECX,XMM3 *)
(*    1896004: PMOVMSKB ECX,XMM3 *)
| 0x1cee44 => Some (4,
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
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x001cee48: SHL RDX,0x10 *)
(*    1896008: SHL RDX,0x10 *)
| 0x1cee48 => Some (4,
	Move (V_TEMP 0xda300) (BinOp OP_AND (Word 0x10 32) (Word 0x3f 32)) $;
	Move (V_TEMP 0xda400) (Var R_RDX) $;
	Move R_RDX (BinOp OP_LSHIFT (Var R_RDX) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xda300)))) $;
	Move (V_TEMP 0x5cb00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xda300)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5cc00) (BinOp OP_MINUS (Var (V_TEMP 0xda300)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5cd00) (BinOp OP_LSHIFT (Var (V_TEMP 0xda400)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x5cc00)))) $;
	Move (V_TEMP 0x5cf00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x5cd00)) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d000) (BinOp OP_XOR (Var (V_TEMP 0x5cb00)) (Word 1 8)) $;
	Move (V_TEMP 0x5d100) (BinOp OP_AND (Var (V_TEMP 0x5d000)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5d200) (BinOp OP_AND (Var (V_TEMP 0x5cb00)) (Var (V_TEMP 0x5cf00))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5d100)) (Var (V_TEMP 0x5d200)))) $;
	Move (V_TEMP 0x5d500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xda300)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5d600) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d800) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Var (V_TEMP 0x5d600))) $;
	Move (V_TEMP 0x5d900) (BinOp OP_XOR (Var (V_TEMP 0x5d500)) (Word 1 8)) $;
	Move (V_TEMP 0x5da00) (BinOp OP_AND (Var (V_TEMP 0x5d900)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5db00) (BinOp OP_AND (Var (V_TEMP 0x5d500)) (Var (V_TEMP 0x5d800))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5da00)) (Var (V_TEMP 0x5db00)))) $;
	Move (V_TEMP 0x58800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xda300)) (Word 0x0 32))) $;
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0x001cee4c: SHL RCX,0x10 *)
(*    1896012: SHL RCX,0x10 *)
| 0x1cee4c => Some (4,
	Move (V_TEMP 0xda300) (BinOp OP_AND (Word 0x10 32) (Word 0x3f 32)) $;
	Move (V_TEMP 0xda400) (Var R_RCX) $;
	Move R_RCX (BinOp OP_LSHIFT (Var R_RCX) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xda300)))) $;
	Move (V_TEMP 0x5cb00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xda300)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5cc00) (BinOp OP_MINUS (Var (V_TEMP 0xda300)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5cd00) (BinOp OP_LSHIFT (Var (V_TEMP 0xda400)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x5cc00)))) $;
	Move (V_TEMP 0x5cf00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x5cd00)) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d000) (BinOp OP_XOR (Var (V_TEMP 0x5cb00)) (Word 1 8)) $;
	Move (V_TEMP 0x5d100) (BinOp OP_AND (Var (V_TEMP 0x5d000)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5d200) (BinOp OP_AND (Var (V_TEMP 0x5cb00)) (Var (V_TEMP 0x5cf00))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5d100)) (Var (V_TEMP 0x5d200)))) $;
	Move (V_TEMP 0x5d500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xda300)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5d600) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d800) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Var (V_TEMP 0x5d600))) $;
	Move (V_TEMP 0x5d900) (BinOp OP_XOR (Var (V_TEMP 0x5d500)) (Word 1 8)) $;
	Move (V_TEMP 0x5da00) (BinOp OP_AND (Var (V_TEMP 0x5d900)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5db00) (BinOp OP_AND (Var (V_TEMP 0x5d500)) (Var (V_TEMP 0x5d800))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5da00)) (Var (V_TEMP 0x5db00)))) $;
	Move (V_TEMP 0x58800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xda300)) (Word 0x0 32))) $;
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0x001cee50: OR RDX,RSI *)
(*    1896016: OR RDX,RSI *)
| 0x1cee50 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RDX (BinOp OP_OR (Var R_RDX) (Var R_RSI)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cee53: OR RCX,R8 *)
(*    1896019: OR RCX,R8 *)
| 0x1cee53 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RCX (BinOp OP_OR (Var R_RCX) (Var R_R8)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cee56: SHL RCX,0x20 *)
(*    1896022: SHL RCX,0x20 *)
| 0x1cee56 => Some (4,
	Move (V_TEMP 0xda300) (BinOp OP_AND (Word 0x20 32) (Word 0x3f 32)) $;
	Move (V_TEMP 0xda400) (Var R_RCX) $;
	Move R_RCX (BinOp OP_LSHIFT (Var R_RCX) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xda300)))) $;
	Move (V_TEMP 0x5cb00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xda300)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5cc00) (BinOp OP_MINUS (Var (V_TEMP 0xda300)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5cd00) (BinOp OP_LSHIFT (Var (V_TEMP 0xda400)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x5cc00)))) $;
	Move (V_TEMP 0x5cf00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x5cd00)) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d000) (BinOp OP_XOR (Var (V_TEMP 0x5cb00)) (Word 1 8)) $;
	Move (V_TEMP 0x5d100) (BinOp OP_AND (Var (V_TEMP 0x5d000)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5d200) (BinOp OP_AND (Var (V_TEMP 0x5cb00)) (Var (V_TEMP 0x5cf00))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5d100)) (Var (V_TEMP 0x5d200)))) $;
	Move (V_TEMP 0x5d500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xda300)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5d600) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d800) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Var (V_TEMP 0x5d600))) $;
	Move (V_TEMP 0x5d900) (BinOp OP_XOR (Var (V_TEMP 0x5d500)) (Word 1 8)) $;
	Move (V_TEMP 0x5da00) (BinOp OP_AND (Var (V_TEMP 0x5d900)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5db00) (BinOp OP_AND (Var (V_TEMP 0x5d500)) (Var (V_TEMP 0x5d800))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5da00)) (Var (V_TEMP 0x5db00)))) $;
	Move (V_TEMP 0x58800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xda300)) (Word 0x0 32))) $;
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0x001cee5a: OR RDX,RCX *)
(*    1896026: OR RDX,RCX *)
| 0x1cee5a => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RDX (BinOp OP_OR (Var R_RDX) (Var R_RCX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cee5d: MOV RCX,RDI *)
(*    1896029: MOV RCX,RDI *)
| 0x1cee5d => Some (3,
	Move R_RCX (Var R_RDI)
)

(* 0x001cee60: XOR RCX,RAX *)
(*    1896032: XOR RCX,RAX *)
| 0x1cee60 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RCX (BinOp OP_XOR (Var R_RCX) (Var R_RAX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cee63: MOV RSI,R11 *)
(*    1896035: MOV RSI,R11 *)
| 0x1cee63 => Some (3,
	Move R_RSI (Var R_R11)
)

(* 0x001cee66: SUB RSI,RAX *)
(*    1896038: SUB RSI,RAX *)
| 0x1cee66 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RSI) (Var R_RAX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RSI) (Var R_RAX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RSI) (Var R_RAX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSI (BinOp OP_MINUS (Var R_RSI) (Var R_RAX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RSI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RSI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RSI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cee69: AND RAX,-0x40 *)
(*    1896041: AND RAX,-0x40 *)
| 0x1cee69 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (BinOp OP_AND (Var R_RAX) (Word 0xffffffffffffffc0 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cee6d: TEST RSI,-0x40 *)
(*    1896045: TEST RSI,-0x40 *)
| 0x1cee6d => Some (7,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5500) (BinOp OP_AND (Var R_RSI) (Word 0xffffffffffffffc0 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5500)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5500)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5500)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cee74: JZ 0x001ceef3 *)
(*    1896052: JZ 0x001ceef3 *)
| 0x1cee74 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x1ceef3 64)
	) (* else *) (
		Nop
	)
)

(* 0x001cee76: SAR RDX,CL *)
(*    1896054: SAR RDX,CL *)
| 0x1cee76 => Some (3,
	Move (V_TEMP 0xd6400) (BinOp OP_AND (Extract 7 0 (Var R_RCX)) (Word 0x3f 8)) $;
	Move (V_TEMP 0xd6500) (Var R_RDX) $;
	Move R_RDX (BinOp OP_ARSHIFT (Var R_RDX) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xd6400)))) $;
	Move (V_TEMP 0x5de00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xd6400)) (Word 0x0 8))) $;
	Move (V_TEMP 0x5df00) (BinOp OP_MINUS (Var (V_TEMP 0xd6400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x5e000) (BinOp OP_ARSHIFT (Var (V_TEMP 0xd6500)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x5df00)))) $;
	Move (V_TEMP 0x5e100) (BinOp OP_AND (Var (V_TEMP 0x5e000)) (Word 0x1 64)) $;
	Move (V_TEMP 0x5e300) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5e100)) (Word 0x0 64))) $;
	Move (V_TEMP 0x5e400) (BinOp OP_XOR (Var (V_TEMP 0x5de00)) (Word 1 8)) $;
	Move (V_TEMP 0x5e500) (BinOp OP_AND (Var (V_TEMP 0x5e400)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5e600) (BinOp OP_AND (Var (V_TEMP 0x5de00)) (Var (V_TEMP 0x5e300))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5e500)) (Var (V_TEMP 0x5e600)))) $;
	Move (V_TEMP 0x5e900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xd6400)) (Word 0x1 8))) $;
	Move (V_TEMP 0x5ea00) (BinOp OP_XOR (Var (V_TEMP 0x5e900)) (Word 1 8)) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_AND (Var (V_TEMP 0x5ea00)) (Cast CAST_UNSIGNED 8 (Var R_OF)))) $;
	Move (V_TEMP 0x58800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xd6400)) (Word 0x0 8))) $;
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0x001cee79: TEST RDX,RDX *)
(*    1896057: TEST RDX,RDX *)
| 0x1cee79 => Some (3,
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

(* 0x001cee7c: JZ 0x001cef20 *)
(*    1896060: JZ 0x001cef20 *)
| 0x1cee7c => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0x1cef20 64)
	) (* else *) (
		Nop
	)
)

(* 0x001cee82: BSF RAX,RDX *)
(*    1896066: BSF RAX,RDX *)
| 0x1cee82 => Some (4,
	Move (V_TEMP 0x68900) (Word 0x0 64) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x68b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 0x1 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x68b00))) (
		Move R_RAX (Var (V_TEMP 0x68900))
	) (* else *) (
		Rep (Word 65 64) (
				Move (V_TEMP 0x68900) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND ((BinOp OP_RSHIFT (Var R_RDX) (Var (V_TEMP 0x68900)))) (Word 0x1 64))) (Word 0x0 64))))) (Var (V_TEMP 0x68900)) (BinOp OP_PLUS (Var (V_TEMP 0x68900)) (Word 0x1 64)))
			) $;
		Move R_RAX (Var (V_TEMP 0x68900))
	)
)

(* 0x001cee86: RET *)
(*    1896070: RET *)
| 0x1cee86 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001cee90: AND RAX,-0x40 *)
(*    1896080: AND RAX,-0x40 *)
| 0x1cee90 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (BinOp OP_AND (Var R_RAX) (Word 0xffffffffffffffc0 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cee94: PCMPEQB XMM0,xmmword ptr [RAX] *)
(*    1896084: PCMPEQB XMM0,xmmword ptr [RAX] *)
| 0x1cee94 => Some (4,
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var R_RAX) LittleE 16) $;
	Move (V_TEMP 0x137400) (Var (V_TEMP 0xd700)) $;
	Move (V_TEMP 0x137500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 8 (Var R_YMM0)) (BinOp OP_TIMES (Var (V_TEMP 0x137500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x137700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 16 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x137900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 24 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x137b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 32 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x137d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 40 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x137f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 48 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x138100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 56 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x138300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 64 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x138500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 72 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x138700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 80 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x138900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 88 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x138b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 96 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138b00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x138d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 104 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138d00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x138f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 112 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138f00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 120 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM0))))
)

(* 0x001cee98: PCMPEQB XMM1,xmmword ptr [RAX + 0x10] *)
(*    1896088: PCMPEQB XMM1,xmmword ptr [RAX + 0x10] *)
| 0x1cee98 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x10 64)) $;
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

(* 0x001cee9d: PCMPEQB XMM2,xmmword ptr [RAX + 0x20] *)
(*    1896093: PCMPEQB XMM2,xmmword ptr [RAX + 0x20] *)
| 0x1cee9d => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x20 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x137400) (Var (V_TEMP 0xd700)) $;
	Move (V_TEMP 0x137500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM2)) (Extract 7 0 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 8 (Var R_YMM2)) (BinOp OP_TIMES (Var (V_TEMP 0x137500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x137700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM2)) (Extract 15 8 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 16 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x137900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM2)) (Extract 23 16 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 24 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x137b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM2)) (Extract 31 24 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 32 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x137d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM2)) (Extract 39 32 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 40 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x137f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM2)) (Extract 47 40 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 48 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x138100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM2)) (Extract 55 48 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 56 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x138300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM2)) (Extract 63 56 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 64 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x138500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM2)) (Extract 71 64 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 72 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x138700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM2)) (Extract 79 72 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 80 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x138900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM2)) (Extract 87 80 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 88 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x138b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM2)) (Extract 95 88 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 96 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138b00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x138d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM2)) (Extract 103 96 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 104 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138d00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x138f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM2)) (Extract 111 104 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 112 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138f00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x139100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM2)) (Extract 119 112 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 120 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x139300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM2)) (Extract 127 120 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 128 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM2))))
)

(* 0x001ceea2: PCMPEQB XMM3,xmmword ptr [RAX + 0x30] *)
(*    1896098: PCMPEQB XMM3,xmmword ptr [RAX + 0x30] *)
| 0x1ceea2 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x30 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x137400) (Var (V_TEMP 0xd700)) $;
	Move (V_TEMP 0x137500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM3)) (Extract 7 0 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 8 (Var R_YMM3)) (BinOp OP_TIMES (Var (V_TEMP 0x137500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x137700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM3)) (Extract 15 8 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 16 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x137900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM3)) (Extract 23 16 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 24 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x137b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM3)) (Extract 31 24 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 32 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x137d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM3)) (Extract 39 32 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 40 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x137f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM3)) (Extract 47 40 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 48 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x138100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM3)) (Extract 55 48 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 56 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x138300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM3)) (Extract 63 56 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 64 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x138500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM3)) (Extract 71 64 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 72 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x138700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM3)) (Extract 79 72 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 80 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x138900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM3)) (Extract 87 80 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 88 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x138b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM3)) (Extract 95 88 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 96 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138b00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x138d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM3)) (Extract 103 96 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 104 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138d00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x138f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM3)) (Extract 111 104 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 112 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138f00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x139100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM3)) (Extract 119 112 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 120 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x139300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM3)) (Extract 127 120 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM3))))
)

(* 0x001ceea7: PMOVMSKB ESI,XMM0 *)
(*    1896103: PMOVMSKB ESI,XMM0 *)
| 0x1ceea7 => Some (4,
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
	Move R_RSI (Concat (Extract 63 32 (Var R_RSI)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RSI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RSI)))
)

(* 0x001ceeab: PMOVMSKB EDX,XMM1 *)
(*    1896107: PMOVMSKB EDX,XMM1 *)
| 0x1ceeab => Some (4,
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
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX)))
)

(* 0x001ceeaf: PMOVMSKB R8D,XMM2 *)
(*    1896111: PMOVMSKB R8D,XMM2 *)
| 0x1ceeaf => Some (5,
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
	Move R_R8 (Concat (Extract 63 32 (Var R_R8)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_R8 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R8)))
)

(* 0x001ceeb4: PMOVMSKB ECX,XMM3 *)
(*    1896116: PMOVMSKB ECX,XMM3 *)
| 0x1ceeb4 => Some (4,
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
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x001ceeb8: SHL RDX,0x10 *)
(*    1896120: SHL RDX,0x10 *)
| 0x1ceeb8 => Some (4,
	Move (V_TEMP 0xda300) (BinOp OP_AND (Word 0x10 32) (Word 0x3f 32)) $;
	Move (V_TEMP 0xda400) (Var R_RDX) $;
	Move R_RDX (BinOp OP_LSHIFT (Var R_RDX) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xda300)))) $;
	Move (V_TEMP 0x5cb00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xda300)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5cc00) (BinOp OP_MINUS (Var (V_TEMP 0xda300)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5cd00) (BinOp OP_LSHIFT (Var (V_TEMP 0xda400)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x5cc00)))) $;
	Move (V_TEMP 0x5cf00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x5cd00)) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d000) (BinOp OP_XOR (Var (V_TEMP 0x5cb00)) (Word 1 8)) $;
	Move (V_TEMP 0x5d100) (BinOp OP_AND (Var (V_TEMP 0x5d000)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5d200) (BinOp OP_AND (Var (V_TEMP 0x5cb00)) (Var (V_TEMP 0x5cf00))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5d100)) (Var (V_TEMP 0x5d200)))) $;
	Move (V_TEMP 0x5d500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xda300)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5d600) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d800) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Var (V_TEMP 0x5d600))) $;
	Move (V_TEMP 0x5d900) (BinOp OP_XOR (Var (V_TEMP 0x5d500)) (Word 1 8)) $;
	Move (V_TEMP 0x5da00) (BinOp OP_AND (Var (V_TEMP 0x5d900)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5db00) (BinOp OP_AND (Var (V_TEMP 0x5d500)) (Var (V_TEMP 0x5d800))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5da00)) (Var (V_TEMP 0x5db00)))) $;
	Move (V_TEMP 0x58800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xda300)) (Word 0x0 32))) $;
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0x001ceebc: SHL RCX,0x10 *)
(*    1896124: SHL RCX,0x10 *)
| 0x1ceebc => Some (4,
	Move (V_TEMP 0xda300) (BinOp OP_AND (Word 0x10 32) (Word 0x3f 32)) $;
	Move (V_TEMP 0xda400) (Var R_RCX) $;
	Move R_RCX (BinOp OP_LSHIFT (Var R_RCX) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xda300)))) $;
	Move (V_TEMP 0x5cb00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xda300)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5cc00) (BinOp OP_MINUS (Var (V_TEMP 0xda300)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5cd00) (BinOp OP_LSHIFT (Var (V_TEMP 0xda400)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x5cc00)))) $;
	Move (V_TEMP 0x5cf00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x5cd00)) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d000) (BinOp OP_XOR (Var (V_TEMP 0x5cb00)) (Word 1 8)) $;
	Move (V_TEMP 0x5d100) (BinOp OP_AND (Var (V_TEMP 0x5d000)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5d200) (BinOp OP_AND (Var (V_TEMP 0x5cb00)) (Var (V_TEMP 0x5cf00))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5d100)) (Var (V_TEMP 0x5d200)))) $;
	Move (V_TEMP 0x5d500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xda300)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5d600) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d800) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Var (V_TEMP 0x5d600))) $;
	Move (V_TEMP 0x5d900) (BinOp OP_XOR (Var (V_TEMP 0x5d500)) (Word 1 8)) $;
	Move (V_TEMP 0x5da00) (BinOp OP_AND (Var (V_TEMP 0x5d900)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5db00) (BinOp OP_AND (Var (V_TEMP 0x5d500)) (Var (V_TEMP 0x5d800))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5da00)) (Var (V_TEMP 0x5db00)))) $;
	Move (V_TEMP 0x58800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xda300)) (Word 0x0 32))) $;
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0x001ceec0: OR RDX,RSI *)
(*    1896128: OR RDX,RSI *)
| 0x1ceec0 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RDX (BinOp OP_OR (Var R_RDX) (Var R_RSI)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001ceec3: OR RCX,R8 *)
(*    1896131: OR RCX,R8 *)
| 0x1ceec3 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RCX (BinOp OP_OR (Var R_RCX) (Var R_R8)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001ceec6: SHL RCX,0x20 *)
(*    1896134: SHL RCX,0x20 *)
| 0x1ceec6 => Some (4,
	Move (V_TEMP 0xda300) (BinOp OP_AND (Word 0x20 32) (Word 0x3f 32)) $;
	Move (V_TEMP 0xda400) (Var R_RCX) $;
	Move R_RCX (BinOp OP_LSHIFT (Var R_RCX) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xda300)))) $;
	Move (V_TEMP 0x5cb00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xda300)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5cc00) (BinOp OP_MINUS (Var (V_TEMP 0xda300)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5cd00) (BinOp OP_LSHIFT (Var (V_TEMP 0xda400)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x5cc00)))) $;
	Move (V_TEMP 0x5cf00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x5cd00)) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d000) (BinOp OP_XOR (Var (V_TEMP 0x5cb00)) (Word 1 8)) $;
	Move (V_TEMP 0x5d100) (BinOp OP_AND (Var (V_TEMP 0x5d000)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5d200) (BinOp OP_AND (Var (V_TEMP 0x5cb00)) (Var (V_TEMP 0x5cf00))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5d100)) (Var (V_TEMP 0x5d200)))) $;
	Move (V_TEMP 0x5d500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xda300)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5d600) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d800) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Var (V_TEMP 0x5d600))) $;
	Move (V_TEMP 0x5d900) (BinOp OP_XOR (Var (V_TEMP 0x5d500)) (Word 1 8)) $;
	Move (V_TEMP 0x5da00) (BinOp OP_AND (Var (V_TEMP 0x5d900)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5db00) (BinOp OP_AND (Var (V_TEMP 0x5d500)) (Var (V_TEMP 0x5d800))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5da00)) (Var (V_TEMP 0x5db00)))) $;
	Move (V_TEMP 0x58800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xda300)) (Word 0x0 32))) $;
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0x001ceeca: OR RDX,RCX *)
(*    1896138: OR RDX,RCX *)
| 0x1ceeca => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RDX (BinOp OP_OR (Var R_RDX) (Var R_RCX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001ceecd: MOV RCX,RDI *)
(*    1896141: MOV RCX,RDI *)
| 0x1ceecd => Some (3,
	Move R_RCX (Var R_RDI)
)

(* 0x001ceed0: XOR RCX,RAX *)
(*    1896144: XOR RCX,RAX *)
| 0x1ceed0 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RCX (BinOp OP_XOR (Var R_RCX) (Var R_RAX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001ceed3: MOV RSI,R11 *)
(*    1896147: MOV RSI,R11 *)
| 0x1ceed3 => Some (3,
	Move R_RSI (Var R_R11)
)

(* 0x001ceed6: SUB RSI,RAX *)
(*    1896150: SUB RSI,RAX *)
| 0x1ceed6 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RSI) (Var R_RAX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RSI) (Var R_RAX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RSI) (Var R_RAX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSI (BinOp OP_MINUS (Var R_RSI) (Var R_RAX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RSI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RSI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RSI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001ceed9: AND RAX,-0x40 *)
(*    1896153: AND RAX,-0x40 *)
| 0x1ceed9 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (BinOp OP_AND (Var R_RAX) (Word 0xffffffffffffffc0 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001ceedd: TEST RSI,-0x40 *)
(*    1896157: TEST RSI,-0x40 *)
| 0x1ceedd => Some (7,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5500) (BinOp OP_AND (Var R_RSI) (Word 0xffffffffffffffc0 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5500)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5500)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5500)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001ceee4: JZ 0x001ceef3 *)
(*    1896164: JZ 0x001ceef3 *)
| 0x1ceee4 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x1ceef3 64)
	) (* else *) (
		Nop
	)
)

(* 0x001ceee6: SAR RDX,CL *)
(*    1896166: SAR RDX,CL *)
| 0x1ceee6 => Some (3,
	Move (V_TEMP 0xd6400) (BinOp OP_AND (Extract 7 0 (Var R_RCX)) (Word 0x3f 8)) $;
	Move (V_TEMP 0xd6500) (Var R_RDX) $;
	Move R_RDX (BinOp OP_ARSHIFT (Var R_RDX) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xd6400)))) $;
	Move (V_TEMP 0x5de00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xd6400)) (Word 0x0 8))) $;
	Move (V_TEMP 0x5df00) (BinOp OP_MINUS (Var (V_TEMP 0xd6400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x5e000) (BinOp OP_ARSHIFT (Var (V_TEMP 0xd6500)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x5df00)))) $;
	Move (V_TEMP 0x5e100) (BinOp OP_AND (Var (V_TEMP 0x5e000)) (Word 0x1 64)) $;
	Move (V_TEMP 0x5e300) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5e100)) (Word 0x0 64))) $;
	Move (V_TEMP 0x5e400) (BinOp OP_XOR (Var (V_TEMP 0x5de00)) (Word 1 8)) $;
	Move (V_TEMP 0x5e500) (BinOp OP_AND (Var (V_TEMP 0x5e400)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5e600) (BinOp OP_AND (Var (V_TEMP 0x5de00)) (Var (V_TEMP 0x5e300))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5e500)) (Var (V_TEMP 0x5e600)))) $;
	Move (V_TEMP 0x5e900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xd6400)) (Word 0x1 8))) $;
	Move (V_TEMP 0x5ea00) (BinOp OP_XOR (Var (V_TEMP 0x5e900)) (Word 1 8)) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_AND (Var (V_TEMP 0x5ea00)) (Cast CAST_UNSIGNED 8 (Var R_OF)))) $;
	Move (V_TEMP 0x58800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xd6400)) (Word 0x0 8))) $;
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0x001ceee9: TEST RDX,RDX *)
(*    1896169: TEST RDX,RDX *)
| 0x1ceee9 => Some (3,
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

(* 0x001ceeec: JZ 0x001cef10 *)
(*    1896172: JZ 0x001cef10 *)
| 0x1ceeec => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x1cef10 64)
	) (* else *) (
		Nop
	)
)

(* 0x001ceeee: BSF RAX,RDX *)
(*    1896174: BSF RAX,RDX *)
| 0x1ceeee => Some (4,
	Move (V_TEMP 0x68900) (Word 0x0 64) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x68b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 0x1 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x68b00))) (
		Move R_RAX (Var (V_TEMP 0x68900))
	) (* else *) (
		Rep (Word 65 64) (
				Move (V_TEMP 0x68900) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND ((BinOp OP_RSHIFT (Var R_RDX) (Var (V_TEMP 0x68900)))) (Word 0x1 64))) (Word 0x0 64))))) (Var (V_TEMP 0x68900)) (BinOp OP_PLUS (Var (V_TEMP 0x68900)) (Word 0x1 64)))
			) $;
		Move R_RAX (Var (V_TEMP 0x68900))
	)
)

(* 0x001ceef2: RET *)
(*    1896178: RET *)
| 0x1ceef2 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001ceef3: BTS RDX,RSI *)
(*    1896179: BTS RDX,RSI *)
| 0x1ceef3 => Some (4,
	Move (V_TEMP 0x76f00) (BinOp OP_AND (Var R_RSI) (Word 0x3f 64)) $;
	Move (V_TEMP 0x77000) (BinOp OP_RSHIFT (Var R_RDX) (Var (V_TEMP 0x76f00))) $;
	Move (V_TEMP 0x77200) (BinOp OP_AND (Var (V_TEMP 0x77000)) (Word 0x1 64)) $;
	Move (V_TEMP 0x77300) (BinOp OP_LSHIFT (Word 0x1 64) (Var (V_TEMP 0x76f00))) $;
	Move R_RDX (BinOp OP_OR (Var R_RDX) (Var (V_TEMP 0x77300))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x77200)) (Word 0x0 64))))
)

(* 0x001ceef7: SAR RDX,CL *)
(*    1896183: SAR RDX,CL *)
| 0x1ceef7 => Some (3,
	Move (V_TEMP 0xd6400) (BinOp OP_AND (Extract 7 0 (Var R_RCX)) (Word 0x3f 8)) $;
	Move (V_TEMP 0xd6500) (Var R_RDX) $;
	Move R_RDX (BinOp OP_ARSHIFT (Var R_RDX) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xd6400)))) $;
	Move (V_TEMP 0x5de00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xd6400)) (Word 0x0 8))) $;
	Move (V_TEMP 0x5df00) (BinOp OP_MINUS (Var (V_TEMP 0xd6400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x5e000) (BinOp OP_ARSHIFT (Var (V_TEMP 0xd6500)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x5df00)))) $;
	Move (V_TEMP 0x5e100) (BinOp OP_AND (Var (V_TEMP 0x5e000)) (Word 0x1 64)) $;
	Move (V_TEMP 0x5e300) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5e100)) (Word 0x0 64))) $;
	Move (V_TEMP 0x5e400) (BinOp OP_XOR (Var (V_TEMP 0x5de00)) (Word 1 8)) $;
	Move (V_TEMP 0x5e500) (BinOp OP_AND (Var (V_TEMP 0x5e400)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5e600) (BinOp OP_AND (Var (V_TEMP 0x5de00)) (Var (V_TEMP 0x5e300))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5e500)) (Var (V_TEMP 0x5e600)))) $;
	Move (V_TEMP 0x5e900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xd6400)) (Word 0x1 8))) $;
	Move (V_TEMP 0x5ea00) (BinOp OP_XOR (Var (V_TEMP 0x5e900)) (Word 1 8)) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_AND (Var (V_TEMP 0x5ea00)) (Cast CAST_UNSIGNED 8 (Var R_OF)))) $;
	Move (V_TEMP 0x58800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xd6400)) (Word 0x0 8))) $;
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0x001ceefa: TEST RDX,RDX *)
(*    1896186: TEST RDX,RDX *)
| 0x1ceefa => Some (3,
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

(* 0x001ceefd: JZ 0x001cef10 *)
(*    1896189: JZ 0x001cef10 *)
| 0x1ceefd => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x1cef10 64)
	) (* else *) (
		Nop
	)
)

(* 0x001ceeff: BSF RAX,RDX *)
(*    1896191: BSF RAX,RDX *)
| 0x1ceeff => Some (4,
	Move (V_TEMP 0x68900) (Word 0x0 64) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x68b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 0x1 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x68b00))) (
		Move R_RAX (Var (V_TEMP 0x68900))
	) (* else *) (
		Rep (Word 65 64) (
				Move (V_TEMP 0x68900) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND ((BinOp OP_RSHIFT (Var R_RDX) (Var (V_TEMP 0x68900)))) (Word 0x1 64))) (Word 0x0 64))))) (Var (V_TEMP 0x68900)) (BinOp OP_PLUS (Var (V_TEMP 0x68900)) (Word 0x1 64)))
			) $;
		Move R_RAX (Var (V_TEMP 0x68900))
	)
)

(* 0x001cef03: RET *)
(*    1896195: RET *)
| 0x1cef03 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001cef10: PXOR XMM1,XMM1 *)
(*    1896208: PXOR XMM1,XMM1 *)
| 0x1cef10 => Some (4,
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (BinOp OP_XOR (Extract 127 0 (Var R_YMM1)) (Extract 127 0 (Var R_YMM1))))
)

(* 0x001cef14: PXOR XMM2,XMM2 *)
(*    1896212: PXOR XMM2,XMM2 *)
| 0x1cef14 => Some (4,
	Move R_YMM2 (Concat (Extract 255 128 (Var R_YMM2)) (BinOp OP_XOR (Extract 127 0 (Var R_YMM2)) (Extract 127 0 (Var R_YMM2))))
)

(* 0x001cef18: PXOR XMM3,XMM3 *)
(*    1896216: PXOR XMM3,XMM3 *)
| 0x1cef18 => Some (4,
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (BinOp OP_XOR (Extract 127 0 (Var R_YMM3)) (Extract 127 0 (Var R_YMM3))))
)

(* 0x001cef1c: NOP dword ptr [RAX] *)
(*    1896220: NOP dword ptr [RAX] *)
| 0x1cef1c => Some (4,
	Nop
)

(* 0x001cef20: ADD RAX,0x40 *)
(*    1896224: ADD RAX,0x40 *)
| 0x1cef20 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RAX) (Word 0x40 64)) (Var R_RAX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RAX) (Word 0x40 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x40 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_PLUS (Var R_RAX) (Word 0x40 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cef24: CMP R10,RAX *)
(*    1896228: CMP R10,RAX *)
| 0x1cef24 => Some (3,
	Move (V_TEMP 0x7e000) (Var R_R10) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7e000)) (Var R_RAX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e000)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RAX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RAX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7e200) (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RAX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e200)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cef27: JZ 0x001cef50 *)
(*    1896231: JZ 0x001cef50 *)
| 0x1cef27 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x1cef50 64)
	) (* else *) (
		Nop
	)
)

(* 0x001cef29: MOVDQA XMM0,xmmword ptr [RAX] *)
(*    1896233: MOVDQA XMM0,xmmword ptr [RAX] *)
| 0x1cef29 => Some (4,
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var R_RAX) LittleE 16) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Var (V_TEMP 0xd700)))
)

(* 0x001cef2d: PMINUB XMM0,xmmword ptr [RAX + 0x10] *)
(*    1896237: PMINUB XMM0,xmmword ptr [RAX + 0x10] *)
| 0x1cef2d => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x10 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x159200) (Var (V_TEMP 0xd700)) $;
	Move (V_TEMP 0x159300) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 7 0 (Var (V_TEMP 0x159200))) (Extract 7 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159300)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 7 0 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159300)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 7 0 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 8 (Var R_YMM0)) (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400)))) $;
	Move (V_TEMP 0x159400) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 15 8 (Var (V_TEMP 0x159200))) (Extract 15 8 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159400)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 15 8 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159400)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 15 8 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 16 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 7 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x159500) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 23 16 (Var (V_TEMP 0x159200))) (Extract 23 16 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159500)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 23 16 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159500)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 23 16 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 24 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 15 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x159600) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 24 (Var (V_TEMP 0x159200))) (Extract 31 24 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159600)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 31 24 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159600)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 31 24 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 32 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 23 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x159700) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 39 32 (Var (V_TEMP 0x159200))) (Extract 39 32 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159700)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 39 32 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159700)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 39 32 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 40 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 31 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x159800) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 47 40 (Var (V_TEMP 0x159200))) (Extract 47 40 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159800)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 47 40 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159800)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 47 40 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 48 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 39 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x159900) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 55 48 (Var (V_TEMP 0x159200))) (Extract 55 48 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159900)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 55 48 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159900)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 55 48 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 56 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 47 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x159a00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 63 56 (Var (V_TEMP 0x159200))) (Extract 63 56 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159a00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 63 56 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159a00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 63 56 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 64 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 55 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x159b00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 71 64 (Var (V_TEMP 0x159200))) (Extract 71 64 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159b00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 71 64 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159b00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 71 64 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 72 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 63 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x159c00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 79 72 (Var (V_TEMP 0x159200))) (Extract 79 72 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159c00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 79 72 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159c00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 79 72 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 80 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 71 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x159d00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 87 80 (Var (V_TEMP 0x159200))) (Extract 87 80 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159d00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 87 80 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159d00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 87 80 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 88 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 79 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x159e00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 95 88 (Var (V_TEMP 0x159200))) (Extract 95 88 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159e00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 95 88 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159e00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 95 88 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 96 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 87 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x159f00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 103 96 (Var (V_TEMP 0x159200))) (Extract 103 96 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159f00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 103 96 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159f00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 103 96 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 104 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 95 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x15a000) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 111 104 (Var (V_TEMP 0x159200))) (Extract 111 104 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x15a000)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 111 104 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x15a000)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 111 104 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 112 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 103 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x15a100) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 119 112 (Var (V_TEMP 0x159200))) (Extract 119 112 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x15a100)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 119 112 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x15a100)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 119 112 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 120 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 111 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x15a200) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 127 120 (Var (V_TEMP 0x159200))) (Extract 127 120 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x15a200)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 127 120 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x15a200)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 127 120 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 119 0 (Var R_YMM0))))
)

(* 0x001cef32: PMINUB XMM0,xmmword ptr [RAX + 0x20] *)
(*    1896242: PMINUB XMM0,xmmword ptr [RAX + 0x20] *)
| 0x1cef32 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x20 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x159200) (Var (V_TEMP 0xd700)) $;
	Move (V_TEMP 0x159300) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 7 0 (Var (V_TEMP 0x159200))) (Extract 7 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159300)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 7 0 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159300)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 7 0 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 8 (Var R_YMM0)) (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400)))) $;
	Move (V_TEMP 0x159400) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 15 8 (Var (V_TEMP 0x159200))) (Extract 15 8 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159400)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 15 8 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159400)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 15 8 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 16 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 7 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x159500) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 23 16 (Var (V_TEMP 0x159200))) (Extract 23 16 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159500)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 23 16 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159500)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 23 16 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 24 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 15 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x159600) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 24 (Var (V_TEMP 0x159200))) (Extract 31 24 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159600)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 31 24 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159600)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 31 24 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 32 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 23 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x159700) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 39 32 (Var (V_TEMP 0x159200))) (Extract 39 32 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159700)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 39 32 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159700)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 39 32 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 40 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 31 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x159800) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 47 40 (Var (V_TEMP 0x159200))) (Extract 47 40 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159800)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 47 40 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159800)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 47 40 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 48 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 39 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x159900) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 55 48 (Var (V_TEMP 0x159200))) (Extract 55 48 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159900)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 55 48 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159900)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 55 48 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 56 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 47 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x159a00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 63 56 (Var (V_TEMP 0x159200))) (Extract 63 56 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159a00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 63 56 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159a00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 63 56 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 64 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 55 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x159b00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 71 64 (Var (V_TEMP 0x159200))) (Extract 71 64 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159b00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 71 64 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159b00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 71 64 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 72 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 63 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x159c00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 79 72 (Var (V_TEMP 0x159200))) (Extract 79 72 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159c00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 79 72 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159c00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 79 72 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 80 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 71 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x159d00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 87 80 (Var (V_TEMP 0x159200))) (Extract 87 80 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159d00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 87 80 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159d00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 87 80 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 88 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 79 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x159e00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 95 88 (Var (V_TEMP 0x159200))) (Extract 95 88 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159e00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 95 88 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159e00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 95 88 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 96 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 87 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x159f00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 103 96 (Var (V_TEMP 0x159200))) (Extract 103 96 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159f00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 103 96 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159f00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 103 96 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 104 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 95 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x15a000) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 111 104 (Var (V_TEMP 0x159200))) (Extract 111 104 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x15a000)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 111 104 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x15a000)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 111 104 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 112 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 103 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x15a100) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 119 112 (Var (V_TEMP 0x159200))) (Extract 119 112 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x15a100)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 119 112 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x15a100)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 119 112 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 120 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 111 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x15a200) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 127 120 (Var (V_TEMP 0x159200))) (Extract 127 120 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x15a200)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 127 120 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x15a200)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 127 120 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 119 0 (Var R_YMM0))))
)

(* 0x001cef37: PMINUB XMM0,xmmword ptr [RAX + 0x30] *)
(*    1896247: PMINUB XMM0,xmmword ptr [RAX + 0x30] *)
| 0x1cef37 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x30 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x159200) (Var (V_TEMP 0xd700)) $;
	Move (V_TEMP 0x159300) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 7 0 (Var (V_TEMP 0x159200))) (Extract 7 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159300)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 7 0 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159300)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 7 0 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 8 (Var R_YMM0)) (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400)))) $;
	Move (V_TEMP 0x159400) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 15 8 (Var (V_TEMP 0x159200))) (Extract 15 8 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159400)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 15 8 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159400)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 15 8 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 16 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 7 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x159500) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 23 16 (Var (V_TEMP 0x159200))) (Extract 23 16 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159500)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 23 16 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159500)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 23 16 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 24 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 15 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x159600) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 24 (Var (V_TEMP 0x159200))) (Extract 31 24 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159600)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 31 24 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159600)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 31 24 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 32 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 23 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x159700) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 39 32 (Var (V_TEMP 0x159200))) (Extract 39 32 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159700)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 39 32 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159700)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 39 32 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 40 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 31 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x159800) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 47 40 (Var (V_TEMP 0x159200))) (Extract 47 40 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159800)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 47 40 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159800)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 47 40 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 48 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 39 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x159900) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 55 48 (Var (V_TEMP 0x159200))) (Extract 55 48 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159900)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 55 48 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159900)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 55 48 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 56 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 47 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x159a00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 63 56 (Var (V_TEMP 0x159200))) (Extract 63 56 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159a00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 63 56 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159a00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 63 56 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 64 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 55 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x159b00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 71 64 (Var (V_TEMP 0x159200))) (Extract 71 64 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159b00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 71 64 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159b00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 71 64 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 72 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 63 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x159c00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 79 72 (Var (V_TEMP 0x159200))) (Extract 79 72 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159c00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 79 72 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159c00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 79 72 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 80 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 71 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x159d00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 87 80 (Var (V_TEMP 0x159200))) (Extract 87 80 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159d00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 87 80 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159d00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 87 80 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 88 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 79 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x159e00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 95 88 (Var (V_TEMP 0x159200))) (Extract 95 88 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159e00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 95 88 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159e00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 95 88 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 96 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 87 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x159f00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 103 96 (Var (V_TEMP 0x159200))) (Extract 103 96 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x159f00)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 103 96 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x159f00)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 103 96 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 104 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 95 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x15a000) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 111 104 (Var (V_TEMP 0x159200))) (Extract 111 104 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x15a000)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 111 104 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x15a000)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 111 104 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 112 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 103 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x15a100) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 119 112 (Var (V_TEMP 0x159200))) (Extract 119 112 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x15a100)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 119 112 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x15a100)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 119 112 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 120 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 111 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x15a200) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 127 120 (Var (V_TEMP 0x159200))) (Extract 127 120 (Var R_YMM0)))) $;
	Move (V_TEMP 0x0) (Var (V_TEMP 0x15a200)) $;
	Move (V_TEMP 0x100) (BinOp OP_TIMES (Var (V_TEMP 0x0)) (Extract 127 120 (Var (V_TEMP 0x159200)))) $;
	Move (V_TEMP 0x200) (BinOp OP_XOR (Var (V_TEMP 0x15a200)) (Word 1 8)) $;
	Move (V_TEMP 0x300) (Var (V_TEMP 0x200)) $;
	Move (V_TEMP 0x400) (BinOp OP_TIMES (Var (V_TEMP 0x300)) (Extract 127 120 (Var R_YMM0))) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (BinOp OP_OR (Var (V_TEMP 0x100)) (Var (V_TEMP 0x400))) (Extract 119 0 (Var R_YMM0))))
)

(* 0x001cef3c: PCMPEQB XMM0,XMM3 *)
(*    1896252: PCMPEQB XMM0,XMM3 *)
| 0x1cef3c => Some (4,
	Move (V_TEMP 0x139500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var R_YMM3)))) $;
	Move R_YMM0 (Concat (Extract 255 8 (Var R_YMM0)) (BinOp OP_TIMES (Var (V_TEMP 0x139500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x139700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var R_YMM3)))) $;
	Move R_YMM0 (Concat (Extract 255 16 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var R_YMM3)))) $;
	Move R_YMM0 (Concat (Extract 255 24 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var R_YMM3)))) $;
	Move R_YMM0 (Concat (Extract 255 32 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var R_YMM3)))) $;
	Move R_YMM0 (Concat (Extract 255 40 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var R_YMM3)))) $;
	Move R_YMM0 (Concat (Extract 255 48 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var R_YMM3)))) $;
	Move R_YMM0 (Concat (Extract 255 56 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var R_YMM3)))) $;
	Move R_YMM0 (Concat (Extract 255 64 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var R_YMM3)))) $;
	Move R_YMM0 (Concat (Extract 255 72 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var R_YMM3)))) $;
	Move R_YMM0 (Concat (Extract 255 80 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13a900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var R_YMM3)))) $;
	Move R_YMM0 (Concat (Extract 255 88 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13ab00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var R_YMM3)))) $;
	Move R_YMM0 (Concat (Extract 255 96 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ab00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13ad00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var R_YMM3)))) $;
	Move R_YMM0 (Concat (Extract 255 104 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ad00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13af00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var R_YMM3)))) $;
	Move R_YMM0 (Concat (Extract 255 112 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13af00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13b100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var R_YMM3)))) $;
	Move R_YMM0 (Concat (Extract 255 120 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x13b300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var R_YMM3)))) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM0))))
)

(* 0x001cef40: PMOVMSKB EDX,XMM0 *)
(*    1896256: PMOVMSKB EDX,XMM0 *)
| 0x1cef40 => Some (4,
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
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX)))
)

(* 0x001cef44: TEST EDX,EDX *)
(*    1896260: TEST EDX,EDX *)
| 0x1cef44 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5b00) (BinOp OP_AND (Extract 31 0 (Var R_RDX)) (Extract 31 0 (Var R_RDX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5b00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cef46: JNZ 0x001cefb0 *)
(*    1896262: JNZ 0x001cefb0 *)
| 0x1cef46 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x1cefb0 64)
	) (* else *) (
		Nop
	)
)

(* 0x001cef48: JMP 0x001cef20 *)
(*    1896264: JMP 0x001cef20 *)
| 0x1cef48 => Some (2,
	Jmp (Word 0x1cef20 64)
)

(* 0x001cef50: CMP R11,RAX *)
(*    1896272: CMP R11,RAX *)
| 0x1cef50 => Some (3,
	Move (V_TEMP 0x7e000) (Var R_R11) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7e000)) (Var R_RAX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e000)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RAX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RAX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7e200) (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RAX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e200)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cef53: JZ 0x001cef92 *)
(*    1896275: JZ 0x001cef92 *)
| 0x1cef53 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x1cef92 64)
	) (* else *) (
		Nop
	)
)

(* 0x001cef55: PXOR XMM0,XMM0 *)
(*    1896277: PXOR XMM0,XMM0 *)
| 0x1cef55 => Some (4,
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (BinOp OP_XOR (Extract 127 0 (Var R_YMM0)) (Extract 127 0 (Var R_YMM0))))
)

(* 0x001cef59: PCMPEQB XMM0,xmmword ptr [RAX] *)
(*    1896281: PCMPEQB XMM0,xmmword ptr [RAX] *)
| 0x1cef59 => Some (4,
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var R_RAX) LittleE 16) $;
	Move (V_TEMP 0x137400) (Var (V_TEMP 0xd700)) $;
	Move (V_TEMP 0x137500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 8 (Var R_YMM0)) (BinOp OP_TIMES (Var (V_TEMP 0x137500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x137700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 16 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x137900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 24 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x137b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 32 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x137d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 40 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x137f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 48 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x138100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 56 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x138300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 64 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x138500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 72 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x138700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 80 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x138900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 88 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x138b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 96 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138b00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x138d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 104 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138d00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x138f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 112 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138f00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 120 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM0))))
)

(* 0x001cef5d: PCMPEQB XMM1,xmmword ptr [RAX + 0x10] *)
(*    1896285: PCMPEQB XMM1,xmmword ptr [RAX + 0x10] *)
| 0x1cef5d => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x10 64)) $;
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

(* 0x001cef62: PCMPEQB XMM2,xmmword ptr [RAX + 0x20] *)
(*    1896290: PCMPEQB XMM2,xmmword ptr [RAX + 0x20] *)
| 0x1cef62 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x20 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x137400) (Var (V_TEMP 0xd700)) $;
	Move (V_TEMP 0x137500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM2)) (Extract 7 0 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 8 (Var R_YMM2)) (BinOp OP_TIMES (Var (V_TEMP 0x137500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x137700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM2)) (Extract 15 8 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 16 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x137900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM2)) (Extract 23 16 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 24 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x137b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM2)) (Extract 31 24 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 32 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x137d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM2)) (Extract 39 32 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 40 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x137f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM2)) (Extract 47 40 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 48 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x138100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM2)) (Extract 55 48 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 56 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x138300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM2)) (Extract 63 56 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 64 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x138500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM2)) (Extract 71 64 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 72 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x138700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM2)) (Extract 79 72 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 80 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x138900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM2)) (Extract 87 80 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 88 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x138b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM2)) (Extract 95 88 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 96 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138b00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x138d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM2)) (Extract 103 96 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 104 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138d00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x138f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM2)) (Extract 111 104 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 112 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138f00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x139100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM2)) (Extract 119 112 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 120 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x139300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM2)) (Extract 127 120 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 128 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM2))))
)

(* 0x001cef67: PCMPEQB XMM3,xmmword ptr [RAX + 0x30] *)
(*    1896295: PCMPEQB XMM3,xmmword ptr [RAX + 0x30] *)
| 0x1cef67 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x30 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x137400) (Var (V_TEMP 0xd700)) $;
	Move (V_TEMP 0x137500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM3)) (Extract 7 0 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 8 (Var R_YMM3)) (BinOp OP_TIMES (Var (V_TEMP 0x137500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x137700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM3)) (Extract 15 8 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 16 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x137900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM3)) (Extract 23 16 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 24 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x137b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM3)) (Extract 31 24 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 32 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x137d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM3)) (Extract 39 32 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 40 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x137f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM3)) (Extract 47 40 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 48 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x138100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM3)) (Extract 55 48 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 56 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x138300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM3)) (Extract 63 56 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 64 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x138500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM3)) (Extract 71 64 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 72 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x138700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM3)) (Extract 79 72 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 80 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x138900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM3)) (Extract 87 80 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 88 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x138b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM3)) (Extract 95 88 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 96 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138b00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x138d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM3)) (Extract 103 96 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 104 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138d00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x138f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM3)) (Extract 111 104 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 112 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138f00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x139100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM3)) (Extract 119 112 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 120 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x139300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM3)) (Extract 127 120 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM3))))
)

(* 0x001cef6c: PMOVMSKB ESI,XMM0 *)
(*    1896300: PMOVMSKB ESI,XMM0 *)
| 0x1cef6c => Some (4,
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
	Move R_RSI (Concat (Extract 63 32 (Var R_RSI)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RSI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RSI)))
)

(* 0x001cef70: PMOVMSKB EDX,XMM1 *)
(*    1896304: PMOVMSKB EDX,XMM1 *)
| 0x1cef70 => Some (4,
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
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX)))
)

(* 0x001cef74: PMOVMSKB R8D,XMM2 *)
(*    1896308: PMOVMSKB R8D,XMM2 *)
| 0x1cef74 => Some (5,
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
	Move R_R8 (Concat (Extract 63 32 (Var R_R8)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_R8 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R8)))
)

(* 0x001cef79: PMOVMSKB ECX,XMM3 *)
(*    1896313: PMOVMSKB ECX,XMM3 *)
| 0x1cef79 => Some (4,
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
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x001cef7d: SHL RDX,0x10 *)
(*    1896317: SHL RDX,0x10 *)
| 0x1cef7d => Some (4,
	Move (V_TEMP 0xda300) (BinOp OP_AND (Word 0x10 32) (Word 0x3f 32)) $;
	Move (V_TEMP 0xda400) (Var R_RDX) $;
	Move R_RDX (BinOp OP_LSHIFT (Var R_RDX) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xda300)))) $;
	Move (V_TEMP 0x5cb00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xda300)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5cc00) (BinOp OP_MINUS (Var (V_TEMP 0xda300)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5cd00) (BinOp OP_LSHIFT (Var (V_TEMP 0xda400)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x5cc00)))) $;
	Move (V_TEMP 0x5cf00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x5cd00)) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d000) (BinOp OP_XOR (Var (V_TEMP 0x5cb00)) (Word 1 8)) $;
	Move (V_TEMP 0x5d100) (BinOp OP_AND (Var (V_TEMP 0x5d000)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5d200) (BinOp OP_AND (Var (V_TEMP 0x5cb00)) (Var (V_TEMP 0x5cf00))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5d100)) (Var (V_TEMP 0x5d200)))) $;
	Move (V_TEMP 0x5d500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xda300)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5d600) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d800) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Var (V_TEMP 0x5d600))) $;
	Move (V_TEMP 0x5d900) (BinOp OP_XOR (Var (V_TEMP 0x5d500)) (Word 1 8)) $;
	Move (V_TEMP 0x5da00) (BinOp OP_AND (Var (V_TEMP 0x5d900)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5db00) (BinOp OP_AND (Var (V_TEMP 0x5d500)) (Var (V_TEMP 0x5d800))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5da00)) (Var (V_TEMP 0x5db00)))) $;
	Move (V_TEMP 0x58800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xda300)) (Word 0x0 32))) $;
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0x001cef81: SHL RCX,0x10 *)
(*    1896321: SHL RCX,0x10 *)
| 0x1cef81 => Some (4,
	Move (V_TEMP 0xda300) (BinOp OP_AND (Word 0x10 32) (Word 0x3f 32)) $;
	Move (V_TEMP 0xda400) (Var R_RCX) $;
	Move R_RCX (BinOp OP_LSHIFT (Var R_RCX) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xda300)))) $;
	Move (V_TEMP 0x5cb00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xda300)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5cc00) (BinOp OP_MINUS (Var (V_TEMP 0xda300)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5cd00) (BinOp OP_LSHIFT (Var (V_TEMP 0xda400)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x5cc00)))) $;
	Move (V_TEMP 0x5cf00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x5cd00)) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d000) (BinOp OP_XOR (Var (V_TEMP 0x5cb00)) (Word 1 8)) $;
	Move (V_TEMP 0x5d100) (BinOp OP_AND (Var (V_TEMP 0x5d000)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5d200) (BinOp OP_AND (Var (V_TEMP 0x5cb00)) (Var (V_TEMP 0x5cf00))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5d100)) (Var (V_TEMP 0x5d200)))) $;
	Move (V_TEMP 0x5d500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xda300)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5d600) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d800) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Var (V_TEMP 0x5d600))) $;
	Move (V_TEMP 0x5d900) (BinOp OP_XOR (Var (V_TEMP 0x5d500)) (Word 1 8)) $;
	Move (V_TEMP 0x5da00) (BinOp OP_AND (Var (V_TEMP 0x5d900)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5db00) (BinOp OP_AND (Var (V_TEMP 0x5d500)) (Var (V_TEMP 0x5d800))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5da00)) (Var (V_TEMP 0x5db00)))) $;
	Move (V_TEMP 0x58800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xda300)) (Word 0x0 32))) $;
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0x001cef85: OR RDX,RSI *)
(*    1896325: OR RDX,RSI *)
| 0x1cef85 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RDX (BinOp OP_OR (Var R_RDX) (Var R_RSI)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cef88: OR RCX,R8 *)
(*    1896328: OR RCX,R8 *)
| 0x1cef88 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RCX (BinOp OP_OR (Var R_RCX) (Var R_R8)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cef8b: SHL RCX,0x20 *)
(*    1896331: SHL RCX,0x20 *)
| 0x1cef8b => Some (4,
	Move (V_TEMP 0xda300) (BinOp OP_AND (Word 0x20 32) (Word 0x3f 32)) $;
	Move (V_TEMP 0xda400) (Var R_RCX) $;
	Move R_RCX (BinOp OP_LSHIFT (Var R_RCX) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xda300)))) $;
	Move (V_TEMP 0x5cb00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xda300)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5cc00) (BinOp OP_MINUS (Var (V_TEMP 0xda300)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5cd00) (BinOp OP_LSHIFT (Var (V_TEMP 0xda400)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x5cc00)))) $;
	Move (V_TEMP 0x5cf00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x5cd00)) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d000) (BinOp OP_XOR (Var (V_TEMP 0x5cb00)) (Word 1 8)) $;
	Move (V_TEMP 0x5d100) (BinOp OP_AND (Var (V_TEMP 0x5d000)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5d200) (BinOp OP_AND (Var (V_TEMP 0x5cb00)) (Var (V_TEMP 0x5cf00))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5d100)) (Var (V_TEMP 0x5d200)))) $;
	Move (V_TEMP 0x5d500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xda300)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5d600) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d800) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Var (V_TEMP 0x5d600))) $;
	Move (V_TEMP 0x5d900) (BinOp OP_XOR (Var (V_TEMP 0x5d500)) (Word 1 8)) $;
	Move (V_TEMP 0x5da00) (BinOp OP_AND (Var (V_TEMP 0x5d900)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5db00) (BinOp OP_AND (Var (V_TEMP 0x5d500)) (Var (V_TEMP 0x5d800))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5da00)) (Var (V_TEMP 0x5db00)))) $;
	Move (V_TEMP 0x58800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xda300)) (Word 0x0 32))) $;
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0x001cef8f: OR RDX,RCX *)
(*    1896335: OR RDX,RCX *)
| 0x1cef8f => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RDX (BinOp OP_OR (Var R_RDX) (Var R_RCX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cef92: BTS RDX,R11 *)
(*    1896338: BTS RDX,R11 *)
| 0x1cef92 => Some (4,
	Move (V_TEMP 0x76f00) (BinOp OP_AND (Var R_R11) (Word 0x3f 64)) $;
	Move (V_TEMP 0x77000) (BinOp OP_RSHIFT (Var R_RDX) (Var (V_TEMP 0x76f00))) $;
	Move (V_TEMP 0x77200) (BinOp OP_AND (Var (V_TEMP 0x77000)) (Word 0x1 64)) $;
	Move (V_TEMP 0x77300) (BinOp OP_LSHIFT (Word 0x1 64) (Var (V_TEMP 0x76f00))) $;
	Move R_RDX (BinOp OP_OR (Var R_RDX) (Var (V_TEMP 0x77300))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x77200)) (Word 0x0 64))))
)

(* 0x001cef96: BSF RDX,RDX *)
(*    1896342: BSF RDX,RDX *)
| 0x1cef96 => Some (4,
	Move (V_TEMP 0x68900) (Word 0x0 64) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x68b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 0x1 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x68b00))) (
		Move R_RDX (Var (V_TEMP 0x68900))
	) (* else *) (
		Rep (Word 65 64) (
				Move (V_TEMP 0x68900) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND ((BinOp OP_RSHIFT (Var R_RDX) (Var (V_TEMP 0x68900)))) (Word 0x1 64))) (Word 0x0 64))))) (Var (V_TEMP 0x68900)) (BinOp OP_PLUS (Var (V_TEMP 0x68900)) (Word 0x1 64)))
			) $;
		Move R_RDX (Var (V_TEMP 0x68900))
	)
)

(* 0x001cef9a: ADD RAX,RDX *)
(*    1896346: ADD RAX,RDX *)
| 0x1cef9a => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RAX) (Var R_RDX)) (Var R_RAX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RAX) (Var R_RDX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_PLUS (Var R_RAX) (Var R_RDX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cef9d: SUB RAX,RDI *)
(*    1896349: SUB RAX,RDI *)
| 0x1cef9d => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RAX) (Var R_RDI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Var R_RDI)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Var R_RDI)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_MINUS (Var R_RAX) (Var R_RDI)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cefa0: RET *)
(*    1896352: RET *)
| 0x1cefa0 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001cefb0: PXOR XMM0,XMM0 *)
(*    1896368: PXOR XMM0,XMM0 *)
| 0x1cefb0 => Some (4,
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (BinOp OP_XOR (Extract 127 0 (Var R_YMM0)) (Extract 127 0 (Var R_YMM0))))
)

(* 0x001cefb4: PCMPEQB XMM0,xmmword ptr [RAX] *)
(*    1896372: PCMPEQB XMM0,xmmword ptr [RAX] *)
| 0x1cefb4 => Some (4,
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var R_RAX) LittleE 16) $;
	Move (V_TEMP 0x137400) (Var (V_TEMP 0xd700)) $;
	Move (V_TEMP 0x137500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 8 (Var R_YMM0)) (BinOp OP_TIMES (Var (V_TEMP 0x137500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x137700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 16 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x137900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 24 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x137b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 32 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x137d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 40 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x137f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 48 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x138100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 56 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x138300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 64 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x138500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 72 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x138700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 80 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x138900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 88 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x138b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 96 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138b00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x138d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 104 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138d00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x138f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 112 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138f00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 120 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM0)))) $;
	Move (V_TEMP 0x139300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM0))))
)

(* 0x001cefb8: PCMPEQB XMM1,xmmword ptr [RAX + 0x10] *)
(*    1896376: PCMPEQB XMM1,xmmword ptr [RAX + 0x10] *)
| 0x1cefb8 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x10 64)) $;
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

(* 0x001cefbd: PCMPEQB XMM2,xmmword ptr [RAX + 0x20] *)
(*    1896381: PCMPEQB XMM2,xmmword ptr [RAX + 0x20] *)
| 0x1cefbd => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x20 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x137400) (Var (V_TEMP 0xd700)) $;
	Move (V_TEMP 0x137500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM2)) (Extract 7 0 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 8 (Var R_YMM2)) (BinOp OP_TIMES (Var (V_TEMP 0x137500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x137700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM2)) (Extract 15 8 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 16 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x137900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM2)) (Extract 23 16 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 24 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x137b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM2)) (Extract 31 24 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 32 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x137d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM2)) (Extract 39 32 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 40 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x137f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM2)) (Extract 47 40 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 48 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x138100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM2)) (Extract 55 48 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 56 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x138300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM2)) (Extract 63 56 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 64 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x138500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM2)) (Extract 71 64 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 72 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x138700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM2)) (Extract 79 72 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 80 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x138900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM2)) (Extract 87 80 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 88 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x138b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM2)) (Extract 95 88 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 96 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138b00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x138d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM2)) (Extract 103 96 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 104 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138d00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x138f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM2)) (Extract 111 104 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 112 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138f00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x139100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM2)) (Extract 119 112 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 120 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM2)))) $;
	Move (V_TEMP 0x139300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM2)) (Extract 127 120 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM2 (Concat (Extract 255 128 (Var R_YMM2)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM2))))
)

(* 0x001cefc2: PCMPEQB XMM3,xmmword ptr [RAX + 0x30] *)
(*    1896386: PCMPEQB XMM3,xmmword ptr [RAX + 0x30] *)
| 0x1cefc2 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x30 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move (V_TEMP 0x137400) (Var (V_TEMP 0xd700)) $;
	Move (V_TEMP 0x137500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM3)) (Extract 7 0 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 8 (Var R_YMM3)) (BinOp OP_TIMES (Var (V_TEMP 0x137500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x137700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM3)) (Extract 15 8 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 16 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x137900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM3)) (Extract 23 16 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 24 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x137b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM3)) (Extract 31 24 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 32 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x137d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM3)) (Extract 39 32 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 40 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x137f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM3)) (Extract 47 40 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 48 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x137f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x138100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM3)) (Extract 55 48 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 56 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x138300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM3)) (Extract 63 56 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 64 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x138500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM3)) (Extract 71 64 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 72 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x138700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM3)) (Extract 79 72 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 80 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x138900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM3)) (Extract 87 80 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 88 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x138b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM3)) (Extract 95 88 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 96 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138b00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x138d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM3)) (Extract 103 96 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 104 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138d00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x138f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM3)) (Extract 111 104 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 112 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x138f00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x139100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM3)) (Extract 119 112 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 120 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM3)))) $;
	Move (V_TEMP 0x139300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM3)) (Extract 127 120 (Var (V_TEMP 0x137400))))) $;
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM3))))
)

(* 0x001cefc7: PMOVMSKB ESI,XMM0 *)
(*    1896391: PMOVMSKB ESI,XMM0 *)
| 0x1cefc7 => Some (4,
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
	Move R_RSI (Concat (Extract 63 32 (Var R_RSI)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RSI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RSI)))
)

(* 0x001cefcb: PMOVMSKB EDX,XMM1 *)
(*    1896395: PMOVMSKB EDX,XMM1 *)
| 0x1cefcb => Some (4,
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
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX)))
)

(* 0x001cefcf: PMOVMSKB R8D,XMM2 *)
(*    1896399: PMOVMSKB R8D,XMM2 *)
| 0x1cefcf => Some (5,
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
	Move R_R8 (Concat (Extract 63 32 (Var R_R8)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_R8 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R8)))
)

(* 0x001cefd4: PMOVMSKB ECX,XMM3 *)
(*    1896404: PMOVMSKB ECX,XMM3 *)
| 0x1cefd4 => Some (4,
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
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x001cefd8: SHL RDX,0x10 *)
(*    1896408: SHL RDX,0x10 *)
| 0x1cefd8 => Some (4,
	Move (V_TEMP 0xda300) (BinOp OP_AND (Word 0x10 32) (Word 0x3f 32)) $;
	Move (V_TEMP 0xda400) (Var R_RDX) $;
	Move R_RDX (BinOp OP_LSHIFT (Var R_RDX) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xda300)))) $;
	Move (V_TEMP 0x5cb00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xda300)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5cc00) (BinOp OP_MINUS (Var (V_TEMP 0xda300)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5cd00) (BinOp OP_LSHIFT (Var (V_TEMP 0xda400)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x5cc00)))) $;
	Move (V_TEMP 0x5cf00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x5cd00)) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d000) (BinOp OP_XOR (Var (V_TEMP 0x5cb00)) (Word 1 8)) $;
	Move (V_TEMP 0x5d100) (BinOp OP_AND (Var (V_TEMP 0x5d000)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5d200) (BinOp OP_AND (Var (V_TEMP 0x5cb00)) (Var (V_TEMP 0x5cf00))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5d100)) (Var (V_TEMP 0x5d200)))) $;
	Move (V_TEMP 0x5d500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xda300)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5d600) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d800) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Var (V_TEMP 0x5d600))) $;
	Move (V_TEMP 0x5d900) (BinOp OP_XOR (Var (V_TEMP 0x5d500)) (Word 1 8)) $;
	Move (V_TEMP 0x5da00) (BinOp OP_AND (Var (V_TEMP 0x5d900)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5db00) (BinOp OP_AND (Var (V_TEMP 0x5d500)) (Var (V_TEMP 0x5d800))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5da00)) (Var (V_TEMP 0x5db00)))) $;
	Move (V_TEMP 0x58800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xda300)) (Word 0x0 32))) $;
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0x001cefdc: SHL RCX,0x10 *)
(*    1896412: SHL RCX,0x10 *)
| 0x1cefdc => Some (4,
	Move (V_TEMP 0xda300) (BinOp OP_AND (Word 0x10 32) (Word 0x3f 32)) $;
	Move (V_TEMP 0xda400) (Var R_RCX) $;
	Move R_RCX (BinOp OP_LSHIFT (Var R_RCX) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xda300)))) $;
	Move (V_TEMP 0x5cb00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xda300)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5cc00) (BinOp OP_MINUS (Var (V_TEMP 0xda300)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5cd00) (BinOp OP_LSHIFT (Var (V_TEMP 0xda400)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x5cc00)))) $;
	Move (V_TEMP 0x5cf00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x5cd00)) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d000) (BinOp OP_XOR (Var (V_TEMP 0x5cb00)) (Word 1 8)) $;
	Move (V_TEMP 0x5d100) (BinOp OP_AND (Var (V_TEMP 0x5d000)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5d200) (BinOp OP_AND (Var (V_TEMP 0x5cb00)) (Var (V_TEMP 0x5cf00))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5d100)) (Var (V_TEMP 0x5d200)))) $;
	Move (V_TEMP 0x5d500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xda300)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5d600) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d800) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Var (V_TEMP 0x5d600))) $;
	Move (V_TEMP 0x5d900) (BinOp OP_XOR (Var (V_TEMP 0x5d500)) (Word 1 8)) $;
	Move (V_TEMP 0x5da00) (BinOp OP_AND (Var (V_TEMP 0x5d900)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5db00) (BinOp OP_AND (Var (V_TEMP 0x5d500)) (Var (V_TEMP 0x5d800))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5da00)) (Var (V_TEMP 0x5db00)))) $;
	Move (V_TEMP 0x58800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xda300)) (Word 0x0 32))) $;
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0x001cefe0: OR RDX,RSI *)
(*    1896416: OR RDX,RSI *)
| 0x1cefe0 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RDX (BinOp OP_OR (Var R_RDX) (Var R_RSI)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cefe3: OR RCX,R8 *)
(*    1896419: OR RCX,R8 *)
| 0x1cefe3 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RCX (BinOp OP_OR (Var R_RCX) (Var R_R8)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cefe6: SHL RCX,0x20 *)
(*    1896422: SHL RCX,0x20 *)
| 0x1cefe6 => Some (4,
	Move (V_TEMP 0xda300) (BinOp OP_AND (Word 0x20 32) (Word 0x3f 32)) $;
	Move (V_TEMP 0xda400) (Var R_RCX) $;
	Move R_RCX (BinOp OP_LSHIFT (Var R_RCX) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xda300)))) $;
	Move (V_TEMP 0x5cb00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xda300)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5cc00) (BinOp OP_MINUS (Var (V_TEMP 0xda300)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5cd00) (BinOp OP_LSHIFT (Var (V_TEMP 0xda400)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x5cc00)))) $;
	Move (V_TEMP 0x5cf00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x5cd00)) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d000) (BinOp OP_XOR (Var (V_TEMP 0x5cb00)) (Word 1 8)) $;
	Move (V_TEMP 0x5d100) (BinOp OP_AND (Var (V_TEMP 0x5d000)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5d200) (BinOp OP_AND (Var (V_TEMP 0x5cb00)) (Var (V_TEMP 0x5cf00))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5d100)) (Var (V_TEMP 0x5d200)))) $;
	Move (V_TEMP 0x5d500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xda300)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5d600) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d800) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Var (V_TEMP 0x5d600))) $;
	Move (V_TEMP 0x5d900) (BinOp OP_XOR (Var (V_TEMP 0x5d500)) (Word 1 8)) $;
	Move (V_TEMP 0x5da00) (BinOp OP_AND (Var (V_TEMP 0x5d900)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5db00) (BinOp OP_AND (Var (V_TEMP 0x5d500)) (Var (V_TEMP 0x5d800))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5da00)) (Var (V_TEMP 0x5db00)))) $;
	Move (V_TEMP 0x58800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xda300)) (Word 0x0 32))) $;
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0x001cefea: OR RDX,RCX *)
(*    1896426: OR RDX,RCX *)
| 0x1cefea => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RDX (BinOp OP_OR (Var R_RDX) (Var R_RCX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001cefed: BSF RDX,RDX *)
(*    1896429: BSF RDX,RDX *)
| 0x1cefed => Some (4,
	Move (V_TEMP 0x68900) (Word 0x0 64) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x68b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 0x1 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x68b00))) (
		Move R_RDX (Var (V_TEMP 0x68900))
	) (* else *) (
		Rep (Word 65 64) (
				Move (V_TEMP 0x68900) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND ((BinOp OP_RSHIFT (Var R_RDX) (Var (V_TEMP 0x68900)))) (Word 0x1 64))) (Word 0x0 64))))) (Var (V_TEMP 0x68900)) (BinOp OP_PLUS (Var (V_TEMP 0x68900)) (Word 0x1 64)))
			) $;
		Move R_RDX (Var (V_TEMP 0x68900))
	)
)

(* 0x001ceff1: ADD RAX,RDX *)
(*    1896433: ADD RAX,RDX *)
| 0x1ceff1 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RAX) (Var R_RDX)) (Var R_RAX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RAX) (Var R_RDX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_PLUS (Var R_RAX) (Var R_RDX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001ceff4: SUB RAX,RDI *)
(*    1896436: SUB RAX,RDI *)
| 0x1ceff4 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RAX) (Var R_RDI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Var R_RDI)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Var R_RDI)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_MINUS (Var R_RAX) (Var R_RDI)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001ceff7: RET *)
(*    1896439: RET *)
| 0x1ceff7 => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx strnlen_sse2_amd64.
Proof. Picinae_typecheck. Qed.
