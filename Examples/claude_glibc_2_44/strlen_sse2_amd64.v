(* Automatically generated with pcode2coq
arch: amd64
file: libc.so.6
SHA256: 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
function: FUN_001c9110
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition strlen_sse2_amd64 : program := fun _ a => match a with

(* 0x001c9110: ENDBR64 *)
(*    1872144: ENDBR64 *)
| 0x1c9110 => Some (4,
	Nop
)

(* 0x001c9114: PXOR XMM0,XMM0 *)
(*    1872148: PXOR XMM0,XMM0 *)
| 0x1c9114 => Some (4,
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (BinOp OP_XOR (Extract 127 0 (Var R_YMM0)) (Extract 127 0 (Var R_YMM0))))
)

(* 0x001c9118: PXOR XMM1,XMM1 *)
(*    1872152: PXOR XMM1,XMM1 *)
| 0x1c9118 => Some (4,
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (BinOp OP_XOR (Extract 127 0 (Var R_YMM1)) (Extract 127 0 (Var R_YMM1))))
)

(* 0x001c911c: PXOR XMM2,XMM2 *)
(*    1872156: PXOR XMM2,XMM2 *)
| 0x1c911c => Some (4,
	Move R_YMM2 (Concat (Extract 255 128 (Var R_YMM2)) (BinOp OP_XOR (Extract 127 0 (Var R_YMM2)) (Extract 127 0 (Var R_YMM2))))
)

(* 0x001c9120: PXOR XMM3,XMM3 *)
(*    1872160: PXOR XMM3,XMM3 *)
| 0x1c9120 => Some (4,
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (BinOp OP_XOR (Extract 127 0 (Var R_YMM3)) (Extract 127 0 (Var R_YMM3))))
)

(* 0x001c9124: MOV RAX,RDI *)
(*    1872164: MOV RAX,RDI *)
| 0x1c9124 => Some (3,
	Move R_RAX (Var R_RDI)
)

(* 0x001c9127: MOV RCX,RDI *)
(*    1872167: MOV RCX,RDI *)
| 0x1c9127 => Some (3,
	Move R_RCX (Var R_RDI)
)

(* 0x001c912a: AND RCX,0xfff *)
(*    1872170: AND RCX,0xfff *)
| 0x1c912a => Some (7,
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

(* 0x001c9131: CMP RCX,0xfcf *)
(*    1872177: CMP RCX,0xfcf *)
| 0x1c9131 => Some (7,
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

(* 0x001c9138: JA 0x001c91a0 *)
(*    1872184: JA 0x001c91a0 *)
| 0x1c9138 => Some (2,
	Move (V_TEMP 0x25200) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x25400) (BinOp OP_XOR (Var (V_TEMP 0x25200)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25400))) (
		Jmp (Word 0x1c91a0 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c913a: MOVDQU XMM4,xmmword ptr [RAX] *)
(*    1872186: MOVDQU XMM4,xmmword ptr [RAX] *)
| 0x1c913a => Some (4,
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var R_RAX) LittleE 16) $;
	Move R_YMM4 (Concat (Extract 255 128 (Var R_YMM4)) (Var (V_TEMP 0xd700)))
)

(* 0x001c913e: PCMPEQB XMM4,XMM0 *)
(*    1872190: PCMPEQB XMM4,XMM0 *)
| 0x1c913e => Some (4,
	Move (V_TEMP 0x139500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM4)) (Extract 7 0 (Var R_YMM0)))) $;
	Move R_YMM4 (Concat (Extract 255 8 (Var R_YMM4)) (BinOp OP_TIMES (Var (V_TEMP 0x139500)) (Word 0xff 8))) $;
	Move (V_TEMP 0x139700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM4)) (Extract 15 8 (Var R_YMM0)))) $;
	Move R_YMM4 (Concat (Extract 255 16 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139700)) (Word 0xff 8)) (Extract 7 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x139900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM4)) (Extract 23 16 (Var R_YMM0)))) $;
	Move R_YMM4 (Concat (Extract 255 24 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139900)) (Word 0xff 8)) (Extract 15 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x139b00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM4)) (Extract 31 24 (Var R_YMM0)))) $;
	Move R_YMM4 (Concat (Extract 255 32 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139b00)) (Word 0xff 8)) (Extract 23 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x139d00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM4)) (Extract 39 32 (Var R_YMM0)))) $;
	Move R_YMM4 (Concat (Extract 255 40 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139d00)) (Word 0xff 8)) (Extract 31 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x139f00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM4)) (Extract 47 40 (Var R_YMM0)))) $;
	Move R_YMM4 (Concat (Extract 255 48 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x139f00)) (Word 0xff 8)) (Extract 39 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x13a100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM4)) (Extract 55 48 (Var R_YMM0)))) $;
	Move R_YMM4 (Concat (Extract 255 56 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a100)) (Word 0xff 8)) (Extract 47 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x13a300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM4)) (Extract 63 56 (Var R_YMM0)))) $;
	Move R_YMM4 (Concat (Extract 255 64 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a300)) (Word 0xff 8)) (Extract 55 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x13a500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM4)) (Extract 71 64 (Var R_YMM0)))) $;
	Move R_YMM4 (Concat (Extract 255 72 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a500)) (Word 0xff 8)) (Extract 63 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x13a700) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM4)) (Extract 79 72 (Var R_YMM0)))) $;
	Move R_YMM4 (Concat (Extract 255 80 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a700)) (Word 0xff 8)) (Extract 71 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x13a900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM4)) (Extract 87 80 (Var R_YMM0)))) $;
	Move R_YMM4 (Concat (Extract 255 88 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13a900)) (Word 0xff 8)) (Extract 79 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x13ab00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM4)) (Extract 95 88 (Var R_YMM0)))) $;
	Move R_YMM4 (Concat (Extract 255 96 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ab00)) (Word 0xff 8)) (Extract 87 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x13ad00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM4)) (Extract 103 96 (Var R_YMM0)))) $;
	Move R_YMM4 (Concat (Extract 255 104 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13ad00)) (Word 0xff 8)) (Extract 95 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x13af00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM4)) (Extract 111 104 (Var R_YMM0)))) $;
	Move R_YMM4 (Concat (Extract 255 112 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13af00)) (Word 0xff 8)) (Extract 103 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x13b100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM4)) (Extract 119 112 (Var R_YMM0)))) $;
	Move R_YMM4 (Concat (Extract 255 120 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b100)) (Word 0xff 8)) (Extract 111 0 (Var R_YMM4)))) $;
	Move (V_TEMP 0x13b300) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM4)) (Extract 127 120 (Var R_YMM0)))) $;
	Move R_YMM4 (Concat (Extract 255 128 (Var R_YMM4)) (Concat (BinOp OP_TIMES (Var (V_TEMP 0x13b300)) (Word 0xff 8)) (Extract 119 0 (Var R_YMM4))))
)

(* 0x001c9142: PMOVMSKB EDX,XMM4 *)
(*    1872194: PMOVMSKB EDX,XMM4 *)
| 0x1c9142 => Some (4,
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
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x15cc00)))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX)))
)

(* 0x001c9146: TEST EDX,EDX *)
(*    1872198: TEST EDX,EDX *)
| 0x1c9146 => Some (2,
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

(* 0x001c9148: JZ 0x001c914e *)
(*    1872200: JZ 0x001c914e *)
| 0x1c9148 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x1c914e 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c914a: BSF EAX,EDX *)
(*    1872202: BSF EAX,EDX *)
| 0x1c914a => Some (3,
	Move (V_TEMP 0x68200) (Word 0x0 32) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x68400) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 0x1 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x68400))) (
		Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x68200))) $;
		Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
	) (* else *) (
		Rep (Word 33 32) (
				Move (V_TEMP 0x68200) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND ((BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Var (V_TEMP 0x68200)))) (Word 0x1 32))) (Word 0x0 32))))) (Var (V_TEMP 0x68200)) (BinOp OP_PLUS (Var (V_TEMP 0x68200)) (Word 0x1 32)))
			) $;
		Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x68200))) $;
		Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
	)
)

(* 0x001c914d: RET *)
(*    1872205: RET *)
| 0x1c914d => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001c914e: AND RAX,-0x10 *)
(*    1872206: AND RAX,-0x10 *)
| 0x1c914e => Some (4,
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

(* 0x001c9152: PCMPEQB XMM1,xmmword ptr [RAX + 0x10] *)
(*    1872210: PCMPEQB XMM1,xmmword ptr [RAX + 0x10] *)
| 0x1c9152 => Some (5,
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

(* 0x001c9157: PCMPEQB XMM2,xmmword ptr [RAX + 0x20] *)
(*    1872215: PCMPEQB XMM2,xmmword ptr [RAX + 0x20] *)
| 0x1c9157 => Some (5,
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

(* 0x001c915c: PCMPEQB XMM3,xmmword ptr [RAX + 0x30] *)
(*    1872220: PCMPEQB XMM3,xmmword ptr [RAX + 0x30] *)
| 0x1c915c => Some (5,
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

(* 0x001c9161: PMOVMSKB EDX,XMM1 *)
(*    1872225: PMOVMSKB EDX,XMM1 *)
| 0x1c9161 => Some (4,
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

(* 0x001c9165: PMOVMSKB R8D,XMM2 *)
(*    1872229: PMOVMSKB R8D,XMM2 *)
| 0x1c9165 => Some (5,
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

(* 0x001c916a: PMOVMSKB ECX,XMM3 *)
(*    1872234: PMOVMSKB ECX,XMM3 *)
| 0x1c916a => Some (4,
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

(* 0x001c916e: SHL RDX,0x10 *)
(*    1872238: SHL RDX,0x10 *)
| 0x1c916e => Some (4,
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

(* 0x001c9172: SHL RCX,0x10 *)
(*    1872242: SHL RCX,0x10 *)
| 0x1c9172 => Some (4,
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

(* 0x001c9176: OR RCX,R8 *)
(*    1872246: OR RCX,R8 *)
| 0x1c9176 => Some (3,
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

(* 0x001c9179: SHL RCX,0x20 *)
(*    1872249: SHL RCX,0x20 *)
| 0x1c9179 => Some (4,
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

(* 0x001c917d: OR RDX,RCX *)
(*    1872253: OR RDX,RCX *)
| 0x1c917d => Some (3,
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

(* 0x001c9180: MOV RCX,RDI *)
(*    1872256: MOV RCX,RDI *)
| 0x1c9180 => Some (3,
	Move R_RCX (Var R_RDI)
)

(* 0x001c9183: XOR RCX,RAX *)
(*    1872259: XOR RCX,RAX *)
| 0x1c9183 => Some (3,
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

(* 0x001c9186: AND RAX,-0x40 *)
(*    1872262: AND RAX,-0x40 *)
| 0x1c9186 => Some (4,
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

(* 0x001c918a: SAR RDX,CL *)
(*    1872266: SAR RDX,CL *)
| 0x1c918a => Some (3,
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

(* 0x001c918d: TEST RDX,RDX *)
(*    1872269: TEST RDX,RDX *)
| 0x1c918d => Some (3,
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

(* 0x001c9190: JZ 0x001c9210 *)
(*    1872272: JZ 0x001c9210 *)
| 0x1c9190 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x1c9210 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c9192: BSF RAX,RDX *)
(*    1872274: BSF RAX,RDX *)
| 0x1c9192 => Some (4,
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

(* 0x001c9196: RET *)
(*    1872278: RET *)
| 0x1c9196 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001c91a0: AND RAX,-0x40 *)
(*    1872288: AND RAX,-0x40 *)
| 0x1c91a0 => Some (4,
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

(* 0x001c91a4: PCMPEQB XMM0,xmmword ptr [RAX] *)
(*    1872292: PCMPEQB XMM0,xmmword ptr [RAX] *)
| 0x1c91a4 => Some (4,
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

(* 0x001c91a8: PCMPEQB XMM1,xmmword ptr [RAX + 0x10] *)
(*    1872296: PCMPEQB XMM1,xmmword ptr [RAX + 0x10] *)
| 0x1c91a8 => Some (5,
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

(* 0x001c91ad: PCMPEQB XMM2,xmmword ptr [RAX + 0x20] *)
(*    1872301: PCMPEQB XMM2,xmmword ptr [RAX + 0x20] *)
| 0x1c91ad => Some (5,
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

(* 0x001c91b2: PCMPEQB XMM3,xmmword ptr [RAX + 0x30] *)
(*    1872306: PCMPEQB XMM3,xmmword ptr [RAX + 0x30] *)
| 0x1c91b2 => Some (5,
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

(* 0x001c91b7: PMOVMSKB ESI,XMM0 *)
(*    1872311: PMOVMSKB ESI,XMM0 *)
| 0x1c91b7 => Some (4,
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

(* 0x001c91bb: PMOVMSKB EDX,XMM1 *)
(*    1872315: PMOVMSKB EDX,XMM1 *)
| 0x1c91bb => Some (4,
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

(* 0x001c91bf: PMOVMSKB R8D,XMM2 *)
(*    1872319: PMOVMSKB R8D,XMM2 *)
| 0x1c91bf => Some (5,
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

(* 0x001c91c4: PMOVMSKB ECX,XMM3 *)
(*    1872324: PMOVMSKB ECX,XMM3 *)
| 0x1c91c4 => Some (4,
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

(* 0x001c91c8: SHL RDX,0x10 *)
(*    1872328: SHL RDX,0x10 *)
| 0x1c91c8 => Some (4,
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

(* 0x001c91cc: SHL RCX,0x10 *)
(*    1872332: SHL RCX,0x10 *)
| 0x1c91cc => Some (4,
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

(* 0x001c91d0: OR RDX,RSI *)
(*    1872336: OR RDX,RSI *)
| 0x1c91d0 => Some (3,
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

(* 0x001c91d3: OR RCX,R8 *)
(*    1872339: OR RCX,R8 *)
| 0x1c91d3 => Some (3,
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

(* 0x001c91d6: SHL RCX,0x20 *)
(*    1872342: SHL RCX,0x20 *)
| 0x1c91d6 => Some (4,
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

(* 0x001c91da: OR RDX,RCX *)
(*    1872346: OR RDX,RCX *)
| 0x1c91da => Some (3,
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

(* 0x001c91dd: MOV RCX,RDI *)
(*    1872349: MOV RCX,RDI *)
| 0x1c91dd => Some (3,
	Move R_RCX (Var R_RDI)
)

(* 0x001c91e0: XOR RCX,RAX *)
(*    1872352: XOR RCX,RAX *)
| 0x1c91e0 => Some (3,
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

(* 0x001c91e3: AND RAX,-0x40 *)
(*    1872355: AND RAX,-0x40 *)
| 0x1c91e3 => Some (4,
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

(* 0x001c91e7: SAR RDX,CL *)
(*    1872359: SAR RDX,CL *)
| 0x1c91e7 => Some (3,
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

(* 0x001c91ea: TEST RDX,RDX *)
(*    1872362: TEST RDX,RDX *)
| 0x1c91ea => Some (3,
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

(* 0x001c91ed: JZ 0x001c9200 *)
(*    1872365: JZ 0x001c9200 *)
| 0x1c91ed => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x1c9200 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c91ef: BSF RAX,RDX *)
(*    1872367: BSF RAX,RDX *)
| 0x1c91ef => Some (4,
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

(* 0x001c91f3: RET *)
(*    1872371: RET *)
| 0x1c91f3 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001c9200: PXOR XMM1,XMM1 *)
(*    1872384: PXOR XMM1,XMM1 *)
| 0x1c9200 => Some (4,
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (BinOp OP_XOR (Extract 127 0 (Var R_YMM1)) (Extract 127 0 (Var R_YMM1))))
)

(* 0x001c9204: PXOR XMM2,XMM2 *)
(*    1872388: PXOR XMM2,XMM2 *)
| 0x1c9204 => Some (4,
	Move R_YMM2 (Concat (Extract 255 128 (Var R_YMM2)) (BinOp OP_XOR (Extract 127 0 (Var R_YMM2)) (Extract 127 0 (Var R_YMM2))))
)

(* 0x001c9208: PXOR XMM3,XMM3 *)
(*    1872392: PXOR XMM3,XMM3 *)
| 0x1c9208 => Some (4,
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (BinOp OP_XOR (Extract 127 0 (Var R_YMM3)) (Extract 127 0 (Var R_YMM3))))
)

(* 0x001c920c: NOP dword ptr [RAX] *)
(*    1872396: NOP dword ptr [RAX] *)
| 0x1c920c => Some (4,
	Nop
)

(* 0x001c9210: MOVDQA XMM0,xmmword ptr [RAX + 0x40] *)
(*    1872400: MOVDQA XMM0,xmmword ptr [RAX + 0x40] *)
| 0x1c9210 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x40 64)) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 16) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Var (V_TEMP 0xd700)))
)

(* 0x001c9215: PMINUB XMM0,xmmword ptr [RAX + 0x50] *)
(*    1872405: PMINUB XMM0,xmmword ptr [RAX + 0x50] *)
| 0x1c9215 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x50 64)) $;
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

(* 0x001c921a: PMINUB XMM0,xmmword ptr [RAX + 0x60] *)
(*    1872410: PMINUB XMM0,xmmword ptr [RAX + 0x60] *)
| 0x1c921a => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x60 64)) $;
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

(* 0x001c921f: PMINUB XMM0,xmmword ptr [RAX + 0x70] *)
(*    1872415: PMINUB XMM0,xmmword ptr [RAX + 0x70] *)
| 0x1c921f => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x70 64)) $;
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

(* 0x001c9224: PCMPEQB XMM0,XMM3 *)
(*    1872420: PCMPEQB XMM0,XMM3 *)
| 0x1c9224 => Some (4,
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

(* 0x001c9228: PMOVMSKB EDX,XMM0 *)
(*    1872424: PMOVMSKB EDX,XMM0 *)
| 0x1c9228 => Some (4,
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

(* 0x001c922c: TEST EDX,EDX *)
(*    1872428: TEST EDX,EDX *)
| 0x1c922c => Some (2,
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

(* 0x001c922e: JNZ 0x001c9260 *)
(*    1872430: JNZ 0x001c9260 *)
| 0x1c922e => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x1c9260 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c9230: SUB RAX,-0x80 *)
(*    1872432: SUB RAX,-0x80 *)
| 0x1c9230 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RAX) (Word 0xffffffffffffff80 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Word 0xffffffffffffff80 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Word 0xffffffffffffff80 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xffffffffffffff80 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_MINUS (Var R_RAX) (Word 0xffffffffffffff80 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001c9234: MOVDQA XMM0,xmmword ptr [RAX] *)
(*    1872436: MOVDQA XMM0,xmmword ptr [RAX] *)
| 0x1c9234 => Some (4,
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var R_RAX) LittleE 16) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Var (V_TEMP 0xd700)))
)

(* 0x001c9238: PMINUB XMM0,xmmword ptr [RAX + 0x10] *)
(*    1872440: PMINUB XMM0,xmmword ptr [RAX + 0x10] *)
| 0x1c9238 => Some (5,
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

(* 0x001c923d: PMINUB XMM0,xmmword ptr [RAX + 0x20] *)
(*    1872445: PMINUB XMM0,xmmword ptr [RAX + 0x20] *)
| 0x1c923d => Some (5,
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

(* 0x001c9242: PMINUB XMM0,xmmword ptr [RAX + 0x30] *)
(*    1872450: PMINUB XMM0,xmmword ptr [RAX + 0x30] *)
| 0x1c9242 => Some (5,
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

(* 0x001c9247: PCMPEQB XMM0,XMM3 *)
(*    1872455: PCMPEQB XMM0,XMM3 *)
| 0x1c9247 => Some (4,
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

(* 0x001c924b: PMOVMSKB EDX,XMM0 *)
(*    1872459: PMOVMSKB EDX,XMM0 *)
| 0x1c924b => Some (4,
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

(* 0x001c924f: TEST EDX,EDX *)
(*    1872463: TEST EDX,EDX *)
| 0x1c924f => Some (2,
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

(* 0x001c9251: JNZ 0x001c9264 *)
(*    1872465: JNZ 0x001c9264 *)
| 0x1c9251 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x1c9264 64)
	) (* else *) (
		Nop
	)
)

(* 0x001c9253: JMP 0x001c9210 *)
(*    1872467: JMP 0x001c9210 *)
| 0x1c9253 => Some (2,
	Jmp (Word 0x1c9210 64)
)

(* 0x001c9260: ADD RAX,0x40 *)
(*    1872480: ADD RAX,0x40 *)
| 0x1c9260 => Some (4,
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

(* 0x001c9264: PXOR XMM0,XMM0 *)
(*    1872484: PXOR XMM0,XMM0 *)
| 0x1c9264 => Some (4,
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (BinOp OP_XOR (Extract 127 0 (Var R_YMM0)) (Extract 127 0 (Var R_YMM0))))
)

(* 0x001c9268: PCMPEQB XMM0,xmmword ptr [RAX] *)
(*    1872488: PCMPEQB XMM0,xmmword ptr [RAX] *)
| 0x1c9268 => Some (4,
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

(* 0x001c926c: PCMPEQB XMM1,xmmword ptr [RAX + 0x10] *)
(*    1872492: PCMPEQB XMM1,xmmword ptr [RAX + 0x10] *)
| 0x1c926c => Some (5,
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

(* 0x001c9271: PCMPEQB XMM2,xmmword ptr [RAX + 0x20] *)
(*    1872497: PCMPEQB XMM2,xmmword ptr [RAX + 0x20] *)
| 0x1c9271 => Some (5,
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

(* 0x001c9276: PCMPEQB XMM3,xmmword ptr [RAX + 0x30] *)
(*    1872502: PCMPEQB XMM3,xmmword ptr [RAX + 0x30] *)
| 0x1c9276 => Some (5,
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

(* 0x001c927b: PMOVMSKB ESI,XMM0 *)
(*    1872507: PMOVMSKB ESI,XMM0 *)
| 0x1c927b => Some (4,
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

(* 0x001c927f: PMOVMSKB EDX,XMM1 *)
(*    1872511: PMOVMSKB EDX,XMM1 *)
| 0x1c927f => Some (4,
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

(* 0x001c9283: PMOVMSKB R8D,XMM2 *)
(*    1872515: PMOVMSKB R8D,XMM2 *)
| 0x1c9283 => Some (5,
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

(* 0x001c9288: PMOVMSKB ECX,XMM3 *)
(*    1872520: PMOVMSKB ECX,XMM3 *)
| 0x1c9288 => Some (4,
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

(* 0x001c928c: SHL RDX,0x10 *)
(*    1872524: SHL RDX,0x10 *)
| 0x1c928c => Some (4,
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

(* 0x001c9290: SHL RCX,0x10 *)
(*    1872528: SHL RCX,0x10 *)
| 0x1c9290 => Some (4,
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

(* 0x001c9294: OR RDX,RSI *)
(*    1872532: OR RDX,RSI *)
| 0x1c9294 => Some (3,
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

(* 0x001c9297: OR RCX,R8 *)
(*    1872535: OR RCX,R8 *)
| 0x1c9297 => Some (3,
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

(* 0x001c929a: SHL RCX,0x20 *)
(*    1872538: SHL RCX,0x20 *)
| 0x1c929a => Some (4,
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

(* 0x001c929e: OR RDX,RCX *)
(*    1872542: OR RDX,RCX *)
| 0x1c929e => Some (3,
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

(* 0x001c92a1: BSF RDX,RDX *)
(*    1872545: BSF RDX,RDX *)
| 0x1c92a1 => Some (4,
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

(* 0x001c92a5: ADD RAX,RDX *)
(*    1872549: ADD RAX,RDX *)
| 0x1c92a5 => Some (3,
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

(* 0x001c92a8: SUB RAX,RDI *)
(*    1872552: SUB RAX,RDI *)
| 0x1c92a8 => Some (3,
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

(* 0x001c92ab: RET *)
(*    1872555: RET *)
| 0x1c92ab => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx strlen_sse2_amd64.
Proof. Picinae_typecheck. Qed.
