(* Automatically generated with pcode2coq
arch: amd64
file: libc.so.6
SHA256: 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
function: FUN_0029f400
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition strlen_avx2_amd64 : program := fun _ a => match a with

(* 0x0029f400: ENDBR64 *)
(*    2749440: ENDBR64 *)
| 0x29f400 => Some (4,
	Nop
)

(* 0x0029f404: MOV EAX,EDI *)
(*    2749444: MOV EAX,EDI *)
| 0x29f404 => Some (2,
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Extract 31 0 (Var R_RDI))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029f406: MOV RDX,RDI *)
(*    2749446: MOV RDX,RDI *)
| 0x29f406 => Some (3,
	Move R_RDX (Var R_RDI)
)

(* 0x0029f409: VPXOR XMM0,XMM0,XMM0 *)
(*    2749449: VPXOR XMM0,XMM0,XMM0 *)
| 0x29f409 => Some (4,
	Move (V_TEMP 0x265100) (BinOp OP_XOR (Extract 127 0 (Var R_YMM0)) (Extract 127 0 (Var R_YMM0))) $;
	Move R_YMM0 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x265100))))
)

(* 0x0029f40d: AND EAX,0xfff *)
(*    2749453: AND EAX,0xfff *)
| 0x29f40d => Some (5,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xfff 32))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f412: CMP EAX,0xfe0 *)
(*    2749458: CMP EAX,0xfe0 *)
| 0x29f412 => Some (5,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RAX)) (Word 0xfe0 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Word 0xfe0 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Word 0xfe0 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xfe0 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x7bf00) (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Word 0xfe0 32)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7bf00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7bf00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7bf00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f417: JA 0x0029f550 *)
(*    2749463: JA 0x0029f550 *)
| 0x29f417 => Some (6,
	Move (V_TEMP 0x25200) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x25400) (BinOp OP_XOR (Var (V_TEMP 0x25200)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25400))) (
		Jmp (Word 0x29f550 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029f41d: VPCMPEQB YMM1,YMM0,ymmword ptr [RDI] *)
(*    2749469: VPCMPEQB YMM1,YMM0,ymmword ptr [RDI] *)
| 0x29f41d => Some (4,
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var R_RDI) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM0)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM0)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM0)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM0)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM0)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM0)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM0)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM0)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM0)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM0)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM0)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM0)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM0)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM0)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM0)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM0)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029f421: VPMOVMSKB EAX,YMM1 *)
(*    2749473: VPMOVMSKB EAX,YMM1 *)
| 0x29f421 => Some (4,
	Move (V_TEMP 0x351f00) (Word 0x0 32) $;
	Move (V_TEMP 0x352300) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffe 32)) $;
	Move (V_TEMP 0x352000) (BinOp OP_RSHIFT (Var R_YMM1) (Word 7 256)) $;
	Move (V_TEMP 0x352100) (Extract 7 0 (Var (V_TEMP 0x352000))) $;
	Move (V_TEMP 0x352200) (BinOp OP_AND (Var (V_TEMP 0x352100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352200))) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352300)) (Var (V_TEMP 0x352400))) $;
	Move (V_TEMP 0x352800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffd 32)) $;
	Move (V_TEMP 0x352500) (BinOp OP_RSHIFT (Var R_YMM1) (Word 15 256)) $;
	Move (V_TEMP 0x352600) (Extract 7 0 (Var (V_TEMP 0x352500))) $;
	Move (V_TEMP 0x352700) (BinOp OP_AND (Var (V_TEMP 0x352600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352700))) $;
	Move (V_TEMP 0x352a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x352900)) (Word 0x1 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352800)) (Var (V_TEMP 0x352a00))) $;
	Move (V_TEMP 0x352e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffb 32)) $;
	Move (V_TEMP 0x352b00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 23 256)) $;
	Move (V_TEMP 0x352c00) (Extract 7 0 (Var (V_TEMP 0x352b00))) $;
	Move (V_TEMP 0x352d00) (BinOp OP_AND (Var (V_TEMP 0x352c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352d00))) $;
	Move (V_TEMP 0x353000) (BinOp OP_LSHIFT (Var (V_TEMP 0x352f00)) (Word 0x2 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352e00)) (Var (V_TEMP 0x353000))) $;
	Move (V_TEMP 0x353400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffff7 32)) $;
	Move (V_TEMP 0x353100) (BinOp OP_RSHIFT (Var R_YMM1) (Word 31 256)) $;
	Move (V_TEMP 0x353200) (Extract 7 0 (Var (V_TEMP 0x353100))) $;
	Move (V_TEMP 0x353300) (BinOp OP_AND (Var (V_TEMP 0x353200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x353500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353300))) $;
	Move (V_TEMP 0x353600) (BinOp OP_LSHIFT (Var (V_TEMP 0x353500)) (Word 0x3 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x353400)) (Var (V_TEMP 0x353600))) $;
	Move (V_TEMP 0x353a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffef 32)) $;
	Move (V_TEMP 0x353700) (BinOp OP_RSHIFT (Var R_YMM1) (Word 39 256)) $;
	Move (V_TEMP 0x353800) (Extract 7 0 (Var (V_TEMP 0x353700))) $;
	Move (V_TEMP 0x353900) (BinOp OP_AND (Var (V_TEMP 0x353800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x353b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353900))) $;
	Move (V_TEMP 0x353c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x353b00)) (Word 0x4 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x353a00)) (Var (V_TEMP 0x353c00))) $;
	Move (V_TEMP 0x354000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffdf 32)) $;
	Move (V_TEMP 0x353d00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 47 256)) $;
	Move (V_TEMP 0x353e00) (Extract 7 0 (Var (V_TEMP 0x353d00))) $;
	Move (V_TEMP 0x353f00) (BinOp OP_AND (Var (V_TEMP 0x353e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353f00))) $;
	Move (V_TEMP 0x354200) (BinOp OP_LSHIFT (Var (V_TEMP 0x354100)) (Word 0x5 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354000)) (Var (V_TEMP 0x354200))) $;
	Move (V_TEMP 0x354600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffbf 32)) $;
	Move (V_TEMP 0x354300) (BinOp OP_RSHIFT (Var R_YMM1) (Word 55 256)) $;
	Move (V_TEMP 0x354400) (Extract 7 0 (Var (V_TEMP 0x354300))) $;
	Move (V_TEMP 0x354500) (BinOp OP_AND (Var (V_TEMP 0x354400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x354500))) $;
	Move (V_TEMP 0x354800) (BinOp OP_LSHIFT (Var (V_TEMP 0x354700)) (Word 0x6 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354600)) (Var (V_TEMP 0x354800))) $;
	Move (V_TEMP 0x354c00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffff7f 32)) $;
	Move (V_TEMP 0x354900) (BinOp OP_RSHIFT (Var R_YMM1) (Word 63 256)) $;
	Move (V_TEMP 0x354a00) (Extract 7 0 (Var (V_TEMP 0x354900))) $;
	Move (V_TEMP 0x354b00) (BinOp OP_AND (Var (V_TEMP 0x354a00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354d00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x354b00))) $;
	Move (V_TEMP 0x354e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x354d00)) (Word 0x7 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354c00)) (Var (V_TEMP 0x354e00))) $;
	Move (V_TEMP 0x355200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffeff 32)) $;
	Move (V_TEMP 0x354f00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 71 256)) $;
	Move (V_TEMP 0x355000) (Extract 7 0 (Var (V_TEMP 0x354f00))) $;
	Move (V_TEMP 0x355100) (BinOp OP_AND (Var (V_TEMP 0x355000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355100))) $;
	Move (V_TEMP 0x355400) (BinOp OP_LSHIFT (Var (V_TEMP 0x355300)) (Word 0x8 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355200)) (Var (V_TEMP 0x355400))) $;
	Move (V_TEMP 0x355800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffdff 32)) $;
	Move (V_TEMP 0x355500) (BinOp OP_RSHIFT (Var R_YMM1) (Word 79 256)) $;
	Move (V_TEMP 0x355600) (Extract 7 0 (Var (V_TEMP 0x355500))) $;
	Move (V_TEMP 0x355700) (BinOp OP_AND (Var (V_TEMP 0x355600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355700))) $;
	Move (V_TEMP 0x355a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x355900)) (Word 0x9 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355800)) (Var (V_TEMP 0x355a00))) $;
	Move (V_TEMP 0x355e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffbff 32)) $;
	Move (V_TEMP 0x355b00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 87 256)) $;
	Move (V_TEMP 0x355c00) (Extract 7 0 (Var (V_TEMP 0x355b00))) $;
	Move (V_TEMP 0x355d00) (BinOp OP_AND (Var (V_TEMP 0x355c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355d00))) $;
	Move (V_TEMP 0x356000) (BinOp OP_LSHIFT (Var (V_TEMP 0x355f00)) (Word 0xa 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355e00)) (Var (V_TEMP 0x356000))) $;
	Move (V_TEMP 0x356400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffff7ff 32)) $;
	Move (V_TEMP 0x356100) (BinOp OP_RSHIFT (Var R_YMM1) (Word 95 256)) $;
	Move (V_TEMP 0x356200) (Extract 7 0 (Var (V_TEMP 0x356100))) $;
	Move (V_TEMP 0x356300) (BinOp OP_AND (Var (V_TEMP 0x356200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x356500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356300))) $;
	Move (V_TEMP 0x356600) (BinOp OP_LSHIFT (Var (V_TEMP 0x356500)) (Word 0xb 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x356400)) (Var (V_TEMP 0x356600))) $;
	Move (V_TEMP 0x356a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffefff 32)) $;
	Move (V_TEMP 0x356700) (BinOp OP_RSHIFT (Var R_YMM1) (Word 103 256)) $;
	Move (V_TEMP 0x356800) (Extract 7 0 (Var (V_TEMP 0x356700))) $;
	Move (V_TEMP 0x356900) (BinOp OP_AND (Var (V_TEMP 0x356800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x356b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356900))) $;
	Move (V_TEMP 0x356c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x356b00)) (Word 0xc 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x356a00)) (Var (V_TEMP 0x356c00))) $;
	Move (V_TEMP 0x357000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffdfff 32)) $;
	Move (V_TEMP 0x356d00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 111 256)) $;
	Move (V_TEMP 0x356e00) (Extract 7 0 (Var (V_TEMP 0x356d00))) $;
	Move (V_TEMP 0x356f00) (BinOp OP_AND (Var (V_TEMP 0x356e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356f00))) $;
	Move (V_TEMP 0x357200) (BinOp OP_LSHIFT (Var (V_TEMP 0x357100)) (Word 0xd 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357000)) (Var (V_TEMP 0x357200))) $;
	Move (V_TEMP 0x357600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffbfff 32)) $;
	Move (V_TEMP 0x357300) (BinOp OP_RSHIFT (Var R_YMM1) (Word 119 256)) $;
	Move (V_TEMP 0x357400) (Extract 7 0 (Var (V_TEMP 0x357300))) $;
	Move (V_TEMP 0x357500) (BinOp OP_AND (Var (V_TEMP 0x357400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x357500))) $;
	Move (V_TEMP 0x357800) (BinOp OP_LSHIFT (Var (V_TEMP 0x357700)) (Word 0xe 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357600)) (Var (V_TEMP 0x357800))) $;
	Move (V_TEMP 0x357c00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffff7fff 32)) $;
	Move (V_TEMP 0x357900) (BinOp OP_RSHIFT (Var R_YMM1) (Word 127 256)) $;
	Move (V_TEMP 0x357a00) (Extract 7 0 (Var (V_TEMP 0x357900))) $;
	Move (V_TEMP 0x357b00) (BinOp OP_AND (Var (V_TEMP 0x357a00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357d00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x357b00))) $;
	Move (V_TEMP 0x357e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x357d00)) (Word 0xf 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357c00)) (Var (V_TEMP 0x357e00))) $;
	Move (V_TEMP 0x358200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffeffff 32)) $;
	Move (V_TEMP 0x357f00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 135 256)) $;
	Move (V_TEMP 0x358000) (Extract 7 0 (Var (V_TEMP 0x357f00))) $;
	Move (V_TEMP 0x358100) (BinOp OP_AND (Var (V_TEMP 0x358000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358100))) $;
	Move (V_TEMP 0x358400) (BinOp OP_LSHIFT (Var (V_TEMP 0x358300)) (Word 0x10 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358200)) (Var (V_TEMP 0x358400))) $;
	Move (V_TEMP 0x358800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffdffff 32)) $;
	Move (V_TEMP 0x358500) (BinOp OP_RSHIFT (Var R_YMM1) (Word 143 256)) $;
	Move (V_TEMP 0x358600) (Extract 7 0 (Var (V_TEMP 0x358500))) $;
	Move (V_TEMP 0x358700) (BinOp OP_AND (Var (V_TEMP 0x358600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358700))) $;
	Move (V_TEMP 0x358a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x358900)) (Word 0x11 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358800)) (Var (V_TEMP 0x358a00))) $;
	Move (V_TEMP 0x358e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffbffff 32)) $;
	Move (V_TEMP 0x358b00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 151 256)) $;
	Move (V_TEMP 0x358c00) (Extract 7 0 (Var (V_TEMP 0x358b00))) $;
	Move (V_TEMP 0x358d00) (BinOp OP_AND (Var (V_TEMP 0x358c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358d00))) $;
	Move (V_TEMP 0x359000) (BinOp OP_LSHIFT (Var (V_TEMP 0x358f00)) (Word 0x12 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358e00)) (Var (V_TEMP 0x359000))) $;
	Move (V_TEMP 0x359400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfff7ffff 32)) $;
	Move (V_TEMP 0x359100) (BinOp OP_RSHIFT (Var R_YMM1) (Word 159 256)) $;
	Move (V_TEMP 0x359200) (Extract 7 0 (Var (V_TEMP 0x359100))) $;
	Move (V_TEMP 0x359300) (BinOp OP_AND (Var (V_TEMP 0x359200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x359500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359300))) $;
	Move (V_TEMP 0x359600) (BinOp OP_LSHIFT (Var (V_TEMP 0x359500)) (Word 0x13 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x359400)) (Var (V_TEMP 0x359600))) $;
	Move (V_TEMP 0x359a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffefffff 32)) $;
	Move (V_TEMP 0x359700) (BinOp OP_RSHIFT (Var R_YMM1) (Word 167 256)) $;
	Move (V_TEMP 0x359800) (Extract 7 0 (Var (V_TEMP 0x359700))) $;
	Move (V_TEMP 0x359900) (BinOp OP_AND (Var (V_TEMP 0x359800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x359b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359900))) $;
	Move (V_TEMP 0x359c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x359b00)) (Word 0x14 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x359a00)) (Var (V_TEMP 0x359c00))) $;
	Move (V_TEMP 0x35a000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffdfffff 32)) $;
	Move (V_TEMP 0x359d00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 175 256)) $;
	Move (V_TEMP 0x359e00) (Extract 7 0 (Var (V_TEMP 0x359d00))) $;
	Move (V_TEMP 0x359f00) (BinOp OP_AND (Var (V_TEMP 0x359e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35a100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359f00))) $;
	Move (V_TEMP 0x35a200) (BinOp OP_LSHIFT (Var (V_TEMP 0x35a100)) (Word 0x15 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35a000)) (Var (V_TEMP 0x35a200))) $;
	Move (V_TEMP 0x35a600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffbfffff 32)) $;
	Move (V_TEMP 0x35a300) (BinOp OP_RSHIFT (Var R_YMM1) (Word 183 256)) $;
	Move (V_TEMP 0x35a400) (Extract 7 0 (Var (V_TEMP 0x35a300))) $;
	Move (V_TEMP 0x35a500) (BinOp OP_AND (Var (V_TEMP 0x35a400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35a700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35a500))) $;
	Move (V_TEMP 0x35a800) (BinOp OP_LSHIFT (Var (V_TEMP 0x35a700)) (Word 0x16 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35a600)) (Var (V_TEMP 0x35a800))) $;
	Move (V_TEMP 0x35ac00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xff7fffff 32)) $;
	Move (V_TEMP 0x35a900) (BinOp OP_RSHIFT (Var R_YMM1) (Word 191 256)) $;
	Move (V_TEMP 0x35aa00) (Extract 7 0 (Var (V_TEMP 0x35a900))) $;
	Move (V_TEMP 0x35ab00) (BinOp OP_AND (Var (V_TEMP 0x35aa00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35ad00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35ab00))) $;
	Move (V_TEMP 0x35ae00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35ad00)) (Word 0x17 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35ac00)) (Var (V_TEMP 0x35ae00))) $;
	Move (V_TEMP 0x35b200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfeffffff 32)) $;
	Move (V_TEMP 0x35af00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 199 256)) $;
	Move (V_TEMP 0x35b000) (Extract 7 0 (Var (V_TEMP 0x35af00))) $;
	Move (V_TEMP 0x35b100) (BinOp OP_AND (Var (V_TEMP 0x35b000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35b300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35b100))) $;
	Move (V_TEMP 0x35b400) (BinOp OP_LSHIFT (Var (V_TEMP 0x35b300)) (Word 0x18 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35b200)) (Var (V_TEMP 0x35b400))) $;
	Move (V_TEMP 0x35b800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfdffffff 32)) $;
	Move (V_TEMP 0x35b500) (BinOp OP_RSHIFT (Var R_YMM1) (Word 207 256)) $;
	Move (V_TEMP 0x35b600) (Extract 7 0 (Var (V_TEMP 0x35b500))) $;
	Move (V_TEMP 0x35b700) (BinOp OP_AND (Var (V_TEMP 0x35b600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35b900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35b700))) $;
	Move (V_TEMP 0x35ba00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35b900)) (Word 0x19 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35b800)) (Var (V_TEMP 0x35ba00))) $;
	Move (V_TEMP 0x35be00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfbffffff 32)) $;
	Move (V_TEMP 0x35bb00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 215 256)) $;
	Move (V_TEMP 0x35bc00) (Extract 7 0 (Var (V_TEMP 0x35bb00))) $;
	Move (V_TEMP 0x35bd00) (BinOp OP_AND (Var (V_TEMP 0x35bc00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35bf00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35bd00))) $;
	Move (V_TEMP 0x35c000) (BinOp OP_LSHIFT (Var (V_TEMP 0x35bf00)) (Word 0x1a 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35be00)) (Var (V_TEMP 0x35c000))) $;
	Move (V_TEMP 0x35c400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xf7ffffff 32)) $;
	Move (V_TEMP 0x35c100) (BinOp OP_RSHIFT (Var R_YMM1) (Word 223 256)) $;
	Move (V_TEMP 0x35c200) (Extract 7 0 (Var (V_TEMP 0x35c100))) $;
	Move (V_TEMP 0x35c300) (BinOp OP_AND (Var (V_TEMP 0x35c200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35c500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35c300))) $;
	Move (V_TEMP 0x35c600) (BinOp OP_LSHIFT (Var (V_TEMP 0x35c500)) (Word 0x1b 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35c400)) (Var (V_TEMP 0x35c600))) $;
	Move (V_TEMP 0x35ca00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xefffffff 32)) $;
	Move (V_TEMP 0x35c700) (BinOp OP_RSHIFT (Var R_YMM1) (Word 231 256)) $;
	Move (V_TEMP 0x35c800) (Extract 7 0 (Var (V_TEMP 0x35c700))) $;
	Move (V_TEMP 0x35c900) (BinOp OP_AND (Var (V_TEMP 0x35c800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35cb00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35c900))) $;
	Move (V_TEMP 0x35cc00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35cb00)) (Word 0x1c 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35ca00)) (Var (V_TEMP 0x35cc00))) $;
	Move (V_TEMP 0x35d000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xdfffffff 32)) $;
	Move (V_TEMP 0x35cd00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 239 256)) $;
	Move (V_TEMP 0x35ce00) (Extract 7 0 (Var (V_TEMP 0x35cd00))) $;
	Move (V_TEMP 0x35cf00) (BinOp OP_AND (Var (V_TEMP 0x35ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35d100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35cf00))) $;
	Move (V_TEMP 0x35d200) (BinOp OP_LSHIFT (Var (V_TEMP 0x35d100)) (Word 0x1d 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35d000)) (Var (V_TEMP 0x35d200))) $;
	Move (V_TEMP 0x35d600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xbfffffff 32)) $;
	Move (V_TEMP 0x35d300) (BinOp OP_RSHIFT (Var R_YMM1) (Word 247 256)) $;
	Move (V_TEMP 0x35d400) (Extract 7 0 (Var (V_TEMP 0x35d300))) $;
	Move (V_TEMP 0x35d500) (BinOp OP_AND (Var (V_TEMP 0x35d400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35d700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35d500))) $;
	Move (V_TEMP 0x35d800) (BinOp OP_LSHIFT (Var (V_TEMP 0x35d700)) (Word 0x1e 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35d600)) (Var (V_TEMP 0x35d800))) $;
	Move (V_TEMP 0x35dc00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0x7fffffff 32)) $;
	Move (V_TEMP 0x35d900) (BinOp OP_RSHIFT (Var R_YMM1) (Word 255 256)) $;
	Move (V_TEMP 0x35da00) (Extract 7 0 (Var (V_TEMP 0x35d900))) $;
	Move (V_TEMP 0x35db00) (BinOp OP_AND (Var (V_TEMP 0x35da00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35dd00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35db00))) $;
	Move (V_TEMP 0x35de00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35dd00)) (Word 0x1f 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35dc00)) (Var (V_TEMP 0x35de00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029f425: TEST EAX,EAX *)
(*    2749477: TEST EAX,EAX *)
| 0x29f425 => Some (2,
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

(* 0x0029f427: JZ 0x0029f480 *)
(*    2749479: JZ 0x0029f480 *)
| 0x29f427 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x29f480 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029f429: TZCNT EAX,EAX *)
(*    2749481: TZCNT EAX,EAX *)
| 0x29f429 => Some (4,
	Move (V_TEMP 0x480200) (Word 0x0 32) $;
	Move (V_TEMP 0x480300) (Extract 31 0 (Var R_RAX)) $;
	Rep (Word 33 32) (
			Move (V_TEMP 0x480200) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND (Var (V_TEMP 0x480300)) (Word 0x1 32))) (Word 0x0 32))))) (Var (V_TEMP 0x480200)) (BinOp OP_PLUS (Var (V_TEMP 0x480200)) (Word 0x1 32))) $;
			Move (V_TEMP 0x480300) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND (Var (V_TEMP 0x480300)) (Word 0x1 32))) (Word 0x0 32))))) (Var (V_TEMP 0x480300)) (BinOp OP_OR ((BinOp OP_RSHIFT (Var (V_TEMP 0x480300)) (Word 0x1 32))) (Word 0x80000000 32)))
		) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x480200)) (Word 0x0 32)))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x480200))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029f42d: VZEROUPPER *)
(*    2749485: VZEROUPPER *)
| 0x29f42d => Some (3,
	Move R_YMM0 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM0))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM1 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM1))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM2 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM2))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM3 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM3))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM4 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM4))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM5 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM5))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM6 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM6))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM7 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM7))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM8 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM8))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM9 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM9))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM10 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM10))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM11 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM11))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM12 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM12))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM13 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM13))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM14 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM14))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM15 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM15)))
)

(* 0x0029f430: RET *)
(*    2749488: RET *)
| 0x29f430 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029f440: TZCNT EAX,EAX *)
(*    2749504: TZCNT EAX,EAX *)
| 0x29f440 => Some (4,
	Move (V_TEMP 0x480200) (Word 0x0 32) $;
	Move (V_TEMP 0x480300) (Extract 31 0 (Var R_RAX)) $;
	Rep (Word 33 32) (
			Move (V_TEMP 0x480200) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND (Var (V_TEMP 0x480300)) (Word 0x1 32))) (Word 0x0 32))))) (Var (V_TEMP 0x480200)) (BinOp OP_PLUS (Var (V_TEMP 0x480200)) (Word 0x1 32))) $;
			Move (V_TEMP 0x480300) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND (Var (V_TEMP 0x480300)) (Word 0x1 32))) (Word 0x0 32))))) (Var (V_TEMP 0x480300)) (BinOp OP_OR ((BinOp OP_RSHIFT (Var (V_TEMP 0x480300)) (Word 0x1 32))) (Word 0x80000000 32)))
		) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x480200)) (Word 0x0 32)))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x480200))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029f444: SUB EDI,EDX *)
(*    2749508: SUB EDI,EDX *)
| 0x29f444 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RDI)) (Extract 31 0 (Var R_RDX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDI)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RDI)) (Extract 31 0 (Var R_RDX))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RDI)) (Extract 31 0 (Var R_RDX))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RDI (Concat (Extract 63 32 (Var R_RDI)) (BinOp OP_MINUS (Extract 31 0 (Var R_RDI)) (Extract 31 0 (Var R_RDX)))) $;
	Move R_RDI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDI))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDI)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDI)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RDI)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f446: INC EDI *)
(*    2749510: INC EDI *)
| 0x29f446 => Some (2,
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RDI)) (Word 0x1 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDI)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDI)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RDI (Concat (Extract 63 32 (Var R_RDI)) (BinOp OP_PLUS (Extract 31 0 (Var R_RDI)) (Word 0x1 32))) $;
	Move R_RDI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDI))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDI)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDI)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RDI)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f448: ADD EAX,EDI *)
(*    2749512: ADD EAX,EDI *)
| 0x29f448 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RDI))) (Extract 31 0 (Var R_RAX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RDI))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDI)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RDI)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f44a: VZEROUPPER *)
(*    2749514: VZEROUPPER *)
| 0x29f44a => Some (3,
	Move R_YMM0 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM0))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM1 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM1))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM2 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM2))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM3 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM3))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM4 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM4))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM5 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM5))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM6 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM6))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM7 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM7))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM8 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM8))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM9 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM9))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM10 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM10))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM11 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM11))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM12 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM12))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM13 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM13))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM14 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM14))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM15 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM15)))
)

(* 0x0029f44d: RET *)
(*    2749517: RET *)
| 0x29f44d => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029f450: TZCNT EAX,EAX *)
(*    2749520: TZCNT EAX,EAX *)
| 0x29f450 => Some (4,
	Move (V_TEMP 0x480200) (Word 0x0 32) $;
	Move (V_TEMP 0x480300) (Extract 31 0 (Var R_RAX)) $;
	Rep (Word 33 32) (
			Move (V_TEMP 0x480200) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND (Var (V_TEMP 0x480300)) (Word 0x1 32))) (Word 0x0 32))))) (Var (V_TEMP 0x480200)) (BinOp OP_PLUS (Var (V_TEMP 0x480200)) (Word 0x1 32))) $;
			Move (V_TEMP 0x480300) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND (Var (V_TEMP 0x480300)) (Word 0x1 32))) (Word 0x0 32))))) (Var (V_TEMP 0x480300)) (BinOp OP_OR ((BinOp OP_RSHIFT (Var (V_TEMP 0x480300)) (Word 0x1 32))) (Word 0x80000000 32)))
		) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x480200)) (Word 0x0 32)))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x480200))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029f454: SUB EDI,EDX *)
(*    2749524: SUB EDI,EDX *)
| 0x29f454 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RDI)) (Extract 31 0 (Var R_RDX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDI)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RDI)) (Extract 31 0 (Var R_RDX))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RDI)) (Extract 31 0 (Var R_RDX))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RDI (Concat (Extract 63 32 (Var R_RDI)) (BinOp OP_MINUS (Extract 31 0 (Var R_RDI)) (Extract 31 0 (Var R_RDX)))) $;
	Move R_RDI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDI))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDI)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDI)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RDI)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f456: ADD EDI,0x21 *)
(*    2749526: ADD EDI,0x21 *)
| 0x29f456 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_RDI)) (Word 0x21 32)) (Extract 31 0 (Var R_RDI))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RDI)) (Word 0x21 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDI)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDI)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x21 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RDI (Concat (Extract 63 32 (Var R_RDI)) (BinOp OP_PLUS (Extract 31 0 (Var R_RDI)) (Word 0x21 32))) $;
	Move R_RDI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDI))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDI)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDI)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RDI)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f459: ADD EAX,EDI *)
(*    2749529: ADD EAX,EDI *)
| 0x29f459 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RDI))) (Extract 31 0 (Var R_RAX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RDI))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDI)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RDI)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f45b: VZEROUPPER *)
(*    2749531: VZEROUPPER *)
| 0x29f45b => Some (3,
	Move R_YMM0 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM0))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM1 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM1))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM2 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM2))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM3 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM3))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM4 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM4))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM5 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM5))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM6 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM6))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM7 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM7))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM8 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM8))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM9 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM9))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM10 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM10))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM11 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM11))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM12 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM12))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM13 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM13))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM14 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM14))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM15 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM15)))
)

(* 0x0029f45e: RET *)
(*    2749534: RET *)
| 0x29f45e => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029f460: TZCNT EAX,EAX *)
(*    2749536: TZCNT EAX,EAX *)
| 0x29f460 => Some (4,
	Move (V_TEMP 0x480200) (Word 0x0 32) $;
	Move (V_TEMP 0x480300) (Extract 31 0 (Var R_RAX)) $;
	Rep (Word 33 32) (
			Move (V_TEMP 0x480200) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND (Var (V_TEMP 0x480300)) (Word 0x1 32))) (Word 0x0 32))))) (Var (V_TEMP 0x480200)) (BinOp OP_PLUS (Var (V_TEMP 0x480200)) (Word 0x1 32))) $;
			Move (V_TEMP 0x480300) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND (Var (V_TEMP 0x480300)) (Word 0x1 32))) (Word 0x0 32))))) (Var (V_TEMP 0x480300)) (BinOp OP_OR ((BinOp OP_RSHIFT (Var (V_TEMP 0x480300)) (Word 0x1 32))) (Word 0x80000000 32)))
		) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x480200)) (Word 0x0 32)))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x480200))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029f464: SUB EDI,EDX *)
(*    2749540: SUB EDI,EDX *)
| 0x29f464 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RDI)) (Extract 31 0 (Var R_RDX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDI)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RDI)) (Extract 31 0 (Var R_RDX))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RDI)) (Extract 31 0 (Var R_RDX))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RDI (Concat (Extract 63 32 (Var R_RDI)) (BinOp OP_MINUS (Extract 31 0 (Var R_RDI)) (Extract 31 0 (Var R_RDX)))) $;
	Move R_RDI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDI))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDI)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDI)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RDI)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f466: ADD EDI,0x41 *)
(*    2749542: ADD EDI,0x41 *)
| 0x29f466 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_RDI)) (Word 0x41 32)) (Extract 31 0 (Var R_RDI))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RDI)) (Word 0x41 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDI)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDI)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x41 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RDI (Concat (Extract 63 32 (Var R_RDI)) (BinOp OP_PLUS (Extract 31 0 (Var R_RDI)) (Word 0x41 32))) $;
	Move R_RDI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDI))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDI)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDI)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RDI)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f469: ADD EAX,EDI *)
(*    2749545: ADD EAX,EDI *)
| 0x29f469 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RDI))) (Extract 31 0 (Var R_RAX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RDI))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDI)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RDI)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f46b: VZEROUPPER *)
(*    2749547: VZEROUPPER *)
| 0x29f46b => Some (3,
	Move R_YMM0 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM0))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM1 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM1))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM2 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM2))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM3 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM3))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM4 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM4))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM5 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM5))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM6 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM6))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM7 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM7))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM8 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM8))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM9 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM9))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM10 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM10))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM11 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM11))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM12 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM12))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM13 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM13))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM14 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM14))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM15 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM15)))
)

(* 0x0029f46e: RET *)
(*    2749550: RET *)
| 0x29f46e => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029f470: TZCNT EAX,EAX *)
(*    2749552: TZCNT EAX,EAX *)
| 0x29f470 => Some (4,
	Move (V_TEMP 0x480200) (Word 0x0 32) $;
	Move (V_TEMP 0x480300) (Extract 31 0 (Var R_RAX)) $;
	Rep (Word 33 32) (
			Move (V_TEMP 0x480200) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND (Var (V_TEMP 0x480300)) (Word 0x1 32))) (Word 0x0 32))))) (Var (V_TEMP 0x480200)) (BinOp OP_PLUS (Var (V_TEMP 0x480200)) (Word 0x1 32))) $;
			Move (V_TEMP 0x480300) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND (Var (V_TEMP 0x480300)) (Word 0x1 32))) (Word 0x0 32))))) (Var (V_TEMP 0x480300)) (BinOp OP_OR ((BinOp OP_RSHIFT (Var (V_TEMP 0x480300)) (Word 0x1 32))) (Word 0x80000000 32)))
		) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x480200)) (Word 0x0 32)))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x480200))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029f474: SUB EDI,EDX *)
(*    2749556: SUB EDI,EDX *)
| 0x29f474 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RDI)) (Extract 31 0 (Var R_RDX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDI)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RDI)) (Extract 31 0 (Var R_RDX))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RDI)) (Extract 31 0 (Var R_RDX))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RDI (Concat (Extract 63 32 (Var R_RDI)) (BinOp OP_MINUS (Extract 31 0 (Var R_RDI)) (Extract 31 0 (Var R_RDX)))) $;
	Move R_RDI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDI))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDI)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDI)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RDI)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f476: ADD EDI,0x61 *)
(*    2749558: ADD EDI,0x61 *)
| 0x29f476 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_RDI)) (Word 0x61 32)) (Extract 31 0 (Var R_RDI))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RDI)) (Word 0x61 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDI)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDI)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x61 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RDI (Concat (Extract 63 32 (Var R_RDI)) (BinOp OP_PLUS (Extract 31 0 (Var R_RDI)) (Word 0x61 32))) $;
	Move R_RDI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDI))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDI)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDI)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RDI)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f479: ADD EAX,EDI *)
(*    2749561: ADD EAX,EDI *)
| 0x29f479 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RDI))) (Extract 31 0 (Var R_RAX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RDI))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDI)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RDI)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f47b: VZEROUPPER *)
(*    2749563: VZEROUPPER *)
| 0x29f47b => Some (3,
	Move R_YMM0 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM0))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM1 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM1))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM2 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM2))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM3 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM3))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM4 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM4))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM5 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM5))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM6 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM6))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM7 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM7))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM8 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM8))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM9 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM9))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM10 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM10))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM11 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM11))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM12 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM12))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM13 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM13))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM14 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM14))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM15 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM15)))
)

(* 0x0029f47e: RET *)
(*    2749566: RET *)
| 0x29f47e => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029f480: OR RDI,0x1f *)
(*    2749568: OR RDI,0x1f *)
| 0x29f480 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RDI (BinOp OP_OR (Var R_RDI) (Word 0x1f 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f484: VPCMPEQB YMM1,YMM0,ymmword ptr [RDI + 0x1] *)
(*    2749572: VPCMPEQB YMM1,YMM0,ymmword ptr [RDI + 0x1] *)
| 0x29f484 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x1 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM0)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM0)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM0)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM0)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM0)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM0)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM0)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM0)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM0)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM0)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM0)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM0)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM0)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM0)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM0)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM0)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029f489: VPMOVMSKB EAX,YMM1 *)
(*    2749577: VPMOVMSKB EAX,YMM1 *)
| 0x29f489 => Some (4,
	Move (V_TEMP 0x351f00) (Word 0x0 32) $;
	Move (V_TEMP 0x352300) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffe 32)) $;
	Move (V_TEMP 0x352000) (BinOp OP_RSHIFT (Var R_YMM1) (Word 7 256)) $;
	Move (V_TEMP 0x352100) (Extract 7 0 (Var (V_TEMP 0x352000))) $;
	Move (V_TEMP 0x352200) (BinOp OP_AND (Var (V_TEMP 0x352100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352200))) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352300)) (Var (V_TEMP 0x352400))) $;
	Move (V_TEMP 0x352800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffd 32)) $;
	Move (V_TEMP 0x352500) (BinOp OP_RSHIFT (Var R_YMM1) (Word 15 256)) $;
	Move (V_TEMP 0x352600) (Extract 7 0 (Var (V_TEMP 0x352500))) $;
	Move (V_TEMP 0x352700) (BinOp OP_AND (Var (V_TEMP 0x352600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352700))) $;
	Move (V_TEMP 0x352a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x352900)) (Word 0x1 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352800)) (Var (V_TEMP 0x352a00))) $;
	Move (V_TEMP 0x352e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffb 32)) $;
	Move (V_TEMP 0x352b00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 23 256)) $;
	Move (V_TEMP 0x352c00) (Extract 7 0 (Var (V_TEMP 0x352b00))) $;
	Move (V_TEMP 0x352d00) (BinOp OP_AND (Var (V_TEMP 0x352c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352d00))) $;
	Move (V_TEMP 0x353000) (BinOp OP_LSHIFT (Var (V_TEMP 0x352f00)) (Word 0x2 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352e00)) (Var (V_TEMP 0x353000))) $;
	Move (V_TEMP 0x353400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffff7 32)) $;
	Move (V_TEMP 0x353100) (BinOp OP_RSHIFT (Var R_YMM1) (Word 31 256)) $;
	Move (V_TEMP 0x353200) (Extract 7 0 (Var (V_TEMP 0x353100))) $;
	Move (V_TEMP 0x353300) (BinOp OP_AND (Var (V_TEMP 0x353200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x353500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353300))) $;
	Move (V_TEMP 0x353600) (BinOp OP_LSHIFT (Var (V_TEMP 0x353500)) (Word 0x3 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x353400)) (Var (V_TEMP 0x353600))) $;
	Move (V_TEMP 0x353a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffef 32)) $;
	Move (V_TEMP 0x353700) (BinOp OP_RSHIFT (Var R_YMM1) (Word 39 256)) $;
	Move (V_TEMP 0x353800) (Extract 7 0 (Var (V_TEMP 0x353700))) $;
	Move (V_TEMP 0x353900) (BinOp OP_AND (Var (V_TEMP 0x353800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x353b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353900))) $;
	Move (V_TEMP 0x353c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x353b00)) (Word 0x4 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x353a00)) (Var (V_TEMP 0x353c00))) $;
	Move (V_TEMP 0x354000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffdf 32)) $;
	Move (V_TEMP 0x353d00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 47 256)) $;
	Move (V_TEMP 0x353e00) (Extract 7 0 (Var (V_TEMP 0x353d00))) $;
	Move (V_TEMP 0x353f00) (BinOp OP_AND (Var (V_TEMP 0x353e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353f00))) $;
	Move (V_TEMP 0x354200) (BinOp OP_LSHIFT (Var (V_TEMP 0x354100)) (Word 0x5 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354000)) (Var (V_TEMP 0x354200))) $;
	Move (V_TEMP 0x354600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffbf 32)) $;
	Move (V_TEMP 0x354300) (BinOp OP_RSHIFT (Var R_YMM1) (Word 55 256)) $;
	Move (V_TEMP 0x354400) (Extract 7 0 (Var (V_TEMP 0x354300))) $;
	Move (V_TEMP 0x354500) (BinOp OP_AND (Var (V_TEMP 0x354400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x354500))) $;
	Move (V_TEMP 0x354800) (BinOp OP_LSHIFT (Var (V_TEMP 0x354700)) (Word 0x6 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354600)) (Var (V_TEMP 0x354800))) $;
	Move (V_TEMP 0x354c00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffff7f 32)) $;
	Move (V_TEMP 0x354900) (BinOp OP_RSHIFT (Var R_YMM1) (Word 63 256)) $;
	Move (V_TEMP 0x354a00) (Extract 7 0 (Var (V_TEMP 0x354900))) $;
	Move (V_TEMP 0x354b00) (BinOp OP_AND (Var (V_TEMP 0x354a00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354d00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x354b00))) $;
	Move (V_TEMP 0x354e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x354d00)) (Word 0x7 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354c00)) (Var (V_TEMP 0x354e00))) $;
	Move (V_TEMP 0x355200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffeff 32)) $;
	Move (V_TEMP 0x354f00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 71 256)) $;
	Move (V_TEMP 0x355000) (Extract 7 0 (Var (V_TEMP 0x354f00))) $;
	Move (V_TEMP 0x355100) (BinOp OP_AND (Var (V_TEMP 0x355000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355100))) $;
	Move (V_TEMP 0x355400) (BinOp OP_LSHIFT (Var (V_TEMP 0x355300)) (Word 0x8 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355200)) (Var (V_TEMP 0x355400))) $;
	Move (V_TEMP 0x355800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffdff 32)) $;
	Move (V_TEMP 0x355500) (BinOp OP_RSHIFT (Var R_YMM1) (Word 79 256)) $;
	Move (V_TEMP 0x355600) (Extract 7 0 (Var (V_TEMP 0x355500))) $;
	Move (V_TEMP 0x355700) (BinOp OP_AND (Var (V_TEMP 0x355600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355700))) $;
	Move (V_TEMP 0x355a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x355900)) (Word 0x9 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355800)) (Var (V_TEMP 0x355a00))) $;
	Move (V_TEMP 0x355e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffbff 32)) $;
	Move (V_TEMP 0x355b00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 87 256)) $;
	Move (V_TEMP 0x355c00) (Extract 7 0 (Var (V_TEMP 0x355b00))) $;
	Move (V_TEMP 0x355d00) (BinOp OP_AND (Var (V_TEMP 0x355c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355d00))) $;
	Move (V_TEMP 0x356000) (BinOp OP_LSHIFT (Var (V_TEMP 0x355f00)) (Word 0xa 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355e00)) (Var (V_TEMP 0x356000))) $;
	Move (V_TEMP 0x356400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffff7ff 32)) $;
	Move (V_TEMP 0x356100) (BinOp OP_RSHIFT (Var R_YMM1) (Word 95 256)) $;
	Move (V_TEMP 0x356200) (Extract 7 0 (Var (V_TEMP 0x356100))) $;
	Move (V_TEMP 0x356300) (BinOp OP_AND (Var (V_TEMP 0x356200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x356500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356300))) $;
	Move (V_TEMP 0x356600) (BinOp OP_LSHIFT (Var (V_TEMP 0x356500)) (Word 0xb 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x356400)) (Var (V_TEMP 0x356600))) $;
	Move (V_TEMP 0x356a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffefff 32)) $;
	Move (V_TEMP 0x356700) (BinOp OP_RSHIFT (Var R_YMM1) (Word 103 256)) $;
	Move (V_TEMP 0x356800) (Extract 7 0 (Var (V_TEMP 0x356700))) $;
	Move (V_TEMP 0x356900) (BinOp OP_AND (Var (V_TEMP 0x356800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x356b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356900))) $;
	Move (V_TEMP 0x356c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x356b00)) (Word 0xc 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x356a00)) (Var (V_TEMP 0x356c00))) $;
	Move (V_TEMP 0x357000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffdfff 32)) $;
	Move (V_TEMP 0x356d00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 111 256)) $;
	Move (V_TEMP 0x356e00) (Extract 7 0 (Var (V_TEMP 0x356d00))) $;
	Move (V_TEMP 0x356f00) (BinOp OP_AND (Var (V_TEMP 0x356e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356f00))) $;
	Move (V_TEMP 0x357200) (BinOp OP_LSHIFT (Var (V_TEMP 0x357100)) (Word 0xd 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357000)) (Var (V_TEMP 0x357200))) $;
	Move (V_TEMP 0x357600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffbfff 32)) $;
	Move (V_TEMP 0x357300) (BinOp OP_RSHIFT (Var R_YMM1) (Word 119 256)) $;
	Move (V_TEMP 0x357400) (Extract 7 0 (Var (V_TEMP 0x357300))) $;
	Move (V_TEMP 0x357500) (BinOp OP_AND (Var (V_TEMP 0x357400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x357500))) $;
	Move (V_TEMP 0x357800) (BinOp OP_LSHIFT (Var (V_TEMP 0x357700)) (Word 0xe 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357600)) (Var (V_TEMP 0x357800))) $;
	Move (V_TEMP 0x357c00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffff7fff 32)) $;
	Move (V_TEMP 0x357900) (BinOp OP_RSHIFT (Var R_YMM1) (Word 127 256)) $;
	Move (V_TEMP 0x357a00) (Extract 7 0 (Var (V_TEMP 0x357900))) $;
	Move (V_TEMP 0x357b00) (BinOp OP_AND (Var (V_TEMP 0x357a00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357d00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x357b00))) $;
	Move (V_TEMP 0x357e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x357d00)) (Word 0xf 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357c00)) (Var (V_TEMP 0x357e00))) $;
	Move (V_TEMP 0x358200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffeffff 32)) $;
	Move (V_TEMP 0x357f00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 135 256)) $;
	Move (V_TEMP 0x358000) (Extract 7 0 (Var (V_TEMP 0x357f00))) $;
	Move (V_TEMP 0x358100) (BinOp OP_AND (Var (V_TEMP 0x358000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358100))) $;
	Move (V_TEMP 0x358400) (BinOp OP_LSHIFT (Var (V_TEMP 0x358300)) (Word 0x10 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358200)) (Var (V_TEMP 0x358400))) $;
	Move (V_TEMP 0x358800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffdffff 32)) $;
	Move (V_TEMP 0x358500) (BinOp OP_RSHIFT (Var R_YMM1) (Word 143 256)) $;
	Move (V_TEMP 0x358600) (Extract 7 0 (Var (V_TEMP 0x358500))) $;
	Move (V_TEMP 0x358700) (BinOp OP_AND (Var (V_TEMP 0x358600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358700))) $;
	Move (V_TEMP 0x358a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x358900)) (Word 0x11 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358800)) (Var (V_TEMP 0x358a00))) $;
	Move (V_TEMP 0x358e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffbffff 32)) $;
	Move (V_TEMP 0x358b00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 151 256)) $;
	Move (V_TEMP 0x358c00) (Extract 7 0 (Var (V_TEMP 0x358b00))) $;
	Move (V_TEMP 0x358d00) (BinOp OP_AND (Var (V_TEMP 0x358c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358d00))) $;
	Move (V_TEMP 0x359000) (BinOp OP_LSHIFT (Var (V_TEMP 0x358f00)) (Word 0x12 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358e00)) (Var (V_TEMP 0x359000))) $;
	Move (V_TEMP 0x359400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfff7ffff 32)) $;
	Move (V_TEMP 0x359100) (BinOp OP_RSHIFT (Var R_YMM1) (Word 159 256)) $;
	Move (V_TEMP 0x359200) (Extract 7 0 (Var (V_TEMP 0x359100))) $;
	Move (V_TEMP 0x359300) (BinOp OP_AND (Var (V_TEMP 0x359200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x359500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359300))) $;
	Move (V_TEMP 0x359600) (BinOp OP_LSHIFT (Var (V_TEMP 0x359500)) (Word 0x13 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x359400)) (Var (V_TEMP 0x359600))) $;
	Move (V_TEMP 0x359a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffefffff 32)) $;
	Move (V_TEMP 0x359700) (BinOp OP_RSHIFT (Var R_YMM1) (Word 167 256)) $;
	Move (V_TEMP 0x359800) (Extract 7 0 (Var (V_TEMP 0x359700))) $;
	Move (V_TEMP 0x359900) (BinOp OP_AND (Var (V_TEMP 0x359800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x359b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359900))) $;
	Move (V_TEMP 0x359c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x359b00)) (Word 0x14 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x359a00)) (Var (V_TEMP 0x359c00))) $;
	Move (V_TEMP 0x35a000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffdfffff 32)) $;
	Move (V_TEMP 0x359d00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 175 256)) $;
	Move (V_TEMP 0x359e00) (Extract 7 0 (Var (V_TEMP 0x359d00))) $;
	Move (V_TEMP 0x359f00) (BinOp OP_AND (Var (V_TEMP 0x359e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35a100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359f00))) $;
	Move (V_TEMP 0x35a200) (BinOp OP_LSHIFT (Var (V_TEMP 0x35a100)) (Word 0x15 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35a000)) (Var (V_TEMP 0x35a200))) $;
	Move (V_TEMP 0x35a600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffbfffff 32)) $;
	Move (V_TEMP 0x35a300) (BinOp OP_RSHIFT (Var R_YMM1) (Word 183 256)) $;
	Move (V_TEMP 0x35a400) (Extract 7 0 (Var (V_TEMP 0x35a300))) $;
	Move (V_TEMP 0x35a500) (BinOp OP_AND (Var (V_TEMP 0x35a400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35a700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35a500))) $;
	Move (V_TEMP 0x35a800) (BinOp OP_LSHIFT (Var (V_TEMP 0x35a700)) (Word 0x16 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35a600)) (Var (V_TEMP 0x35a800))) $;
	Move (V_TEMP 0x35ac00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xff7fffff 32)) $;
	Move (V_TEMP 0x35a900) (BinOp OP_RSHIFT (Var R_YMM1) (Word 191 256)) $;
	Move (V_TEMP 0x35aa00) (Extract 7 0 (Var (V_TEMP 0x35a900))) $;
	Move (V_TEMP 0x35ab00) (BinOp OP_AND (Var (V_TEMP 0x35aa00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35ad00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35ab00))) $;
	Move (V_TEMP 0x35ae00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35ad00)) (Word 0x17 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35ac00)) (Var (V_TEMP 0x35ae00))) $;
	Move (V_TEMP 0x35b200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfeffffff 32)) $;
	Move (V_TEMP 0x35af00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 199 256)) $;
	Move (V_TEMP 0x35b000) (Extract 7 0 (Var (V_TEMP 0x35af00))) $;
	Move (V_TEMP 0x35b100) (BinOp OP_AND (Var (V_TEMP 0x35b000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35b300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35b100))) $;
	Move (V_TEMP 0x35b400) (BinOp OP_LSHIFT (Var (V_TEMP 0x35b300)) (Word 0x18 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35b200)) (Var (V_TEMP 0x35b400))) $;
	Move (V_TEMP 0x35b800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfdffffff 32)) $;
	Move (V_TEMP 0x35b500) (BinOp OP_RSHIFT (Var R_YMM1) (Word 207 256)) $;
	Move (V_TEMP 0x35b600) (Extract 7 0 (Var (V_TEMP 0x35b500))) $;
	Move (V_TEMP 0x35b700) (BinOp OP_AND (Var (V_TEMP 0x35b600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35b900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35b700))) $;
	Move (V_TEMP 0x35ba00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35b900)) (Word 0x19 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35b800)) (Var (V_TEMP 0x35ba00))) $;
	Move (V_TEMP 0x35be00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfbffffff 32)) $;
	Move (V_TEMP 0x35bb00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 215 256)) $;
	Move (V_TEMP 0x35bc00) (Extract 7 0 (Var (V_TEMP 0x35bb00))) $;
	Move (V_TEMP 0x35bd00) (BinOp OP_AND (Var (V_TEMP 0x35bc00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35bf00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35bd00))) $;
	Move (V_TEMP 0x35c000) (BinOp OP_LSHIFT (Var (V_TEMP 0x35bf00)) (Word 0x1a 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35be00)) (Var (V_TEMP 0x35c000))) $;
	Move (V_TEMP 0x35c400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xf7ffffff 32)) $;
	Move (V_TEMP 0x35c100) (BinOp OP_RSHIFT (Var R_YMM1) (Word 223 256)) $;
	Move (V_TEMP 0x35c200) (Extract 7 0 (Var (V_TEMP 0x35c100))) $;
	Move (V_TEMP 0x35c300) (BinOp OP_AND (Var (V_TEMP 0x35c200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35c500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35c300))) $;
	Move (V_TEMP 0x35c600) (BinOp OP_LSHIFT (Var (V_TEMP 0x35c500)) (Word 0x1b 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35c400)) (Var (V_TEMP 0x35c600))) $;
	Move (V_TEMP 0x35ca00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xefffffff 32)) $;
	Move (V_TEMP 0x35c700) (BinOp OP_RSHIFT (Var R_YMM1) (Word 231 256)) $;
	Move (V_TEMP 0x35c800) (Extract 7 0 (Var (V_TEMP 0x35c700))) $;
	Move (V_TEMP 0x35c900) (BinOp OP_AND (Var (V_TEMP 0x35c800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35cb00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35c900))) $;
	Move (V_TEMP 0x35cc00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35cb00)) (Word 0x1c 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35ca00)) (Var (V_TEMP 0x35cc00))) $;
	Move (V_TEMP 0x35d000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xdfffffff 32)) $;
	Move (V_TEMP 0x35cd00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 239 256)) $;
	Move (V_TEMP 0x35ce00) (Extract 7 0 (Var (V_TEMP 0x35cd00))) $;
	Move (V_TEMP 0x35cf00) (BinOp OP_AND (Var (V_TEMP 0x35ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35d100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35cf00))) $;
	Move (V_TEMP 0x35d200) (BinOp OP_LSHIFT (Var (V_TEMP 0x35d100)) (Word 0x1d 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35d000)) (Var (V_TEMP 0x35d200))) $;
	Move (V_TEMP 0x35d600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xbfffffff 32)) $;
	Move (V_TEMP 0x35d300) (BinOp OP_RSHIFT (Var R_YMM1) (Word 247 256)) $;
	Move (V_TEMP 0x35d400) (Extract 7 0 (Var (V_TEMP 0x35d300))) $;
	Move (V_TEMP 0x35d500) (BinOp OP_AND (Var (V_TEMP 0x35d400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35d700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35d500))) $;
	Move (V_TEMP 0x35d800) (BinOp OP_LSHIFT (Var (V_TEMP 0x35d700)) (Word 0x1e 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35d600)) (Var (V_TEMP 0x35d800))) $;
	Move (V_TEMP 0x35dc00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0x7fffffff 32)) $;
	Move (V_TEMP 0x35d900) (BinOp OP_RSHIFT (Var R_YMM1) (Word 255 256)) $;
	Move (V_TEMP 0x35da00) (Extract 7 0 (Var (V_TEMP 0x35d900))) $;
	Move (V_TEMP 0x35db00) (BinOp OP_AND (Var (V_TEMP 0x35da00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35dd00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35db00))) $;
	Move (V_TEMP 0x35de00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35dd00)) (Word 0x1f 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35dc00)) (Var (V_TEMP 0x35de00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029f48d: TEST EAX,EAX *)
(*    2749581: TEST EAX,EAX *)
| 0x29f48d => Some (2,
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

(* 0x0029f48f: JNZ 0x0029f440 *)
(*    2749583: JNZ 0x0029f440 *)
| 0x29f48f => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29f440 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029f491: VPCMPEQB YMM1,YMM0,ymmword ptr [RDI + 0x21] *)
(*    2749585: VPCMPEQB YMM1,YMM0,ymmword ptr [RDI + 0x21] *)
| 0x29f491 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x21 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM0)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM0)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM0)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM0)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM0)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM0)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM0)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM0)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM0)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM0)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM0)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM0)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM0)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM0)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM0)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM0)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029f496: VPMOVMSKB EAX,YMM1 *)
(*    2749590: VPMOVMSKB EAX,YMM1 *)
| 0x29f496 => Some (4,
	Move (V_TEMP 0x351f00) (Word 0x0 32) $;
	Move (V_TEMP 0x352300) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffe 32)) $;
	Move (V_TEMP 0x352000) (BinOp OP_RSHIFT (Var R_YMM1) (Word 7 256)) $;
	Move (V_TEMP 0x352100) (Extract 7 0 (Var (V_TEMP 0x352000))) $;
	Move (V_TEMP 0x352200) (BinOp OP_AND (Var (V_TEMP 0x352100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352200))) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352300)) (Var (V_TEMP 0x352400))) $;
	Move (V_TEMP 0x352800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffd 32)) $;
	Move (V_TEMP 0x352500) (BinOp OP_RSHIFT (Var R_YMM1) (Word 15 256)) $;
	Move (V_TEMP 0x352600) (Extract 7 0 (Var (V_TEMP 0x352500))) $;
	Move (V_TEMP 0x352700) (BinOp OP_AND (Var (V_TEMP 0x352600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352700))) $;
	Move (V_TEMP 0x352a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x352900)) (Word 0x1 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352800)) (Var (V_TEMP 0x352a00))) $;
	Move (V_TEMP 0x352e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffb 32)) $;
	Move (V_TEMP 0x352b00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 23 256)) $;
	Move (V_TEMP 0x352c00) (Extract 7 0 (Var (V_TEMP 0x352b00))) $;
	Move (V_TEMP 0x352d00) (BinOp OP_AND (Var (V_TEMP 0x352c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352d00))) $;
	Move (V_TEMP 0x353000) (BinOp OP_LSHIFT (Var (V_TEMP 0x352f00)) (Word 0x2 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352e00)) (Var (V_TEMP 0x353000))) $;
	Move (V_TEMP 0x353400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffff7 32)) $;
	Move (V_TEMP 0x353100) (BinOp OP_RSHIFT (Var R_YMM1) (Word 31 256)) $;
	Move (V_TEMP 0x353200) (Extract 7 0 (Var (V_TEMP 0x353100))) $;
	Move (V_TEMP 0x353300) (BinOp OP_AND (Var (V_TEMP 0x353200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x353500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353300))) $;
	Move (V_TEMP 0x353600) (BinOp OP_LSHIFT (Var (V_TEMP 0x353500)) (Word 0x3 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x353400)) (Var (V_TEMP 0x353600))) $;
	Move (V_TEMP 0x353a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffef 32)) $;
	Move (V_TEMP 0x353700) (BinOp OP_RSHIFT (Var R_YMM1) (Word 39 256)) $;
	Move (V_TEMP 0x353800) (Extract 7 0 (Var (V_TEMP 0x353700))) $;
	Move (V_TEMP 0x353900) (BinOp OP_AND (Var (V_TEMP 0x353800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x353b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353900))) $;
	Move (V_TEMP 0x353c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x353b00)) (Word 0x4 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x353a00)) (Var (V_TEMP 0x353c00))) $;
	Move (V_TEMP 0x354000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffdf 32)) $;
	Move (V_TEMP 0x353d00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 47 256)) $;
	Move (V_TEMP 0x353e00) (Extract 7 0 (Var (V_TEMP 0x353d00))) $;
	Move (V_TEMP 0x353f00) (BinOp OP_AND (Var (V_TEMP 0x353e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353f00))) $;
	Move (V_TEMP 0x354200) (BinOp OP_LSHIFT (Var (V_TEMP 0x354100)) (Word 0x5 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354000)) (Var (V_TEMP 0x354200))) $;
	Move (V_TEMP 0x354600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffbf 32)) $;
	Move (V_TEMP 0x354300) (BinOp OP_RSHIFT (Var R_YMM1) (Word 55 256)) $;
	Move (V_TEMP 0x354400) (Extract 7 0 (Var (V_TEMP 0x354300))) $;
	Move (V_TEMP 0x354500) (BinOp OP_AND (Var (V_TEMP 0x354400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x354500))) $;
	Move (V_TEMP 0x354800) (BinOp OP_LSHIFT (Var (V_TEMP 0x354700)) (Word 0x6 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354600)) (Var (V_TEMP 0x354800))) $;
	Move (V_TEMP 0x354c00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffff7f 32)) $;
	Move (V_TEMP 0x354900) (BinOp OP_RSHIFT (Var R_YMM1) (Word 63 256)) $;
	Move (V_TEMP 0x354a00) (Extract 7 0 (Var (V_TEMP 0x354900))) $;
	Move (V_TEMP 0x354b00) (BinOp OP_AND (Var (V_TEMP 0x354a00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354d00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x354b00))) $;
	Move (V_TEMP 0x354e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x354d00)) (Word 0x7 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354c00)) (Var (V_TEMP 0x354e00))) $;
	Move (V_TEMP 0x355200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffeff 32)) $;
	Move (V_TEMP 0x354f00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 71 256)) $;
	Move (V_TEMP 0x355000) (Extract 7 0 (Var (V_TEMP 0x354f00))) $;
	Move (V_TEMP 0x355100) (BinOp OP_AND (Var (V_TEMP 0x355000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355100))) $;
	Move (V_TEMP 0x355400) (BinOp OP_LSHIFT (Var (V_TEMP 0x355300)) (Word 0x8 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355200)) (Var (V_TEMP 0x355400))) $;
	Move (V_TEMP 0x355800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffdff 32)) $;
	Move (V_TEMP 0x355500) (BinOp OP_RSHIFT (Var R_YMM1) (Word 79 256)) $;
	Move (V_TEMP 0x355600) (Extract 7 0 (Var (V_TEMP 0x355500))) $;
	Move (V_TEMP 0x355700) (BinOp OP_AND (Var (V_TEMP 0x355600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355700))) $;
	Move (V_TEMP 0x355a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x355900)) (Word 0x9 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355800)) (Var (V_TEMP 0x355a00))) $;
	Move (V_TEMP 0x355e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffbff 32)) $;
	Move (V_TEMP 0x355b00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 87 256)) $;
	Move (V_TEMP 0x355c00) (Extract 7 0 (Var (V_TEMP 0x355b00))) $;
	Move (V_TEMP 0x355d00) (BinOp OP_AND (Var (V_TEMP 0x355c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355d00))) $;
	Move (V_TEMP 0x356000) (BinOp OP_LSHIFT (Var (V_TEMP 0x355f00)) (Word 0xa 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355e00)) (Var (V_TEMP 0x356000))) $;
	Move (V_TEMP 0x356400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffff7ff 32)) $;
	Move (V_TEMP 0x356100) (BinOp OP_RSHIFT (Var R_YMM1) (Word 95 256)) $;
	Move (V_TEMP 0x356200) (Extract 7 0 (Var (V_TEMP 0x356100))) $;
	Move (V_TEMP 0x356300) (BinOp OP_AND (Var (V_TEMP 0x356200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x356500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356300))) $;
	Move (V_TEMP 0x356600) (BinOp OP_LSHIFT (Var (V_TEMP 0x356500)) (Word 0xb 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x356400)) (Var (V_TEMP 0x356600))) $;
	Move (V_TEMP 0x356a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffefff 32)) $;
	Move (V_TEMP 0x356700) (BinOp OP_RSHIFT (Var R_YMM1) (Word 103 256)) $;
	Move (V_TEMP 0x356800) (Extract 7 0 (Var (V_TEMP 0x356700))) $;
	Move (V_TEMP 0x356900) (BinOp OP_AND (Var (V_TEMP 0x356800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x356b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356900))) $;
	Move (V_TEMP 0x356c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x356b00)) (Word 0xc 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x356a00)) (Var (V_TEMP 0x356c00))) $;
	Move (V_TEMP 0x357000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffdfff 32)) $;
	Move (V_TEMP 0x356d00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 111 256)) $;
	Move (V_TEMP 0x356e00) (Extract 7 0 (Var (V_TEMP 0x356d00))) $;
	Move (V_TEMP 0x356f00) (BinOp OP_AND (Var (V_TEMP 0x356e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356f00))) $;
	Move (V_TEMP 0x357200) (BinOp OP_LSHIFT (Var (V_TEMP 0x357100)) (Word 0xd 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357000)) (Var (V_TEMP 0x357200))) $;
	Move (V_TEMP 0x357600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffbfff 32)) $;
	Move (V_TEMP 0x357300) (BinOp OP_RSHIFT (Var R_YMM1) (Word 119 256)) $;
	Move (V_TEMP 0x357400) (Extract 7 0 (Var (V_TEMP 0x357300))) $;
	Move (V_TEMP 0x357500) (BinOp OP_AND (Var (V_TEMP 0x357400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x357500))) $;
	Move (V_TEMP 0x357800) (BinOp OP_LSHIFT (Var (V_TEMP 0x357700)) (Word 0xe 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357600)) (Var (V_TEMP 0x357800))) $;
	Move (V_TEMP 0x357c00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffff7fff 32)) $;
	Move (V_TEMP 0x357900) (BinOp OP_RSHIFT (Var R_YMM1) (Word 127 256)) $;
	Move (V_TEMP 0x357a00) (Extract 7 0 (Var (V_TEMP 0x357900))) $;
	Move (V_TEMP 0x357b00) (BinOp OP_AND (Var (V_TEMP 0x357a00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357d00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x357b00))) $;
	Move (V_TEMP 0x357e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x357d00)) (Word 0xf 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357c00)) (Var (V_TEMP 0x357e00))) $;
	Move (V_TEMP 0x358200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffeffff 32)) $;
	Move (V_TEMP 0x357f00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 135 256)) $;
	Move (V_TEMP 0x358000) (Extract 7 0 (Var (V_TEMP 0x357f00))) $;
	Move (V_TEMP 0x358100) (BinOp OP_AND (Var (V_TEMP 0x358000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358100))) $;
	Move (V_TEMP 0x358400) (BinOp OP_LSHIFT (Var (V_TEMP 0x358300)) (Word 0x10 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358200)) (Var (V_TEMP 0x358400))) $;
	Move (V_TEMP 0x358800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffdffff 32)) $;
	Move (V_TEMP 0x358500) (BinOp OP_RSHIFT (Var R_YMM1) (Word 143 256)) $;
	Move (V_TEMP 0x358600) (Extract 7 0 (Var (V_TEMP 0x358500))) $;
	Move (V_TEMP 0x358700) (BinOp OP_AND (Var (V_TEMP 0x358600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358700))) $;
	Move (V_TEMP 0x358a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x358900)) (Word 0x11 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358800)) (Var (V_TEMP 0x358a00))) $;
	Move (V_TEMP 0x358e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffbffff 32)) $;
	Move (V_TEMP 0x358b00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 151 256)) $;
	Move (V_TEMP 0x358c00) (Extract 7 0 (Var (V_TEMP 0x358b00))) $;
	Move (V_TEMP 0x358d00) (BinOp OP_AND (Var (V_TEMP 0x358c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358d00))) $;
	Move (V_TEMP 0x359000) (BinOp OP_LSHIFT (Var (V_TEMP 0x358f00)) (Word 0x12 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358e00)) (Var (V_TEMP 0x359000))) $;
	Move (V_TEMP 0x359400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfff7ffff 32)) $;
	Move (V_TEMP 0x359100) (BinOp OP_RSHIFT (Var R_YMM1) (Word 159 256)) $;
	Move (V_TEMP 0x359200) (Extract 7 0 (Var (V_TEMP 0x359100))) $;
	Move (V_TEMP 0x359300) (BinOp OP_AND (Var (V_TEMP 0x359200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x359500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359300))) $;
	Move (V_TEMP 0x359600) (BinOp OP_LSHIFT (Var (V_TEMP 0x359500)) (Word 0x13 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x359400)) (Var (V_TEMP 0x359600))) $;
	Move (V_TEMP 0x359a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffefffff 32)) $;
	Move (V_TEMP 0x359700) (BinOp OP_RSHIFT (Var R_YMM1) (Word 167 256)) $;
	Move (V_TEMP 0x359800) (Extract 7 0 (Var (V_TEMP 0x359700))) $;
	Move (V_TEMP 0x359900) (BinOp OP_AND (Var (V_TEMP 0x359800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x359b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359900))) $;
	Move (V_TEMP 0x359c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x359b00)) (Word 0x14 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x359a00)) (Var (V_TEMP 0x359c00))) $;
	Move (V_TEMP 0x35a000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffdfffff 32)) $;
	Move (V_TEMP 0x359d00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 175 256)) $;
	Move (V_TEMP 0x359e00) (Extract 7 0 (Var (V_TEMP 0x359d00))) $;
	Move (V_TEMP 0x359f00) (BinOp OP_AND (Var (V_TEMP 0x359e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35a100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359f00))) $;
	Move (V_TEMP 0x35a200) (BinOp OP_LSHIFT (Var (V_TEMP 0x35a100)) (Word 0x15 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35a000)) (Var (V_TEMP 0x35a200))) $;
	Move (V_TEMP 0x35a600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffbfffff 32)) $;
	Move (V_TEMP 0x35a300) (BinOp OP_RSHIFT (Var R_YMM1) (Word 183 256)) $;
	Move (V_TEMP 0x35a400) (Extract 7 0 (Var (V_TEMP 0x35a300))) $;
	Move (V_TEMP 0x35a500) (BinOp OP_AND (Var (V_TEMP 0x35a400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35a700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35a500))) $;
	Move (V_TEMP 0x35a800) (BinOp OP_LSHIFT (Var (V_TEMP 0x35a700)) (Word 0x16 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35a600)) (Var (V_TEMP 0x35a800))) $;
	Move (V_TEMP 0x35ac00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xff7fffff 32)) $;
	Move (V_TEMP 0x35a900) (BinOp OP_RSHIFT (Var R_YMM1) (Word 191 256)) $;
	Move (V_TEMP 0x35aa00) (Extract 7 0 (Var (V_TEMP 0x35a900))) $;
	Move (V_TEMP 0x35ab00) (BinOp OP_AND (Var (V_TEMP 0x35aa00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35ad00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35ab00))) $;
	Move (V_TEMP 0x35ae00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35ad00)) (Word 0x17 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35ac00)) (Var (V_TEMP 0x35ae00))) $;
	Move (V_TEMP 0x35b200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfeffffff 32)) $;
	Move (V_TEMP 0x35af00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 199 256)) $;
	Move (V_TEMP 0x35b000) (Extract 7 0 (Var (V_TEMP 0x35af00))) $;
	Move (V_TEMP 0x35b100) (BinOp OP_AND (Var (V_TEMP 0x35b000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35b300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35b100))) $;
	Move (V_TEMP 0x35b400) (BinOp OP_LSHIFT (Var (V_TEMP 0x35b300)) (Word 0x18 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35b200)) (Var (V_TEMP 0x35b400))) $;
	Move (V_TEMP 0x35b800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfdffffff 32)) $;
	Move (V_TEMP 0x35b500) (BinOp OP_RSHIFT (Var R_YMM1) (Word 207 256)) $;
	Move (V_TEMP 0x35b600) (Extract 7 0 (Var (V_TEMP 0x35b500))) $;
	Move (V_TEMP 0x35b700) (BinOp OP_AND (Var (V_TEMP 0x35b600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35b900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35b700))) $;
	Move (V_TEMP 0x35ba00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35b900)) (Word 0x19 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35b800)) (Var (V_TEMP 0x35ba00))) $;
	Move (V_TEMP 0x35be00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfbffffff 32)) $;
	Move (V_TEMP 0x35bb00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 215 256)) $;
	Move (V_TEMP 0x35bc00) (Extract 7 0 (Var (V_TEMP 0x35bb00))) $;
	Move (V_TEMP 0x35bd00) (BinOp OP_AND (Var (V_TEMP 0x35bc00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35bf00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35bd00))) $;
	Move (V_TEMP 0x35c000) (BinOp OP_LSHIFT (Var (V_TEMP 0x35bf00)) (Word 0x1a 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35be00)) (Var (V_TEMP 0x35c000))) $;
	Move (V_TEMP 0x35c400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xf7ffffff 32)) $;
	Move (V_TEMP 0x35c100) (BinOp OP_RSHIFT (Var R_YMM1) (Word 223 256)) $;
	Move (V_TEMP 0x35c200) (Extract 7 0 (Var (V_TEMP 0x35c100))) $;
	Move (V_TEMP 0x35c300) (BinOp OP_AND (Var (V_TEMP 0x35c200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35c500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35c300))) $;
	Move (V_TEMP 0x35c600) (BinOp OP_LSHIFT (Var (V_TEMP 0x35c500)) (Word 0x1b 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35c400)) (Var (V_TEMP 0x35c600))) $;
	Move (V_TEMP 0x35ca00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xefffffff 32)) $;
	Move (V_TEMP 0x35c700) (BinOp OP_RSHIFT (Var R_YMM1) (Word 231 256)) $;
	Move (V_TEMP 0x35c800) (Extract 7 0 (Var (V_TEMP 0x35c700))) $;
	Move (V_TEMP 0x35c900) (BinOp OP_AND (Var (V_TEMP 0x35c800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35cb00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35c900))) $;
	Move (V_TEMP 0x35cc00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35cb00)) (Word 0x1c 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35ca00)) (Var (V_TEMP 0x35cc00))) $;
	Move (V_TEMP 0x35d000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xdfffffff 32)) $;
	Move (V_TEMP 0x35cd00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 239 256)) $;
	Move (V_TEMP 0x35ce00) (Extract 7 0 (Var (V_TEMP 0x35cd00))) $;
	Move (V_TEMP 0x35cf00) (BinOp OP_AND (Var (V_TEMP 0x35ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35d100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35cf00))) $;
	Move (V_TEMP 0x35d200) (BinOp OP_LSHIFT (Var (V_TEMP 0x35d100)) (Word 0x1d 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35d000)) (Var (V_TEMP 0x35d200))) $;
	Move (V_TEMP 0x35d600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xbfffffff 32)) $;
	Move (V_TEMP 0x35d300) (BinOp OP_RSHIFT (Var R_YMM1) (Word 247 256)) $;
	Move (V_TEMP 0x35d400) (Extract 7 0 (Var (V_TEMP 0x35d300))) $;
	Move (V_TEMP 0x35d500) (BinOp OP_AND (Var (V_TEMP 0x35d400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35d700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35d500))) $;
	Move (V_TEMP 0x35d800) (BinOp OP_LSHIFT (Var (V_TEMP 0x35d700)) (Word 0x1e 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35d600)) (Var (V_TEMP 0x35d800))) $;
	Move (V_TEMP 0x35dc00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0x7fffffff 32)) $;
	Move (V_TEMP 0x35d900) (BinOp OP_RSHIFT (Var R_YMM1) (Word 255 256)) $;
	Move (V_TEMP 0x35da00) (Extract 7 0 (Var (V_TEMP 0x35d900))) $;
	Move (V_TEMP 0x35db00) (BinOp OP_AND (Var (V_TEMP 0x35da00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35dd00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35db00))) $;
	Move (V_TEMP 0x35de00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35dd00)) (Word 0x1f 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35dc00)) (Var (V_TEMP 0x35de00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029f49a: TEST EAX,EAX *)
(*    2749594: TEST EAX,EAX *)
| 0x29f49a => Some (2,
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

(* 0x0029f49c: JNZ 0x0029f450 *)
(*    2749596: JNZ 0x0029f450 *)
| 0x29f49c => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29f450 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029f49e: VPCMPEQB YMM1,YMM0,ymmword ptr [RDI + 0x41] *)
(*    2749598: VPCMPEQB YMM1,YMM0,ymmword ptr [RDI + 0x41] *)
| 0x29f49e => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x41 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM0)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM0)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM0)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM0)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM0)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM0)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM0)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM0)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM0)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM0)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM0)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM0)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM0)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM0)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM0)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM0)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029f4a3: VPMOVMSKB EAX,YMM1 *)
(*    2749603: VPMOVMSKB EAX,YMM1 *)
| 0x29f4a3 => Some (4,
	Move (V_TEMP 0x351f00) (Word 0x0 32) $;
	Move (V_TEMP 0x352300) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffe 32)) $;
	Move (V_TEMP 0x352000) (BinOp OP_RSHIFT (Var R_YMM1) (Word 7 256)) $;
	Move (V_TEMP 0x352100) (Extract 7 0 (Var (V_TEMP 0x352000))) $;
	Move (V_TEMP 0x352200) (BinOp OP_AND (Var (V_TEMP 0x352100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352200))) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352300)) (Var (V_TEMP 0x352400))) $;
	Move (V_TEMP 0x352800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffd 32)) $;
	Move (V_TEMP 0x352500) (BinOp OP_RSHIFT (Var R_YMM1) (Word 15 256)) $;
	Move (V_TEMP 0x352600) (Extract 7 0 (Var (V_TEMP 0x352500))) $;
	Move (V_TEMP 0x352700) (BinOp OP_AND (Var (V_TEMP 0x352600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352700))) $;
	Move (V_TEMP 0x352a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x352900)) (Word 0x1 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352800)) (Var (V_TEMP 0x352a00))) $;
	Move (V_TEMP 0x352e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffb 32)) $;
	Move (V_TEMP 0x352b00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 23 256)) $;
	Move (V_TEMP 0x352c00) (Extract 7 0 (Var (V_TEMP 0x352b00))) $;
	Move (V_TEMP 0x352d00) (BinOp OP_AND (Var (V_TEMP 0x352c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352d00))) $;
	Move (V_TEMP 0x353000) (BinOp OP_LSHIFT (Var (V_TEMP 0x352f00)) (Word 0x2 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352e00)) (Var (V_TEMP 0x353000))) $;
	Move (V_TEMP 0x353400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffff7 32)) $;
	Move (V_TEMP 0x353100) (BinOp OP_RSHIFT (Var R_YMM1) (Word 31 256)) $;
	Move (V_TEMP 0x353200) (Extract 7 0 (Var (V_TEMP 0x353100))) $;
	Move (V_TEMP 0x353300) (BinOp OP_AND (Var (V_TEMP 0x353200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x353500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353300))) $;
	Move (V_TEMP 0x353600) (BinOp OP_LSHIFT (Var (V_TEMP 0x353500)) (Word 0x3 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x353400)) (Var (V_TEMP 0x353600))) $;
	Move (V_TEMP 0x353a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffef 32)) $;
	Move (V_TEMP 0x353700) (BinOp OP_RSHIFT (Var R_YMM1) (Word 39 256)) $;
	Move (V_TEMP 0x353800) (Extract 7 0 (Var (V_TEMP 0x353700))) $;
	Move (V_TEMP 0x353900) (BinOp OP_AND (Var (V_TEMP 0x353800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x353b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353900))) $;
	Move (V_TEMP 0x353c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x353b00)) (Word 0x4 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x353a00)) (Var (V_TEMP 0x353c00))) $;
	Move (V_TEMP 0x354000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffdf 32)) $;
	Move (V_TEMP 0x353d00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 47 256)) $;
	Move (V_TEMP 0x353e00) (Extract 7 0 (Var (V_TEMP 0x353d00))) $;
	Move (V_TEMP 0x353f00) (BinOp OP_AND (Var (V_TEMP 0x353e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353f00))) $;
	Move (V_TEMP 0x354200) (BinOp OP_LSHIFT (Var (V_TEMP 0x354100)) (Word 0x5 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354000)) (Var (V_TEMP 0x354200))) $;
	Move (V_TEMP 0x354600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffbf 32)) $;
	Move (V_TEMP 0x354300) (BinOp OP_RSHIFT (Var R_YMM1) (Word 55 256)) $;
	Move (V_TEMP 0x354400) (Extract 7 0 (Var (V_TEMP 0x354300))) $;
	Move (V_TEMP 0x354500) (BinOp OP_AND (Var (V_TEMP 0x354400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x354500))) $;
	Move (V_TEMP 0x354800) (BinOp OP_LSHIFT (Var (V_TEMP 0x354700)) (Word 0x6 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354600)) (Var (V_TEMP 0x354800))) $;
	Move (V_TEMP 0x354c00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffff7f 32)) $;
	Move (V_TEMP 0x354900) (BinOp OP_RSHIFT (Var R_YMM1) (Word 63 256)) $;
	Move (V_TEMP 0x354a00) (Extract 7 0 (Var (V_TEMP 0x354900))) $;
	Move (V_TEMP 0x354b00) (BinOp OP_AND (Var (V_TEMP 0x354a00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354d00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x354b00))) $;
	Move (V_TEMP 0x354e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x354d00)) (Word 0x7 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354c00)) (Var (V_TEMP 0x354e00))) $;
	Move (V_TEMP 0x355200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffeff 32)) $;
	Move (V_TEMP 0x354f00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 71 256)) $;
	Move (V_TEMP 0x355000) (Extract 7 0 (Var (V_TEMP 0x354f00))) $;
	Move (V_TEMP 0x355100) (BinOp OP_AND (Var (V_TEMP 0x355000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355100))) $;
	Move (V_TEMP 0x355400) (BinOp OP_LSHIFT (Var (V_TEMP 0x355300)) (Word 0x8 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355200)) (Var (V_TEMP 0x355400))) $;
	Move (V_TEMP 0x355800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffdff 32)) $;
	Move (V_TEMP 0x355500) (BinOp OP_RSHIFT (Var R_YMM1) (Word 79 256)) $;
	Move (V_TEMP 0x355600) (Extract 7 0 (Var (V_TEMP 0x355500))) $;
	Move (V_TEMP 0x355700) (BinOp OP_AND (Var (V_TEMP 0x355600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355700))) $;
	Move (V_TEMP 0x355a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x355900)) (Word 0x9 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355800)) (Var (V_TEMP 0x355a00))) $;
	Move (V_TEMP 0x355e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffbff 32)) $;
	Move (V_TEMP 0x355b00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 87 256)) $;
	Move (V_TEMP 0x355c00) (Extract 7 0 (Var (V_TEMP 0x355b00))) $;
	Move (V_TEMP 0x355d00) (BinOp OP_AND (Var (V_TEMP 0x355c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355d00))) $;
	Move (V_TEMP 0x356000) (BinOp OP_LSHIFT (Var (V_TEMP 0x355f00)) (Word 0xa 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355e00)) (Var (V_TEMP 0x356000))) $;
	Move (V_TEMP 0x356400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffff7ff 32)) $;
	Move (V_TEMP 0x356100) (BinOp OP_RSHIFT (Var R_YMM1) (Word 95 256)) $;
	Move (V_TEMP 0x356200) (Extract 7 0 (Var (V_TEMP 0x356100))) $;
	Move (V_TEMP 0x356300) (BinOp OP_AND (Var (V_TEMP 0x356200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x356500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356300))) $;
	Move (V_TEMP 0x356600) (BinOp OP_LSHIFT (Var (V_TEMP 0x356500)) (Word 0xb 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x356400)) (Var (V_TEMP 0x356600))) $;
	Move (V_TEMP 0x356a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffefff 32)) $;
	Move (V_TEMP 0x356700) (BinOp OP_RSHIFT (Var R_YMM1) (Word 103 256)) $;
	Move (V_TEMP 0x356800) (Extract 7 0 (Var (V_TEMP 0x356700))) $;
	Move (V_TEMP 0x356900) (BinOp OP_AND (Var (V_TEMP 0x356800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x356b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356900))) $;
	Move (V_TEMP 0x356c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x356b00)) (Word 0xc 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x356a00)) (Var (V_TEMP 0x356c00))) $;
	Move (V_TEMP 0x357000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffdfff 32)) $;
	Move (V_TEMP 0x356d00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 111 256)) $;
	Move (V_TEMP 0x356e00) (Extract 7 0 (Var (V_TEMP 0x356d00))) $;
	Move (V_TEMP 0x356f00) (BinOp OP_AND (Var (V_TEMP 0x356e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356f00))) $;
	Move (V_TEMP 0x357200) (BinOp OP_LSHIFT (Var (V_TEMP 0x357100)) (Word 0xd 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357000)) (Var (V_TEMP 0x357200))) $;
	Move (V_TEMP 0x357600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffbfff 32)) $;
	Move (V_TEMP 0x357300) (BinOp OP_RSHIFT (Var R_YMM1) (Word 119 256)) $;
	Move (V_TEMP 0x357400) (Extract 7 0 (Var (V_TEMP 0x357300))) $;
	Move (V_TEMP 0x357500) (BinOp OP_AND (Var (V_TEMP 0x357400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x357500))) $;
	Move (V_TEMP 0x357800) (BinOp OP_LSHIFT (Var (V_TEMP 0x357700)) (Word 0xe 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357600)) (Var (V_TEMP 0x357800))) $;
	Move (V_TEMP 0x357c00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffff7fff 32)) $;
	Move (V_TEMP 0x357900) (BinOp OP_RSHIFT (Var R_YMM1) (Word 127 256)) $;
	Move (V_TEMP 0x357a00) (Extract 7 0 (Var (V_TEMP 0x357900))) $;
	Move (V_TEMP 0x357b00) (BinOp OP_AND (Var (V_TEMP 0x357a00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357d00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x357b00))) $;
	Move (V_TEMP 0x357e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x357d00)) (Word 0xf 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357c00)) (Var (V_TEMP 0x357e00))) $;
	Move (V_TEMP 0x358200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffeffff 32)) $;
	Move (V_TEMP 0x357f00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 135 256)) $;
	Move (V_TEMP 0x358000) (Extract 7 0 (Var (V_TEMP 0x357f00))) $;
	Move (V_TEMP 0x358100) (BinOp OP_AND (Var (V_TEMP 0x358000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358100))) $;
	Move (V_TEMP 0x358400) (BinOp OP_LSHIFT (Var (V_TEMP 0x358300)) (Word 0x10 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358200)) (Var (V_TEMP 0x358400))) $;
	Move (V_TEMP 0x358800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffdffff 32)) $;
	Move (V_TEMP 0x358500) (BinOp OP_RSHIFT (Var R_YMM1) (Word 143 256)) $;
	Move (V_TEMP 0x358600) (Extract 7 0 (Var (V_TEMP 0x358500))) $;
	Move (V_TEMP 0x358700) (BinOp OP_AND (Var (V_TEMP 0x358600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358700))) $;
	Move (V_TEMP 0x358a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x358900)) (Word 0x11 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358800)) (Var (V_TEMP 0x358a00))) $;
	Move (V_TEMP 0x358e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffbffff 32)) $;
	Move (V_TEMP 0x358b00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 151 256)) $;
	Move (V_TEMP 0x358c00) (Extract 7 0 (Var (V_TEMP 0x358b00))) $;
	Move (V_TEMP 0x358d00) (BinOp OP_AND (Var (V_TEMP 0x358c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358d00))) $;
	Move (V_TEMP 0x359000) (BinOp OP_LSHIFT (Var (V_TEMP 0x358f00)) (Word 0x12 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358e00)) (Var (V_TEMP 0x359000))) $;
	Move (V_TEMP 0x359400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfff7ffff 32)) $;
	Move (V_TEMP 0x359100) (BinOp OP_RSHIFT (Var R_YMM1) (Word 159 256)) $;
	Move (V_TEMP 0x359200) (Extract 7 0 (Var (V_TEMP 0x359100))) $;
	Move (V_TEMP 0x359300) (BinOp OP_AND (Var (V_TEMP 0x359200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x359500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359300))) $;
	Move (V_TEMP 0x359600) (BinOp OP_LSHIFT (Var (V_TEMP 0x359500)) (Word 0x13 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x359400)) (Var (V_TEMP 0x359600))) $;
	Move (V_TEMP 0x359a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffefffff 32)) $;
	Move (V_TEMP 0x359700) (BinOp OP_RSHIFT (Var R_YMM1) (Word 167 256)) $;
	Move (V_TEMP 0x359800) (Extract 7 0 (Var (V_TEMP 0x359700))) $;
	Move (V_TEMP 0x359900) (BinOp OP_AND (Var (V_TEMP 0x359800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x359b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359900))) $;
	Move (V_TEMP 0x359c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x359b00)) (Word 0x14 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x359a00)) (Var (V_TEMP 0x359c00))) $;
	Move (V_TEMP 0x35a000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffdfffff 32)) $;
	Move (V_TEMP 0x359d00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 175 256)) $;
	Move (V_TEMP 0x359e00) (Extract 7 0 (Var (V_TEMP 0x359d00))) $;
	Move (V_TEMP 0x359f00) (BinOp OP_AND (Var (V_TEMP 0x359e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35a100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359f00))) $;
	Move (V_TEMP 0x35a200) (BinOp OP_LSHIFT (Var (V_TEMP 0x35a100)) (Word 0x15 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35a000)) (Var (V_TEMP 0x35a200))) $;
	Move (V_TEMP 0x35a600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffbfffff 32)) $;
	Move (V_TEMP 0x35a300) (BinOp OP_RSHIFT (Var R_YMM1) (Word 183 256)) $;
	Move (V_TEMP 0x35a400) (Extract 7 0 (Var (V_TEMP 0x35a300))) $;
	Move (V_TEMP 0x35a500) (BinOp OP_AND (Var (V_TEMP 0x35a400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35a700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35a500))) $;
	Move (V_TEMP 0x35a800) (BinOp OP_LSHIFT (Var (V_TEMP 0x35a700)) (Word 0x16 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35a600)) (Var (V_TEMP 0x35a800))) $;
	Move (V_TEMP 0x35ac00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xff7fffff 32)) $;
	Move (V_TEMP 0x35a900) (BinOp OP_RSHIFT (Var R_YMM1) (Word 191 256)) $;
	Move (V_TEMP 0x35aa00) (Extract 7 0 (Var (V_TEMP 0x35a900))) $;
	Move (V_TEMP 0x35ab00) (BinOp OP_AND (Var (V_TEMP 0x35aa00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35ad00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35ab00))) $;
	Move (V_TEMP 0x35ae00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35ad00)) (Word 0x17 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35ac00)) (Var (V_TEMP 0x35ae00))) $;
	Move (V_TEMP 0x35b200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfeffffff 32)) $;
	Move (V_TEMP 0x35af00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 199 256)) $;
	Move (V_TEMP 0x35b000) (Extract 7 0 (Var (V_TEMP 0x35af00))) $;
	Move (V_TEMP 0x35b100) (BinOp OP_AND (Var (V_TEMP 0x35b000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35b300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35b100))) $;
	Move (V_TEMP 0x35b400) (BinOp OP_LSHIFT (Var (V_TEMP 0x35b300)) (Word 0x18 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35b200)) (Var (V_TEMP 0x35b400))) $;
	Move (V_TEMP 0x35b800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfdffffff 32)) $;
	Move (V_TEMP 0x35b500) (BinOp OP_RSHIFT (Var R_YMM1) (Word 207 256)) $;
	Move (V_TEMP 0x35b600) (Extract 7 0 (Var (V_TEMP 0x35b500))) $;
	Move (V_TEMP 0x35b700) (BinOp OP_AND (Var (V_TEMP 0x35b600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35b900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35b700))) $;
	Move (V_TEMP 0x35ba00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35b900)) (Word 0x19 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35b800)) (Var (V_TEMP 0x35ba00))) $;
	Move (V_TEMP 0x35be00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfbffffff 32)) $;
	Move (V_TEMP 0x35bb00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 215 256)) $;
	Move (V_TEMP 0x35bc00) (Extract 7 0 (Var (V_TEMP 0x35bb00))) $;
	Move (V_TEMP 0x35bd00) (BinOp OP_AND (Var (V_TEMP 0x35bc00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35bf00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35bd00))) $;
	Move (V_TEMP 0x35c000) (BinOp OP_LSHIFT (Var (V_TEMP 0x35bf00)) (Word 0x1a 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35be00)) (Var (V_TEMP 0x35c000))) $;
	Move (V_TEMP 0x35c400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xf7ffffff 32)) $;
	Move (V_TEMP 0x35c100) (BinOp OP_RSHIFT (Var R_YMM1) (Word 223 256)) $;
	Move (V_TEMP 0x35c200) (Extract 7 0 (Var (V_TEMP 0x35c100))) $;
	Move (V_TEMP 0x35c300) (BinOp OP_AND (Var (V_TEMP 0x35c200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35c500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35c300))) $;
	Move (V_TEMP 0x35c600) (BinOp OP_LSHIFT (Var (V_TEMP 0x35c500)) (Word 0x1b 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35c400)) (Var (V_TEMP 0x35c600))) $;
	Move (V_TEMP 0x35ca00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xefffffff 32)) $;
	Move (V_TEMP 0x35c700) (BinOp OP_RSHIFT (Var R_YMM1) (Word 231 256)) $;
	Move (V_TEMP 0x35c800) (Extract 7 0 (Var (V_TEMP 0x35c700))) $;
	Move (V_TEMP 0x35c900) (BinOp OP_AND (Var (V_TEMP 0x35c800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35cb00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35c900))) $;
	Move (V_TEMP 0x35cc00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35cb00)) (Word 0x1c 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35ca00)) (Var (V_TEMP 0x35cc00))) $;
	Move (V_TEMP 0x35d000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xdfffffff 32)) $;
	Move (V_TEMP 0x35cd00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 239 256)) $;
	Move (V_TEMP 0x35ce00) (Extract 7 0 (Var (V_TEMP 0x35cd00))) $;
	Move (V_TEMP 0x35cf00) (BinOp OP_AND (Var (V_TEMP 0x35ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35d100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35cf00))) $;
	Move (V_TEMP 0x35d200) (BinOp OP_LSHIFT (Var (V_TEMP 0x35d100)) (Word 0x1d 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35d000)) (Var (V_TEMP 0x35d200))) $;
	Move (V_TEMP 0x35d600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xbfffffff 32)) $;
	Move (V_TEMP 0x35d300) (BinOp OP_RSHIFT (Var R_YMM1) (Word 247 256)) $;
	Move (V_TEMP 0x35d400) (Extract 7 0 (Var (V_TEMP 0x35d300))) $;
	Move (V_TEMP 0x35d500) (BinOp OP_AND (Var (V_TEMP 0x35d400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35d700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35d500))) $;
	Move (V_TEMP 0x35d800) (BinOp OP_LSHIFT (Var (V_TEMP 0x35d700)) (Word 0x1e 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35d600)) (Var (V_TEMP 0x35d800))) $;
	Move (V_TEMP 0x35dc00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0x7fffffff 32)) $;
	Move (V_TEMP 0x35d900) (BinOp OP_RSHIFT (Var R_YMM1) (Word 255 256)) $;
	Move (V_TEMP 0x35da00) (Extract 7 0 (Var (V_TEMP 0x35d900))) $;
	Move (V_TEMP 0x35db00) (BinOp OP_AND (Var (V_TEMP 0x35da00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35dd00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35db00))) $;
	Move (V_TEMP 0x35de00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35dd00)) (Word 0x1f 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35dc00)) (Var (V_TEMP 0x35de00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029f4a7: TEST EAX,EAX *)
(*    2749607: TEST EAX,EAX *)
| 0x29f4a7 => Some (2,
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

(* 0x0029f4a9: JNZ 0x0029f460 *)
(*    2749609: JNZ 0x0029f460 *)
| 0x29f4a9 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29f460 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029f4ab: VPCMPEQB YMM1,YMM0,ymmword ptr [RDI + 0x61] *)
(*    2749611: VPCMPEQB YMM1,YMM0,ymmword ptr [RDI + 0x61] *)
| 0x29f4ab => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x61 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM0)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM0)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM0)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM0)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM0)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM0)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM0)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM0)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM0)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM0)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM0)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM0)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM0)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM0)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM0)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM0)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029f4b0: VPMOVMSKB EAX,YMM1 *)
(*    2749616: VPMOVMSKB EAX,YMM1 *)
| 0x29f4b0 => Some (4,
	Move (V_TEMP 0x351f00) (Word 0x0 32) $;
	Move (V_TEMP 0x352300) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffe 32)) $;
	Move (V_TEMP 0x352000) (BinOp OP_RSHIFT (Var R_YMM1) (Word 7 256)) $;
	Move (V_TEMP 0x352100) (Extract 7 0 (Var (V_TEMP 0x352000))) $;
	Move (V_TEMP 0x352200) (BinOp OP_AND (Var (V_TEMP 0x352100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352200))) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352300)) (Var (V_TEMP 0x352400))) $;
	Move (V_TEMP 0x352800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffd 32)) $;
	Move (V_TEMP 0x352500) (BinOp OP_RSHIFT (Var R_YMM1) (Word 15 256)) $;
	Move (V_TEMP 0x352600) (Extract 7 0 (Var (V_TEMP 0x352500))) $;
	Move (V_TEMP 0x352700) (BinOp OP_AND (Var (V_TEMP 0x352600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352700))) $;
	Move (V_TEMP 0x352a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x352900)) (Word 0x1 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352800)) (Var (V_TEMP 0x352a00))) $;
	Move (V_TEMP 0x352e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffb 32)) $;
	Move (V_TEMP 0x352b00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 23 256)) $;
	Move (V_TEMP 0x352c00) (Extract 7 0 (Var (V_TEMP 0x352b00))) $;
	Move (V_TEMP 0x352d00) (BinOp OP_AND (Var (V_TEMP 0x352c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352d00))) $;
	Move (V_TEMP 0x353000) (BinOp OP_LSHIFT (Var (V_TEMP 0x352f00)) (Word 0x2 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352e00)) (Var (V_TEMP 0x353000))) $;
	Move (V_TEMP 0x353400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffff7 32)) $;
	Move (V_TEMP 0x353100) (BinOp OP_RSHIFT (Var R_YMM1) (Word 31 256)) $;
	Move (V_TEMP 0x353200) (Extract 7 0 (Var (V_TEMP 0x353100))) $;
	Move (V_TEMP 0x353300) (BinOp OP_AND (Var (V_TEMP 0x353200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x353500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353300))) $;
	Move (V_TEMP 0x353600) (BinOp OP_LSHIFT (Var (V_TEMP 0x353500)) (Word 0x3 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x353400)) (Var (V_TEMP 0x353600))) $;
	Move (V_TEMP 0x353a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffef 32)) $;
	Move (V_TEMP 0x353700) (BinOp OP_RSHIFT (Var R_YMM1) (Word 39 256)) $;
	Move (V_TEMP 0x353800) (Extract 7 0 (Var (V_TEMP 0x353700))) $;
	Move (V_TEMP 0x353900) (BinOp OP_AND (Var (V_TEMP 0x353800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x353b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353900))) $;
	Move (V_TEMP 0x353c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x353b00)) (Word 0x4 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x353a00)) (Var (V_TEMP 0x353c00))) $;
	Move (V_TEMP 0x354000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffdf 32)) $;
	Move (V_TEMP 0x353d00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 47 256)) $;
	Move (V_TEMP 0x353e00) (Extract 7 0 (Var (V_TEMP 0x353d00))) $;
	Move (V_TEMP 0x353f00) (BinOp OP_AND (Var (V_TEMP 0x353e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353f00))) $;
	Move (V_TEMP 0x354200) (BinOp OP_LSHIFT (Var (V_TEMP 0x354100)) (Word 0x5 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354000)) (Var (V_TEMP 0x354200))) $;
	Move (V_TEMP 0x354600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffbf 32)) $;
	Move (V_TEMP 0x354300) (BinOp OP_RSHIFT (Var R_YMM1) (Word 55 256)) $;
	Move (V_TEMP 0x354400) (Extract 7 0 (Var (V_TEMP 0x354300))) $;
	Move (V_TEMP 0x354500) (BinOp OP_AND (Var (V_TEMP 0x354400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x354500))) $;
	Move (V_TEMP 0x354800) (BinOp OP_LSHIFT (Var (V_TEMP 0x354700)) (Word 0x6 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354600)) (Var (V_TEMP 0x354800))) $;
	Move (V_TEMP 0x354c00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffff7f 32)) $;
	Move (V_TEMP 0x354900) (BinOp OP_RSHIFT (Var R_YMM1) (Word 63 256)) $;
	Move (V_TEMP 0x354a00) (Extract 7 0 (Var (V_TEMP 0x354900))) $;
	Move (V_TEMP 0x354b00) (BinOp OP_AND (Var (V_TEMP 0x354a00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354d00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x354b00))) $;
	Move (V_TEMP 0x354e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x354d00)) (Word 0x7 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354c00)) (Var (V_TEMP 0x354e00))) $;
	Move (V_TEMP 0x355200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffeff 32)) $;
	Move (V_TEMP 0x354f00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 71 256)) $;
	Move (V_TEMP 0x355000) (Extract 7 0 (Var (V_TEMP 0x354f00))) $;
	Move (V_TEMP 0x355100) (BinOp OP_AND (Var (V_TEMP 0x355000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355100))) $;
	Move (V_TEMP 0x355400) (BinOp OP_LSHIFT (Var (V_TEMP 0x355300)) (Word 0x8 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355200)) (Var (V_TEMP 0x355400))) $;
	Move (V_TEMP 0x355800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffdff 32)) $;
	Move (V_TEMP 0x355500) (BinOp OP_RSHIFT (Var R_YMM1) (Word 79 256)) $;
	Move (V_TEMP 0x355600) (Extract 7 0 (Var (V_TEMP 0x355500))) $;
	Move (V_TEMP 0x355700) (BinOp OP_AND (Var (V_TEMP 0x355600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355700))) $;
	Move (V_TEMP 0x355a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x355900)) (Word 0x9 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355800)) (Var (V_TEMP 0x355a00))) $;
	Move (V_TEMP 0x355e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffbff 32)) $;
	Move (V_TEMP 0x355b00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 87 256)) $;
	Move (V_TEMP 0x355c00) (Extract 7 0 (Var (V_TEMP 0x355b00))) $;
	Move (V_TEMP 0x355d00) (BinOp OP_AND (Var (V_TEMP 0x355c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355d00))) $;
	Move (V_TEMP 0x356000) (BinOp OP_LSHIFT (Var (V_TEMP 0x355f00)) (Word 0xa 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355e00)) (Var (V_TEMP 0x356000))) $;
	Move (V_TEMP 0x356400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffff7ff 32)) $;
	Move (V_TEMP 0x356100) (BinOp OP_RSHIFT (Var R_YMM1) (Word 95 256)) $;
	Move (V_TEMP 0x356200) (Extract 7 0 (Var (V_TEMP 0x356100))) $;
	Move (V_TEMP 0x356300) (BinOp OP_AND (Var (V_TEMP 0x356200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x356500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356300))) $;
	Move (V_TEMP 0x356600) (BinOp OP_LSHIFT (Var (V_TEMP 0x356500)) (Word 0xb 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x356400)) (Var (V_TEMP 0x356600))) $;
	Move (V_TEMP 0x356a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffefff 32)) $;
	Move (V_TEMP 0x356700) (BinOp OP_RSHIFT (Var R_YMM1) (Word 103 256)) $;
	Move (V_TEMP 0x356800) (Extract 7 0 (Var (V_TEMP 0x356700))) $;
	Move (V_TEMP 0x356900) (BinOp OP_AND (Var (V_TEMP 0x356800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x356b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356900))) $;
	Move (V_TEMP 0x356c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x356b00)) (Word 0xc 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x356a00)) (Var (V_TEMP 0x356c00))) $;
	Move (V_TEMP 0x357000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffdfff 32)) $;
	Move (V_TEMP 0x356d00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 111 256)) $;
	Move (V_TEMP 0x356e00) (Extract 7 0 (Var (V_TEMP 0x356d00))) $;
	Move (V_TEMP 0x356f00) (BinOp OP_AND (Var (V_TEMP 0x356e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356f00))) $;
	Move (V_TEMP 0x357200) (BinOp OP_LSHIFT (Var (V_TEMP 0x357100)) (Word 0xd 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357000)) (Var (V_TEMP 0x357200))) $;
	Move (V_TEMP 0x357600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffbfff 32)) $;
	Move (V_TEMP 0x357300) (BinOp OP_RSHIFT (Var R_YMM1) (Word 119 256)) $;
	Move (V_TEMP 0x357400) (Extract 7 0 (Var (V_TEMP 0x357300))) $;
	Move (V_TEMP 0x357500) (BinOp OP_AND (Var (V_TEMP 0x357400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x357500))) $;
	Move (V_TEMP 0x357800) (BinOp OP_LSHIFT (Var (V_TEMP 0x357700)) (Word 0xe 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357600)) (Var (V_TEMP 0x357800))) $;
	Move (V_TEMP 0x357c00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffff7fff 32)) $;
	Move (V_TEMP 0x357900) (BinOp OP_RSHIFT (Var R_YMM1) (Word 127 256)) $;
	Move (V_TEMP 0x357a00) (Extract 7 0 (Var (V_TEMP 0x357900))) $;
	Move (V_TEMP 0x357b00) (BinOp OP_AND (Var (V_TEMP 0x357a00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357d00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x357b00))) $;
	Move (V_TEMP 0x357e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x357d00)) (Word 0xf 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357c00)) (Var (V_TEMP 0x357e00))) $;
	Move (V_TEMP 0x358200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffeffff 32)) $;
	Move (V_TEMP 0x357f00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 135 256)) $;
	Move (V_TEMP 0x358000) (Extract 7 0 (Var (V_TEMP 0x357f00))) $;
	Move (V_TEMP 0x358100) (BinOp OP_AND (Var (V_TEMP 0x358000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358100))) $;
	Move (V_TEMP 0x358400) (BinOp OP_LSHIFT (Var (V_TEMP 0x358300)) (Word 0x10 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358200)) (Var (V_TEMP 0x358400))) $;
	Move (V_TEMP 0x358800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffdffff 32)) $;
	Move (V_TEMP 0x358500) (BinOp OP_RSHIFT (Var R_YMM1) (Word 143 256)) $;
	Move (V_TEMP 0x358600) (Extract 7 0 (Var (V_TEMP 0x358500))) $;
	Move (V_TEMP 0x358700) (BinOp OP_AND (Var (V_TEMP 0x358600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358700))) $;
	Move (V_TEMP 0x358a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x358900)) (Word 0x11 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358800)) (Var (V_TEMP 0x358a00))) $;
	Move (V_TEMP 0x358e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffbffff 32)) $;
	Move (V_TEMP 0x358b00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 151 256)) $;
	Move (V_TEMP 0x358c00) (Extract 7 0 (Var (V_TEMP 0x358b00))) $;
	Move (V_TEMP 0x358d00) (BinOp OP_AND (Var (V_TEMP 0x358c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358d00))) $;
	Move (V_TEMP 0x359000) (BinOp OP_LSHIFT (Var (V_TEMP 0x358f00)) (Word 0x12 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358e00)) (Var (V_TEMP 0x359000))) $;
	Move (V_TEMP 0x359400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfff7ffff 32)) $;
	Move (V_TEMP 0x359100) (BinOp OP_RSHIFT (Var R_YMM1) (Word 159 256)) $;
	Move (V_TEMP 0x359200) (Extract 7 0 (Var (V_TEMP 0x359100))) $;
	Move (V_TEMP 0x359300) (BinOp OP_AND (Var (V_TEMP 0x359200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x359500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359300))) $;
	Move (V_TEMP 0x359600) (BinOp OP_LSHIFT (Var (V_TEMP 0x359500)) (Word 0x13 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x359400)) (Var (V_TEMP 0x359600))) $;
	Move (V_TEMP 0x359a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffefffff 32)) $;
	Move (V_TEMP 0x359700) (BinOp OP_RSHIFT (Var R_YMM1) (Word 167 256)) $;
	Move (V_TEMP 0x359800) (Extract 7 0 (Var (V_TEMP 0x359700))) $;
	Move (V_TEMP 0x359900) (BinOp OP_AND (Var (V_TEMP 0x359800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x359b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359900))) $;
	Move (V_TEMP 0x359c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x359b00)) (Word 0x14 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x359a00)) (Var (V_TEMP 0x359c00))) $;
	Move (V_TEMP 0x35a000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffdfffff 32)) $;
	Move (V_TEMP 0x359d00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 175 256)) $;
	Move (V_TEMP 0x359e00) (Extract 7 0 (Var (V_TEMP 0x359d00))) $;
	Move (V_TEMP 0x359f00) (BinOp OP_AND (Var (V_TEMP 0x359e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35a100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359f00))) $;
	Move (V_TEMP 0x35a200) (BinOp OP_LSHIFT (Var (V_TEMP 0x35a100)) (Word 0x15 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35a000)) (Var (V_TEMP 0x35a200))) $;
	Move (V_TEMP 0x35a600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffbfffff 32)) $;
	Move (V_TEMP 0x35a300) (BinOp OP_RSHIFT (Var R_YMM1) (Word 183 256)) $;
	Move (V_TEMP 0x35a400) (Extract 7 0 (Var (V_TEMP 0x35a300))) $;
	Move (V_TEMP 0x35a500) (BinOp OP_AND (Var (V_TEMP 0x35a400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35a700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35a500))) $;
	Move (V_TEMP 0x35a800) (BinOp OP_LSHIFT (Var (V_TEMP 0x35a700)) (Word 0x16 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35a600)) (Var (V_TEMP 0x35a800))) $;
	Move (V_TEMP 0x35ac00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xff7fffff 32)) $;
	Move (V_TEMP 0x35a900) (BinOp OP_RSHIFT (Var R_YMM1) (Word 191 256)) $;
	Move (V_TEMP 0x35aa00) (Extract 7 0 (Var (V_TEMP 0x35a900))) $;
	Move (V_TEMP 0x35ab00) (BinOp OP_AND (Var (V_TEMP 0x35aa00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35ad00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35ab00))) $;
	Move (V_TEMP 0x35ae00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35ad00)) (Word 0x17 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35ac00)) (Var (V_TEMP 0x35ae00))) $;
	Move (V_TEMP 0x35b200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfeffffff 32)) $;
	Move (V_TEMP 0x35af00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 199 256)) $;
	Move (V_TEMP 0x35b000) (Extract 7 0 (Var (V_TEMP 0x35af00))) $;
	Move (V_TEMP 0x35b100) (BinOp OP_AND (Var (V_TEMP 0x35b000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35b300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35b100))) $;
	Move (V_TEMP 0x35b400) (BinOp OP_LSHIFT (Var (V_TEMP 0x35b300)) (Word 0x18 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35b200)) (Var (V_TEMP 0x35b400))) $;
	Move (V_TEMP 0x35b800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfdffffff 32)) $;
	Move (V_TEMP 0x35b500) (BinOp OP_RSHIFT (Var R_YMM1) (Word 207 256)) $;
	Move (V_TEMP 0x35b600) (Extract 7 0 (Var (V_TEMP 0x35b500))) $;
	Move (V_TEMP 0x35b700) (BinOp OP_AND (Var (V_TEMP 0x35b600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35b900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35b700))) $;
	Move (V_TEMP 0x35ba00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35b900)) (Word 0x19 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35b800)) (Var (V_TEMP 0x35ba00))) $;
	Move (V_TEMP 0x35be00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfbffffff 32)) $;
	Move (V_TEMP 0x35bb00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 215 256)) $;
	Move (V_TEMP 0x35bc00) (Extract 7 0 (Var (V_TEMP 0x35bb00))) $;
	Move (V_TEMP 0x35bd00) (BinOp OP_AND (Var (V_TEMP 0x35bc00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35bf00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35bd00))) $;
	Move (V_TEMP 0x35c000) (BinOp OP_LSHIFT (Var (V_TEMP 0x35bf00)) (Word 0x1a 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35be00)) (Var (V_TEMP 0x35c000))) $;
	Move (V_TEMP 0x35c400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xf7ffffff 32)) $;
	Move (V_TEMP 0x35c100) (BinOp OP_RSHIFT (Var R_YMM1) (Word 223 256)) $;
	Move (V_TEMP 0x35c200) (Extract 7 0 (Var (V_TEMP 0x35c100))) $;
	Move (V_TEMP 0x35c300) (BinOp OP_AND (Var (V_TEMP 0x35c200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35c500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35c300))) $;
	Move (V_TEMP 0x35c600) (BinOp OP_LSHIFT (Var (V_TEMP 0x35c500)) (Word 0x1b 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35c400)) (Var (V_TEMP 0x35c600))) $;
	Move (V_TEMP 0x35ca00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xefffffff 32)) $;
	Move (V_TEMP 0x35c700) (BinOp OP_RSHIFT (Var R_YMM1) (Word 231 256)) $;
	Move (V_TEMP 0x35c800) (Extract 7 0 (Var (V_TEMP 0x35c700))) $;
	Move (V_TEMP 0x35c900) (BinOp OP_AND (Var (V_TEMP 0x35c800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35cb00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35c900))) $;
	Move (V_TEMP 0x35cc00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35cb00)) (Word 0x1c 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35ca00)) (Var (V_TEMP 0x35cc00))) $;
	Move (V_TEMP 0x35d000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xdfffffff 32)) $;
	Move (V_TEMP 0x35cd00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 239 256)) $;
	Move (V_TEMP 0x35ce00) (Extract 7 0 (Var (V_TEMP 0x35cd00))) $;
	Move (V_TEMP 0x35cf00) (BinOp OP_AND (Var (V_TEMP 0x35ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35d100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35cf00))) $;
	Move (V_TEMP 0x35d200) (BinOp OP_LSHIFT (Var (V_TEMP 0x35d100)) (Word 0x1d 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35d000)) (Var (V_TEMP 0x35d200))) $;
	Move (V_TEMP 0x35d600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xbfffffff 32)) $;
	Move (V_TEMP 0x35d300) (BinOp OP_RSHIFT (Var R_YMM1) (Word 247 256)) $;
	Move (V_TEMP 0x35d400) (Extract 7 0 (Var (V_TEMP 0x35d300))) $;
	Move (V_TEMP 0x35d500) (BinOp OP_AND (Var (V_TEMP 0x35d400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35d700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35d500))) $;
	Move (V_TEMP 0x35d800) (BinOp OP_LSHIFT (Var (V_TEMP 0x35d700)) (Word 0x1e 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35d600)) (Var (V_TEMP 0x35d800))) $;
	Move (V_TEMP 0x35dc00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0x7fffffff 32)) $;
	Move (V_TEMP 0x35d900) (BinOp OP_RSHIFT (Var R_YMM1) (Word 255 256)) $;
	Move (V_TEMP 0x35da00) (Extract 7 0 (Var (V_TEMP 0x35d900))) $;
	Move (V_TEMP 0x35db00) (BinOp OP_AND (Var (V_TEMP 0x35da00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35dd00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35db00))) $;
	Move (V_TEMP 0x35de00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35dd00)) (Word 0x1f 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35dc00)) (Var (V_TEMP 0x35de00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029f4b4: TEST EAX,EAX *)
(*    2749620: TEST EAX,EAX *)
| 0x29f4b4 => Some (2,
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

(* 0x0029f4b6: JNZ 0x0029f470 *)
(*    2749622: JNZ 0x0029f470 *)
| 0x29f4b6 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29f470 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029f4b8: INC RDI *)
(*    2749624: INC RDI *)
| 0x29f4b8 => Some (3,
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDI) (Word 0x1 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_PLUS (Var R_RDI) (Word 0x1 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f4bb: OR RDI,0x7f *)
(*    2749627: OR RDI,0x7f *)
| 0x29f4bb => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RDI (BinOp OP_OR (Var R_RDI) (Word 0x7f 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f4bf: NOP *)
(*    2749631: NOP *)
| 0x29f4bf => Some (1,
	Nop
)

(* 0x0029f4c0: VMOVDQA YMM1,ymmword ptr [RDI + 0x1] *)
(*    2749632: VMOVDQA YMM1,ymmword ptr [RDI + 0x1] *)
| 0x29f4c0 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x1 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move R_YMM1 (Var (V_TEMP 0xd800)) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var R_YMM1)))
)

(* 0x0029f4c5: VPMINUB YMM2,YMM1,ymmword ptr [RDI + 0x21] *)
(*    2749637: VPMINUB YMM2,YMM1,ymmword ptr [RDI + 0x21] *)
| 0x29f4c5 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x21 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move (V_TEMP 0x306c00) (Concat (Ite (BinOp OP_LT (Extract 255 248 (Var R_YMM1)) (Extract 255 248 (Var (V_TEMP 0xd800)))) (Extract 255 248 (Var R_YMM1)) (Extract 255 248 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 247 240 (Var R_YMM1)) (Extract 247 240 (Var (V_TEMP 0xd800)))) (Extract 247 240 (Var R_YMM1)) (Extract 247 240 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 239 232 (Var R_YMM1)) (Extract 239 232 (Var (V_TEMP 0xd800)))) (Extract 239 232 (Var R_YMM1)) (Extract 239 232 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 231 224 (Var R_YMM1)) (Extract 231 224 (Var (V_TEMP 0xd800)))) (Extract 231 224 (Var R_YMM1)) (Extract 231 224 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 223 216 (Var R_YMM1)) (Extract 223 216 (Var (V_TEMP 0xd800)))) (Extract 223 216 (Var R_YMM1)) (Extract 223 216 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 215 208 (Var R_YMM1)) (Extract 215 208 (Var (V_TEMP 0xd800)))) (Extract 215 208 (Var R_YMM1)) (Extract 215 208 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 207 200 (Var R_YMM1)) (Extract 207 200 (Var (V_TEMP 0xd800)))) (Extract 207 200 (Var R_YMM1)) (Extract 207 200 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 199 192 (Var R_YMM1)) (Extract 199 192 (Var (V_TEMP 0xd800)))) (Extract 199 192 (Var R_YMM1)) (Extract 199 192 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 191 184 (Var R_YMM1)) (Extract 191 184 (Var (V_TEMP 0xd800)))) (Extract 191 184 (Var R_YMM1)) (Extract 191 184 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 183 176 (Var R_YMM1)) (Extract 183 176 (Var (V_TEMP 0xd800)))) (Extract 183 176 (Var R_YMM1)) (Extract 183 176 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 175 168 (Var R_YMM1)) (Extract 175 168 (Var (V_TEMP 0xd800)))) (Extract 175 168 (Var R_YMM1)) (Extract 175 168 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 167 160 (Var R_YMM1)) (Extract 167 160 (Var (V_TEMP 0xd800)))) (Extract 167 160 (Var R_YMM1)) (Extract 167 160 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 159 152 (Var R_YMM1)) (Extract 159 152 (Var (V_TEMP 0xd800)))) (Extract 159 152 (Var R_YMM1)) (Extract 159 152 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 151 144 (Var R_YMM1)) (Extract 151 144 (Var (V_TEMP 0xd800)))) (Extract 151 144 (Var R_YMM1)) (Extract 151 144 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 143 136 (Var R_YMM1)) (Extract 143 136 (Var (V_TEMP 0xd800)))) (Extract 143 136 (Var R_YMM1)) (Extract 143 136 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 135 128 (Var R_YMM1)) (Extract 135 128 (Var (V_TEMP 0xd800)))) (Extract 135 128 (Var R_YMM1)) (Extract 135 128 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 127 120 (Var R_YMM1)) (Extract 127 120 (Var (V_TEMP 0xd800)))) (Extract 127 120 (Var R_YMM1)) (Extract 127 120 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 119 112 (Var R_YMM1)) (Extract 119 112 (Var (V_TEMP 0xd800)))) (Extract 119 112 (Var R_YMM1)) (Extract 119 112 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 111 104 (Var R_YMM1)) (Extract 111 104 (Var (V_TEMP 0xd800)))) (Extract 111 104 (Var R_YMM1)) (Extract 111 104 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 103 96 (Var R_YMM1)) (Extract 103 96 (Var (V_TEMP 0xd800)))) (Extract 103 96 (Var R_YMM1)) (Extract 103 96 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 95 88 (Var R_YMM1)) (Extract 95 88 (Var (V_TEMP 0xd800)))) (Extract 95 88 (Var R_YMM1)) (Extract 95 88 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 87 80 (Var R_YMM1)) (Extract 87 80 (Var (V_TEMP 0xd800)))) (Extract 87 80 (Var R_YMM1)) (Extract 87 80 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 79 72 (Var R_YMM1)) (Extract 79 72 (Var (V_TEMP 0xd800)))) (Extract 79 72 (Var R_YMM1)) (Extract 79 72 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 71 64 (Var R_YMM1)) (Extract 71 64 (Var (V_TEMP 0xd800)))) (Extract 71 64 (Var R_YMM1)) (Extract 71 64 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 63 56 (Var R_YMM1)) (Extract 63 56 (Var (V_TEMP 0xd800)))) (Extract 63 56 (Var R_YMM1)) (Extract 63 56 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 55 48 (Var R_YMM1)) (Extract 55 48 (Var (V_TEMP 0xd800)))) (Extract 55 48 (Var R_YMM1)) (Extract 55 48 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 47 40 (Var R_YMM1)) (Extract 47 40 (Var (V_TEMP 0xd800)))) (Extract 47 40 (Var R_YMM1)) (Extract 47 40 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 39 32 (Var R_YMM1)) (Extract 39 32 (Var (V_TEMP 0xd800)))) (Extract 39 32 (Var R_YMM1)) (Extract 39 32 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 31 24 (Var R_YMM1)) (Extract 31 24 (Var (V_TEMP 0xd800)))) (Extract 31 24 (Var R_YMM1)) (Extract 31 24 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 23 16 (Var R_YMM1)) (Extract 23 16 (Var (V_TEMP 0xd800)))) (Extract 23 16 (Var R_YMM1)) (Extract 23 16 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 15 8 (Var R_YMM1)) (Extract 15 8 (Var (V_TEMP 0xd800)))) (Extract 15 8 (Var R_YMM1)) (Extract 15 8 (Var (V_TEMP 0xd800)))) (Ite (BinOp OP_LT (Extract 7 0 (Var R_YMM1)) (Extract 7 0 (Var (V_TEMP 0xd800)))) (Extract 7 0 (Var R_YMM1)) (Extract 7 0 (Var (V_TEMP 0xd800))))))))))))))))))))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x306c00))))
)

(* 0x0029f4ca: VMOVDQA YMM3,ymmword ptr [RDI + 0x41] *)
(*    2749642: VMOVDQA YMM3,ymmword ptr [RDI + 0x41] *)
| 0x29f4ca => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x41 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move R_YMM3 (Var (V_TEMP 0xd800)) $;
	Move R_YMM3 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var R_YMM3)))
)

(* 0x0029f4cf: VPMINUB YMM4,YMM3,ymmword ptr [RDI + 0x61] *)
(*    2749647: VPMINUB YMM4,YMM3,ymmword ptr [RDI + 0x61] *)
| 0x29f4cf => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x61 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move (V_TEMP 0x306c00) (Concat (Ite (BinOp OP_LT (Extract 255 248 (Var R_YMM3)) (Extract 255 248 (Var (V_TEMP 0xd800)))) (Extract 255 248 (Var R_YMM3)) (Extract 255 248 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 247 240 (Var R_YMM3)) (Extract 247 240 (Var (V_TEMP 0xd800)))) (Extract 247 240 (Var R_YMM3)) (Extract 247 240 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 239 232 (Var R_YMM3)) (Extract 239 232 (Var (V_TEMP 0xd800)))) (Extract 239 232 (Var R_YMM3)) (Extract 239 232 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 231 224 (Var R_YMM3)) (Extract 231 224 (Var (V_TEMP 0xd800)))) (Extract 231 224 (Var R_YMM3)) (Extract 231 224 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 223 216 (Var R_YMM3)) (Extract 223 216 (Var (V_TEMP 0xd800)))) (Extract 223 216 (Var R_YMM3)) (Extract 223 216 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 215 208 (Var R_YMM3)) (Extract 215 208 (Var (V_TEMP 0xd800)))) (Extract 215 208 (Var R_YMM3)) (Extract 215 208 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 207 200 (Var R_YMM3)) (Extract 207 200 (Var (V_TEMP 0xd800)))) (Extract 207 200 (Var R_YMM3)) (Extract 207 200 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 199 192 (Var R_YMM3)) (Extract 199 192 (Var (V_TEMP 0xd800)))) (Extract 199 192 (Var R_YMM3)) (Extract 199 192 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 191 184 (Var R_YMM3)) (Extract 191 184 (Var (V_TEMP 0xd800)))) (Extract 191 184 (Var R_YMM3)) (Extract 191 184 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 183 176 (Var R_YMM3)) (Extract 183 176 (Var (V_TEMP 0xd800)))) (Extract 183 176 (Var R_YMM3)) (Extract 183 176 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 175 168 (Var R_YMM3)) (Extract 175 168 (Var (V_TEMP 0xd800)))) (Extract 175 168 (Var R_YMM3)) (Extract 175 168 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 167 160 (Var R_YMM3)) (Extract 167 160 (Var (V_TEMP 0xd800)))) (Extract 167 160 (Var R_YMM3)) (Extract 167 160 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 159 152 (Var R_YMM3)) (Extract 159 152 (Var (V_TEMP 0xd800)))) (Extract 159 152 (Var R_YMM3)) (Extract 159 152 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 151 144 (Var R_YMM3)) (Extract 151 144 (Var (V_TEMP 0xd800)))) (Extract 151 144 (Var R_YMM3)) (Extract 151 144 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 143 136 (Var R_YMM3)) (Extract 143 136 (Var (V_TEMP 0xd800)))) (Extract 143 136 (Var R_YMM3)) (Extract 143 136 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 135 128 (Var R_YMM3)) (Extract 135 128 (Var (V_TEMP 0xd800)))) (Extract 135 128 (Var R_YMM3)) (Extract 135 128 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 127 120 (Var R_YMM3)) (Extract 127 120 (Var (V_TEMP 0xd800)))) (Extract 127 120 (Var R_YMM3)) (Extract 127 120 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 119 112 (Var R_YMM3)) (Extract 119 112 (Var (V_TEMP 0xd800)))) (Extract 119 112 (Var R_YMM3)) (Extract 119 112 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 111 104 (Var R_YMM3)) (Extract 111 104 (Var (V_TEMP 0xd800)))) (Extract 111 104 (Var R_YMM3)) (Extract 111 104 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 103 96 (Var R_YMM3)) (Extract 103 96 (Var (V_TEMP 0xd800)))) (Extract 103 96 (Var R_YMM3)) (Extract 103 96 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 95 88 (Var R_YMM3)) (Extract 95 88 (Var (V_TEMP 0xd800)))) (Extract 95 88 (Var R_YMM3)) (Extract 95 88 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 87 80 (Var R_YMM3)) (Extract 87 80 (Var (V_TEMP 0xd800)))) (Extract 87 80 (Var R_YMM3)) (Extract 87 80 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 79 72 (Var R_YMM3)) (Extract 79 72 (Var (V_TEMP 0xd800)))) (Extract 79 72 (Var R_YMM3)) (Extract 79 72 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 71 64 (Var R_YMM3)) (Extract 71 64 (Var (V_TEMP 0xd800)))) (Extract 71 64 (Var R_YMM3)) (Extract 71 64 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 63 56 (Var R_YMM3)) (Extract 63 56 (Var (V_TEMP 0xd800)))) (Extract 63 56 (Var R_YMM3)) (Extract 63 56 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 55 48 (Var R_YMM3)) (Extract 55 48 (Var (V_TEMP 0xd800)))) (Extract 55 48 (Var R_YMM3)) (Extract 55 48 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 47 40 (Var R_YMM3)) (Extract 47 40 (Var (V_TEMP 0xd800)))) (Extract 47 40 (Var R_YMM3)) (Extract 47 40 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 39 32 (Var R_YMM3)) (Extract 39 32 (Var (V_TEMP 0xd800)))) (Extract 39 32 (Var R_YMM3)) (Extract 39 32 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 31 24 (Var R_YMM3)) (Extract 31 24 (Var (V_TEMP 0xd800)))) (Extract 31 24 (Var R_YMM3)) (Extract 31 24 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 23 16 (Var R_YMM3)) (Extract 23 16 (Var (V_TEMP 0xd800)))) (Extract 23 16 (Var R_YMM3)) (Extract 23 16 (Var (V_TEMP 0xd800)))) (Concat (Ite (BinOp OP_LT (Extract 15 8 (Var R_YMM3)) (Extract 15 8 (Var (V_TEMP 0xd800)))) (Extract 15 8 (Var R_YMM3)) (Extract 15 8 (Var (V_TEMP 0xd800)))) (Ite (BinOp OP_LT (Extract 7 0 (Var R_YMM3)) (Extract 7 0 (Var (V_TEMP 0xd800)))) (Extract 7 0 (Var R_YMM3)) (Extract 7 0 (Var (V_TEMP 0xd800))))))))))))))))))))))))))))))))))) $;
	Move R_YMM4 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x306c00))))
)

(* 0x0029f4d4: VPMINUB YMM5,YMM4,YMM2 *)
(*    2749652: VPMINUB YMM5,YMM4,YMM2 *)
| 0x29f4d4 => Some (4,
	Move (V_TEMP 0x306c00) (Concat (Ite (BinOp OP_LT (Extract 255 248 (Var R_YMM4)) (Extract 255 248 (Var R_YMM2))) (Extract 255 248 (Var R_YMM4)) (Extract 255 248 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 247 240 (Var R_YMM4)) (Extract 247 240 (Var R_YMM2))) (Extract 247 240 (Var R_YMM4)) (Extract 247 240 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 239 232 (Var R_YMM4)) (Extract 239 232 (Var R_YMM2))) (Extract 239 232 (Var R_YMM4)) (Extract 239 232 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 231 224 (Var R_YMM4)) (Extract 231 224 (Var R_YMM2))) (Extract 231 224 (Var R_YMM4)) (Extract 231 224 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 223 216 (Var R_YMM4)) (Extract 223 216 (Var R_YMM2))) (Extract 223 216 (Var R_YMM4)) (Extract 223 216 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 215 208 (Var R_YMM4)) (Extract 215 208 (Var R_YMM2))) (Extract 215 208 (Var R_YMM4)) (Extract 215 208 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 207 200 (Var R_YMM4)) (Extract 207 200 (Var R_YMM2))) (Extract 207 200 (Var R_YMM4)) (Extract 207 200 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 199 192 (Var R_YMM4)) (Extract 199 192 (Var R_YMM2))) (Extract 199 192 (Var R_YMM4)) (Extract 199 192 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 191 184 (Var R_YMM4)) (Extract 191 184 (Var R_YMM2))) (Extract 191 184 (Var R_YMM4)) (Extract 191 184 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 183 176 (Var R_YMM4)) (Extract 183 176 (Var R_YMM2))) (Extract 183 176 (Var R_YMM4)) (Extract 183 176 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 175 168 (Var R_YMM4)) (Extract 175 168 (Var R_YMM2))) (Extract 175 168 (Var R_YMM4)) (Extract 175 168 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 167 160 (Var R_YMM4)) (Extract 167 160 (Var R_YMM2))) (Extract 167 160 (Var R_YMM4)) (Extract 167 160 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 159 152 (Var R_YMM4)) (Extract 159 152 (Var R_YMM2))) (Extract 159 152 (Var R_YMM4)) (Extract 159 152 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 151 144 (Var R_YMM4)) (Extract 151 144 (Var R_YMM2))) (Extract 151 144 (Var R_YMM4)) (Extract 151 144 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 143 136 (Var R_YMM4)) (Extract 143 136 (Var R_YMM2))) (Extract 143 136 (Var R_YMM4)) (Extract 143 136 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 135 128 (Var R_YMM4)) (Extract 135 128 (Var R_YMM2))) (Extract 135 128 (Var R_YMM4)) (Extract 135 128 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 127 120 (Var R_YMM4)) (Extract 127 120 (Var R_YMM2))) (Extract 127 120 (Var R_YMM4)) (Extract 127 120 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 119 112 (Var R_YMM4)) (Extract 119 112 (Var R_YMM2))) (Extract 119 112 (Var R_YMM4)) (Extract 119 112 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 111 104 (Var R_YMM4)) (Extract 111 104 (Var R_YMM2))) (Extract 111 104 (Var R_YMM4)) (Extract 111 104 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 103 96 (Var R_YMM4)) (Extract 103 96 (Var R_YMM2))) (Extract 103 96 (Var R_YMM4)) (Extract 103 96 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 95 88 (Var R_YMM4)) (Extract 95 88 (Var R_YMM2))) (Extract 95 88 (Var R_YMM4)) (Extract 95 88 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 87 80 (Var R_YMM4)) (Extract 87 80 (Var R_YMM2))) (Extract 87 80 (Var R_YMM4)) (Extract 87 80 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 79 72 (Var R_YMM4)) (Extract 79 72 (Var R_YMM2))) (Extract 79 72 (Var R_YMM4)) (Extract 79 72 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 71 64 (Var R_YMM4)) (Extract 71 64 (Var R_YMM2))) (Extract 71 64 (Var R_YMM4)) (Extract 71 64 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 63 56 (Var R_YMM4)) (Extract 63 56 (Var R_YMM2))) (Extract 63 56 (Var R_YMM4)) (Extract 63 56 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 55 48 (Var R_YMM4)) (Extract 55 48 (Var R_YMM2))) (Extract 55 48 (Var R_YMM4)) (Extract 55 48 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 47 40 (Var R_YMM4)) (Extract 47 40 (Var R_YMM2))) (Extract 47 40 (Var R_YMM4)) (Extract 47 40 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 39 32 (Var R_YMM4)) (Extract 39 32 (Var R_YMM2))) (Extract 39 32 (Var R_YMM4)) (Extract 39 32 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 31 24 (Var R_YMM4)) (Extract 31 24 (Var R_YMM2))) (Extract 31 24 (Var R_YMM4)) (Extract 31 24 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 23 16 (Var R_YMM4)) (Extract 23 16 (Var R_YMM2))) (Extract 23 16 (Var R_YMM4)) (Extract 23 16 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 15 8 (Var R_YMM4)) (Extract 15 8 (Var R_YMM2))) (Extract 15 8 (Var R_YMM4)) (Extract 15 8 (Var R_YMM2))) (Ite (BinOp OP_LT (Extract 7 0 (Var R_YMM4)) (Extract 7 0 (Var R_YMM2))) (Extract 7 0 (Var R_YMM4)) (Extract 7 0 (Var R_YMM2)))))))))))))))))))))))))))))))))) $;
	Move R_YMM5 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x306c00))))
)

(* 0x0029f4d8: VPCMPEQB YMM5,YMM0,YMM5 *)
(*    2749656: VPCMPEQB YMM5,YMM0,YMM5 *)
| 0x29f4d8 => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM0)) (Extract 255 248 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM0)) (Extract 247 240 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM0)) (Extract 239 232 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM0)) (Extract 231 224 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM0)) (Extract 223 216 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM0)) (Extract 215 208 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM0)) (Extract 207 200 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM0)) (Extract 199 192 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM0)) (Extract 191 184 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM0)) (Extract 183 176 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM0)) (Extract 175 168 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM0)) (Extract 167 160 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM0)) (Extract 159 152 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM0)) (Extract 151 144 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM0)) (Extract 143 136 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM0)) (Extract 135 128 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var R_YMM5)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var R_YMM5)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM5 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029f4dc: VPMOVMSKB ECX,YMM5 *)
(*    2749660: VPMOVMSKB ECX,YMM5 *)
| 0x29f4dc => Some (4,
	Move (V_TEMP 0x351f00) (Word 0x0 32) $;
	Move (V_TEMP 0x352300) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffe 32)) $;
	Move (V_TEMP 0x352000) (BinOp OP_RSHIFT (Var R_YMM5) (Word 7 256)) $;
	Move (V_TEMP 0x352100) (Extract 7 0 (Var (V_TEMP 0x352000))) $;
	Move (V_TEMP 0x352200) (BinOp OP_AND (Var (V_TEMP 0x352100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352200))) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352300)) (Var (V_TEMP 0x352400))) $;
	Move (V_TEMP 0x352800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffd 32)) $;
	Move (V_TEMP 0x352500) (BinOp OP_RSHIFT (Var R_YMM5) (Word 15 256)) $;
	Move (V_TEMP 0x352600) (Extract 7 0 (Var (V_TEMP 0x352500))) $;
	Move (V_TEMP 0x352700) (BinOp OP_AND (Var (V_TEMP 0x352600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352700))) $;
	Move (V_TEMP 0x352a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x352900)) (Word 0x1 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352800)) (Var (V_TEMP 0x352a00))) $;
	Move (V_TEMP 0x352e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffb 32)) $;
	Move (V_TEMP 0x352b00) (BinOp OP_RSHIFT (Var R_YMM5) (Word 23 256)) $;
	Move (V_TEMP 0x352c00) (Extract 7 0 (Var (V_TEMP 0x352b00))) $;
	Move (V_TEMP 0x352d00) (BinOp OP_AND (Var (V_TEMP 0x352c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352d00))) $;
	Move (V_TEMP 0x353000) (BinOp OP_LSHIFT (Var (V_TEMP 0x352f00)) (Word 0x2 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352e00)) (Var (V_TEMP 0x353000))) $;
	Move (V_TEMP 0x353400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffff7 32)) $;
	Move (V_TEMP 0x353100) (BinOp OP_RSHIFT (Var R_YMM5) (Word 31 256)) $;
	Move (V_TEMP 0x353200) (Extract 7 0 (Var (V_TEMP 0x353100))) $;
	Move (V_TEMP 0x353300) (BinOp OP_AND (Var (V_TEMP 0x353200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x353500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353300))) $;
	Move (V_TEMP 0x353600) (BinOp OP_LSHIFT (Var (V_TEMP 0x353500)) (Word 0x3 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x353400)) (Var (V_TEMP 0x353600))) $;
	Move (V_TEMP 0x353a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffef 32)) $;
	Move (V_TEMP 0x353700) (BinOp OP_RSHIFT (Var R_YMM5) (Word 39 256)) $;
	Move (V_TEMP 0x353800) (Extract 7 0 (Var (V_TEMP 0x353700))) $;
	Move (V_TEMP 0x353900) (BinOp OP_AND (Var (V_TEMP 0x353800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x353b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353900))) $;
	Move (V_TEMP 0x353c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x353b00)) (Word 0x4 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x353a00)) (Var (V_TEMP 0x353c00))) $;
	Move (V_TEMP 0x354000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffdf 32)) $;
	Move (V_TEMP 0x353d00) (BinOp OP_RSHIFT (Var R_YMM5) (Word 47 256)) $;
	Move (V_TEMP 0x353e00) (Extract 7 0 (Var (V_TEMP 0x353d00))) $;
	Move (V_TEMP 0x353f00) (BinOp OP_AND (Var (V_TEMP 0x353e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353f00))) $;
	Move (V_TEMP 0x354200) (BinOp OP_LSHIFT (Var (V_TEMP 0x354100)) (Word 0x5 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354000)) (Var (V_TEMP 0x354200))) $;
	Move (V_TEMP 0x354600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffbf 32)) $;
	Move (V_TEMP 0x354300) (BinOp OP_RSHIFT (Var R_YMM5) (Word 55 256)) $;
	Move (V_TEMP 0x354400) (Extract 7 0 (Var (V_TEMP 0x354300))) $;
	Move (V_TEMP 0x354500) (BinOp OP_AND (Var (V_TEMP 0x354400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x354500))) $;
	Move (V_TEMP 0x354800) (BinOp OP_LSHIFT (Var (V_TEMP 0x354700)) (Word 0x6 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354600)) (Var (V_TEMP 0x354800))) $;
	Move (V_TEMP 0x354c00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffff7f 32)) $;
	Move (V_TEMP 0x354900) (BinOp OP_RSHIFT (Var R_YMM5) (Word 63 256)) $;
	Move (V_TEMP 0x354a00) (Extract 7 0 (Var (V_TEMP 0x354900))) $;
	Move (V_TEMP 0x354b00) (BinOp OP_AND (Var (V_TEMP 0x354a00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354d00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x354b00))) $;
	Move (V_TEMP 0x354e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x354d00)) (Word 0x7 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354c00)) (Var (V_TEMP 0x354e00))) $;
	Move (V_TEMP 0x355200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffeff 32)) $;
	Move (V_TEMP 0x354f00) (BinOp OP_RSHIFT (Var R_YMM5) (Word 71 256)) $;
	Move (V_TEMP 0x355000) (Extract 7 0 (Var (V_TEMP 0x354f00))) $;
	Move (V_TEMP 0x355100) (BinOp OP_AND (Var (V_TEMP 0x355000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355100))) $;
	Move (V_TEMP 0x355400) (BinOp OP_LSHIFT (Var (V_TEMP 0x355300)) (Word 0x8 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355200)) (Var (V_TEMP 0x355400))) $;
	Move (V_TEMP 0x355800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffdff 32)) $;
	Move (V_TEMP 0x355500) (BinOp OP_RSHIFT (Var R_YMM5) (Word 79 256)) $;
	Move (V_TEMP 0x355600) (Extract 7 0 (Var (V_TEMP 0x355500))) $;
	Move (V_TEMP 0x355700) (BinOp OP_AND (Var (V_TEMP 0x355600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355700))) $;
	Move (V_TEMP 0x355a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x355900)) (Word 0x9 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355800)) (Var (V_TEMP 0x355a00))) $;
	Move (V_TEMP 0x355e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffbff 32)) $;
	Move (V_TEMP 0x355b00) (BinOp OP_RSHIFT (Var R_YMM5) (Word 87 256)) $;
	Move (V_TEMP 0x355c00) (Extract 7 0 (Var (V_TEMP 0x355b00))) $;
	Move (V_TEMP 0x355d00) (BinOp OP_AND (Var (V_TEMP 0x355c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355d00))) $;
	Move (V_TEMP 0x356000) (BinOp OP_LSHIFT (Var (V_TEMP 0x355f00)) (Word 0xa 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355e00)) (Var (V_TEMP 0x356000))) $;
	Move (V_TEMP 0x356400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffff7ff 32)) $;
	Move (V_TEMP 0x356100) (BinOp OP_RSHIFT (Var R_YMM5) (Word 95 256)) $;
	Move (V_TEMP 0x356200) (Extract 7 0 (Var (V_TEMP 0x356100))) $;
	Move (V_TEMP 0x356300) (BinOp OP_AND (Var (V_TEMP 0x356200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x356500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356300))) $;
	Move (V_TEMP 0x356600) (BinOp OP_LSHIFT (Var (V_TEMP 0x356500)) (Word 0xb 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x356400)) (Var (V_TEMP 0x356600))) $;
	Move (V_TEMP 0x356a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffefff 32)) $;
	Move (V_TEMP 0x356700) (BinOp OP_RSHIFT (Var R_YMM5) (Word 103 256)) $;
	Move (V_TEMP 0x356800) (Extract 7 0 (Var (V_TEMP 0x356700))) $;
	Move (V_TEMP 0x356900) (BinOp OP_AND (Var (V_TEMP 0x356800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x356b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356900))) $;
	Move (V_TEMP 0x356c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x356b00)) (Word 0xc 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x356a00)) (Var (V_TEMP 0x356c00))) $;
	Move (V_TEMP 0x357000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffdfff 32)) $;
	Move (V_TEMP 0x356d00) (BinOp OP_RSHIFT (Var R_YMM5) (Word 111 256)) $;
	Move (V_TEMP 0x356e00) (Extract 7 0 (Var (V_TEMP 0x356d00))) $;
	Move (V_TEMP 0x356f00) (BinOp OP_AND (Var (V_TEMP 0x356e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356f00))) $;
	Move (V_TEMP 0x357200) (BinOp OP_LSHIFT (Var (V_TEMP 0x357100)) (Word 0xd 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357000)) (Var (V_TEMP 0x357200))) $;
	Move (V_TEMP 0x357600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffbfff 32)) $;
	Move (V_TEMP 0x357300) (BinOp OP_RSHIFT (Var R_YMM5) (Word 119 256)) $;
	Move (V_TEMP 0x357400) (Extract 7 0 (Var (V_TEMP 0x357300))) $;
	Move (V_TEMP 0x357500) (BinOp OP_AND (Var (V_TEMP 0x357400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x357500))) $;
	Move (V_TEMP 0x357800) (BinOp OP_LSHIFT (Var (V_TEMP 0x357700)) (Word 0xe 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357600)) (Var (V_TEMP 0x357800))) $;
	Move (V_TEMP 0x357c00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffff7fff 32)) $;
	Move (V_TEMP 0x357900) (BinOp OP_RSHIFT (Var R_YMM5) (Word 127 256)) $;
	Move (V_TEMP 0x357a00) (Extract 7 0 (Var (V_TEMP 0x357900))) $;
	Move (V_TEMP 0x357b00) (BinOp OP_AND (Var (V_TEMP 0x357a00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357d00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x357b00))) $;
	Move (V_TEMP 0x357e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x357d00)) (Word 0xf 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357c00)) (Var (V_TEMP 0x357e00))) $;
	Move (V_TEMP 0x358200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffeffff 32)) $;
	Move (V_TEMP 0x357f00) (BinOp OP_RSHIFT (Var R_YMM5) (Word 135 256)) $;
	Move (V_TEMP 0x358000) (Extract 7 0 (Var (V_TEMP 0x357f00))) $;
	Move (V_TEMP 0x358100) (BinOp OP_AND (Var (V_TEMP 0x358000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358100))) $;
	Move (V_TEMP 0x358400) (BinOp OP_LSHIFT (Var (V_TEMP 0x358300)) (Word 0x10 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358200)) (Var (V_TEMP 0x358400))) $;
	Move (V_TEMP 0x358800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffdffff 32)) $;
	Move (V_TEMP 0x358500) (BinOp OP_RSHIFT (Var R_YMM5) (Word 143 256)) $;
	Move (V_TEMP 0x358600) (Extract 7 0 (Var (V_TEMP 0x358500))) $;
	Move (V_TEMP 0x358700) (BinOp OP_AND (Var (V_TEMP 0x358600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358700))) $;
	Move (V_TEMP 0x358a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x358900)) (Word 0x11 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358800)) (Var (V_TEMP 0x358a00))) $;
	Move (V_TEMP 0x358e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffbffff 32)) $;
	Move (V_TEMP 0x358b00) (BinOp OP_RSHIFT (Var R_YMM5) (Word 151 256)) $;
	Move (V_TEMP 0x358c00) (Extract 7 0 (Var (V_TEMP 0x358b00))) $;
	Move (V_TEMP 0x358d00) (BinOp OP_AND (Var (V_TEMP 0x358c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358d00))) $;
	Move (V_TEMP 0x359000) (BinOp OP_LSHIFT (Var (V_TEMP 0x358f00)) (Word 0x12 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358e00)) (Var (V_TEMP 0x359000))) $;
	Move (V_TEMP 0x359400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfff7ffff 32)) $;
	Move (V_TEMP 0x359100) (BinOp OP_RSHIFT (Var R_YMM5) (Word 159 256)) $;
	Move (V_TEMP 0x359200) (Extract 7 0 (Var (V_TEMP 0x359100))) $;
	Move (V_TEMP 0x359300) (BinOp OP_AND (Var (V_TEMP 0x359200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x359500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359300))) $;
	Move (V_TEMP 0x359600) (BinOp OP_LSHIFT (Var (V_TEMP 0x359500)) (Word 0x13 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x359400)) (Var (V_TEMP 0x359600))) $;
	Move (V_TEMP 0x359a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffefffff 32)) $;
	Move (V_TEMP 0x359700) (BinOp OP_RSHIFT (Var R_YMM5) (Word 167 256)) $;
	Move (V_TEMP 0x359800) (Extract 7 0 (Var (V_TEMP 0x359700))) $;
	Move (V_TEMP 0x359900) (BinOp OP_AND (Var (V_TEMP 0x359800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x359b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359900))) $;
	Move (V_TEMP 0x359c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x359b00)) (Word 0x14 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x359a00)) (Var (V_TEMP 0x359c00))) $;
	Move (V_TEMP 0x35a000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffdfffff 32)) $;
	Move (V_TEMP 0x359d00) (BinOp OP_RSHIFT (Var R_YMM5) (Word 175 256)) $;
	Move (V_TEMP 0x359e00) (Extract 7 0 (Var (V_TEMP 0x359d00))) $;
	Move (V_TEMP 0x359f00) (BinOp OP_AND (Var (V_TEMP 0x359e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35a100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359f00))) $;
	Move (V_TEMP 0x35a200) (BinOp OP_LSHIFT (Var (V_TEMP 0x35a100)) (Word 0x15 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35a000)) (Var (V_TEMP 0x35a200))) $;
	Move (V_TEMP 0x35a600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffbfffff 32)) $;
	Move (V_TEMP 0x35a300) (BinOp OP_RSHIFT (Var R_YMM5) (Word 183 256)) $;
	Move (V_TEMP 0x35a400) (Extract 7 0 (Var (V_TEMP 0x35a300))) $;
	Move (V_TEMP 0x35a500) (BinOp OP_AND (Var (V_TEMP 0x35a400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35a700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35a500))) $;
	Move (V_TEMP 0x35a800) (BinOp OP_LSHIFT (Var (V_TEMP 0x35a700)) (Word 0x16 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35a600)) (Var (V_TEMP 0x35a800))) $;
	Move (V_TEMP 0x35ac00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xff7fffff 32)) $;
	Move (V_TEMP 0x35a900) (BinOp OP_RSHIFT (Var R_YMM5) (Word 191 256)) $;
	Move (V_TEMP 0x35aa00) (Extract 7 0 (Var (V_TEMP 0x35a900))) $;
	Move (V_TEMP 0x35ab00) (BinOp OP_AND (Var (V_TEMP 0x35aa00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35ad00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35ab00))) $;
	Move (V_TEMP 0x35ae00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35ad00)) (Word 0x17 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35ac00)) (Var (V_TEMP 0x35ae00))) $;
	Move (V_TEMP 0x35b200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfeffffff 32)) $;
	Move (V_TEMP 0x35af00) (BinOp OP_RSHIFT (Var R_YMM5) (Word 199 256)) $;
	Move (V_TEMP 0x35b000) (Extract 7 0 (Var (V_TEMP 0x35af00))) $;
	Move (V_TEMP 0x35b100) (BinOp OP_AND (Var (V_TEMP 0x35b000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35b300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35b100))) $;
	Move (V_TEMP 0x35b400) (BinOp OP_LSHIFT (Var (V_TEMP 0x35b300)) (Word 0x18 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35b200)) (Var (V_TEMP 0x35b400))) $;
	Move (V_TEMP 0x35b800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfdffffff 32)) $;
	Move (V_TEMP 0x35b500) (BinOp OP_RSHIFT (Var R_YMM5) (Word 207 256)) $;
	Move (V_TEMP 0x35b600) (Extract 7 0 (Var (V_TEMP 0x35b500))) $;
	Move (V_TEMP 0x35b700) (BinOp OP_AND (Var (V_TEMP 0x35b600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35b900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35b700))) $;
	Move (V_TEMP 0x35ba00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35b900)) (Word 0x19 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35b800)) (Var (V_TEMP 0x35ba00))) $;
	Move (V_TEMP 0x35be00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfbffffff 32)) $;
	Move (V_TEMP 0x35bb00) (BinOp OP_RSHIFT (Var R_YMM5) (Word 215 256)) $;
	Move (V_TEMP 0x35bc00) (Extract 7 0 (Var (V_TEMP 0x35bb00))) $;
	Move (V_TEMP 0x35bd00) (BinOp OP_AND (Var (V_TEMP 0x35bc00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35bf00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35bd00))) $;
	Move (V_TEMP 0x35c000) (BinOp OP_LSHIFT (Var (V_TEMP 0x35bf00)) (Word 0x1a 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35be00)) (Var (V_TEMP 0x35c000))) $;
	Move (V_TEMP 0x35c400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xf7ffffff 32)) $;
	Move (V_TEMP 0x35c100) (BinOp OP_RSHIFT (Var R_YMM5) (Word 223 256)) $;
	Move (V_TEMP 0x35c200) (Extract 7 0 (Var (V_TEMP 0x35c100))) $;
	Move (V_TEMP 0x35c300) (BinOp OP_AND (Var (V_TEMP 0x35c200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35c500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35c300))) $;
	Move (V_TEMP 0x35c600) (BinOp OP_LSHIFT (Var (V_TEMP 0x35c500)) (Word 0x1b 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35c400)) (Var (V_TEMP 0x35c600))) $;
	Move (V_TEMP 0x35ca00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xefffffff 32)) $;
	Move (V_TEMP 0x35c700) (BinOp OP_RSHIFT (Var R_YMM5) (Word 231 256)) $;
	Move (V_TEMP 0x35c800) (Extract 7 0 (Var (V_TEMP 0x35c700))) $;
	Move (V_TEMP 0x35c900) (BinOp OP_AND (Var (V_TEMP 0x35c800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35cb00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35c900))) $;
	Move (V_TEMP 0x35cc00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35cb00)) (Word 0x1c 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35ca00)) (Var (V_TEMP 0x35cc00))) $;
	Move (V_TEMP 0x35d000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xdfffffff 32)) $;
	Move (V_TEMP 0x35cd00) (BinOp OP_RSHIFT (Var R_YMM5) (Word 239 256)) $;
	Move (V_TEMP 0x35ce00) (Extract 7 0 (Var (V_TEMP 0x35cd00))) $;
	Move (V_TEMP 0x35cf00) (BinOp OP_AND (Var (V_TEMP 0x35ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35d100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35cf00))) $;
	Move (V_TEMP 0x35d200) (BinOp OP_LSHIFT (Var (V_TEMP 0x35d100)) (Word 0x1d 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35d000)) (Var (V_TEMP 0x35d200))) $;
	Move (V_TEMP 0x35d600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xbfffffff 32)) $;
	Move (V_TEMP 0x35d300) (BinOp OP_RSHIFT (Var R_YMM5) (Word 247 256)) $;
	Move (V_TEMP 0x35d400) (Extract 7 0 (Var (V_TEMP 0x35d300))) $;
	Move (V_TEMP 0x35d500) (BinOp OP_AND (Var (V_TEMP 0x35d400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35d700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35d500))) $;
	Move (V_TEMP 0x35d800) (BinOp OP_LSHIFT (Var (V_TEMP 0x35d700)) (Word 0x1e 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35d600)) (Var (V_TEMP 0x35d800))) $;
	Move (V_TEMP 0x35dc00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0x7fffffff 32)) $;
	Move (V_TEMP 0x35d900) (BinOp OP_RSHIFT (Var R_YMM5) (Word 255 256)) $;
	Move (V_TEMP 0x35da00) (Extract 7 0 (Var (V_TEMP 0x35d900))) $;
	Move (V_TEMP 0x35db00) (BinOp OP_AND (Var (V_TEMP 0x35da00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35dd00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35db00))) $;
	Move (V_TEMP 0x35de00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35dd00)) (Word 0x1f 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35dc00)) (Var (V_TEMP 0x35de00))) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029f4e0: SUB RDI,-0x80 *)
(*    2749664: SUB RDI,-0x80 *)
| 0x29f4e0 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDI) (Word 0xffffffffffffff80 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDI) (Word 0xffffffffffffff80 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDI) (Word 0xffffffffffffff80 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xffffffffffffff80 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_MINUS (Var R_RDI) (Word 0xffffffffffffff80 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f4e4: TEST ECX,ECX *)
(*    2749668: TEST ECX,ECX *)
| 0x29f4e4 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5b00) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Extract 31 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5b00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f4e6: JZ 0x0029f4c0 *)
(*    2749670: JZ 0x0029f4c0 *)
| 0x29f4e6 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x29f4c0 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029f4e8: VPCMPEQB YMM1,YMM0,YMM1 *)
(*    2749672: VPCMPEQB YMM1,YMM0,YMM1 *)
| 0x29f4e8 => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM0)) (Extract 255 248 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM0)) (Extract 247 240 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM0)) (Extract 239 232 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM0)) (Extract 231 224 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM0)) (Extract 223 216 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM0)) (Extract 215 208 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM0)) (Extract 207 200 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM0)) (Extract 199 192 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM0)) (Extract 191 184 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM0)) (Extract 183 176 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM0)) (Extract 175 168 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM0)) (Extract 167 160 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM0)) (Extract 159 152 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM0)) (Extract 151 144 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM0)) (Extract 143 136 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM0)) (Extract 135 128 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var R_YMM1)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var R_YMM1)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029f4ec: VPMOVMSKB EAX,YMM1 *)
(*    2749676: VPMOVMSKB EAX,YMM1 *)
| 0x29f4ec => Some (4,
	Move (V_TEMP 0x351f00) (Word 0x0 32) $;
	Move (V_TEMP 0x352300) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffe 32)) $;
	Move (V_TEMP 0x352000) (BinOp OP_RSHIFT (Var R_YMM1) (Word 7 256)) $;
	Move (V_TEMP 0x352100) (Extract 7 0 (Var (V_TEMP 0x352000))) $;
	Move (V_TEMP 0x352200) (BinOp OP_AND (Var (V_TEMP 0x352100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352200))) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352300)) (Var (V_TEMP 0x352400))) $;
	Move (V_TEMP 0x352800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffd 32)) $;
	Move (V_TEMP 0x352500) (BinOp OP_RSHIFT (Var R_YMM1) (Word 15 256)) $;
	Move (V_TEMP 0x352600) (Extract 7 0 (Var (V_TEMP 0x352500))) $;
	Move (V_TEMP 0x352700) (BinOp OP_AND (Var (V_TEMP 0x352600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352700))) $;
	Move (V_TEMP 0x352a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x352900)) (Word 0x1 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352800)) (Var (V_TEMP 0x352a00))) $;
	Move (V_TEMP 0x352e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffb 32)) $;
	Move (V_TEMP 0x352b00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 23 256)) $;
	Move (V_TEMP 0x352c00) (Extract 7 0 (Var (V_TEMP 0x352b00))) $;
	Move (V_TEMP 0x352d00) (BinOp OP_AND (Var (V_TEMP 0x352c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352d00))) $;
	Move (V_TEMP 0x353000) (BinOp OP_LSHIFT (Var (V_TEMP 0x352f00)) (Word 0x2 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352e00)) (Var (V_TEMP 0x353000))) $;
	Move (V_TEMP 0x353400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffff7 32)) $;
	Move (V_TEMP 0x353100) (BinOp OP_RSHIFT (Var R_YMM1) (Word 31 256)) $;
	Move (V_TEMP 0x353200) (Extract 7 0 (Var (V_TEMP 0x353100))) $;
	Move (V_TEMP 0x353300) (BinOp OP_AND (Var (V_TEMP 0x353200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x353500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353300))) $;
	Move (V_TEMP 0x353600) (BinOp OP_LSHIFT (Var (V_TEMP 0x353500)) (Word 0x3 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x353400)) (Var (V_TEMP 0x353600))) $;
	Move (V_TEMP 0x353a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffef 32)) $;
	Move (V_TEMP 0x353700) (BinOp OP_RSHIFT (Var R_YMM1) (Word 39 256)) $;
	Move (V_TEMP 0x353800) (Extract 7 0 (Var (V_TEMP 0x353700))) $;
	Move (V_TEMP 0x353900) (BinOp OP_AND (Var (V_TEMP 0x353800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x353b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353900))) $;
	Move (V_TEMP 0x353c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x353b00)) (Word 0x4 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x353a00)) (Var (V_TEMP 0x353c00))) $;
	Move (V_TEMP 0x354000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffdf 32)) $;
	Move (V_TEMP 0x353d00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 47 256)) $;
	Move (V_TEMP 0x353e00) (Extract 7 0 (Var (V_TEMP 0x353d00))) $;
	Move (V_TEMP 0x353f00) (BinOp OP_AND (Var (V_TEMP 0x353e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353f00))) $;
	Move (V_TEMP 0x354200) (BinOp OP_LSHIFT (Var (V_TEMP 0x354100)) (Word 0x5 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354000)) (Var (V_TEMP 0x354200))) $;
	Move (V_TEMP 0x354600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffbf 32)) $;
	Move (V_TEMP 0x354300) (BinOp OP_RSHIFT (Var R_YMM1) (Word 55 256)) $;
	Move (V_TEMP 0x354400) (Extract 7 0 (Var (V_TEMP 0x354300))) $;
	Move (V_TEMP 0x354500) (BinOp OP_AND (Var (V_TEMP 0x354400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x354500))) $;
	Move (V_TEMP 0x354800) (BinOp OP_LSHIFT (Var (V_TEMP 0x354700)) (Word 0x6 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354600)) (Var (V_TEMP 0x354800))) $;
	Move (V_TEMP 0x354c00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffff7f 32)) $;
	Move (V_TEMP 0x354900) (BinOp OP_RSHIFT (Var R_YMM1) (Word 63 256)) $;
	Move (V_TEMP 0x354a00) (Extract 7 0 (Var (V_TEMP 0x354900))) $;
	Move (V_TEMP 0x354b00) (BinOp OP_AND (Var (V_TEMP 0x354a00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354d00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x354b00))) $;
	Move (V_TEMP 0x354e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x354d00)) (Word 0x7 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354c00)) (Var (V_TEMP 0x354e00))) $;
	Move (V_TEMP 0x355200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffeff 32)) $;
	Move (V_TEMP 0x354f00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 71 256)) $;
	Move (V_TEMP 0x355000) (Extract 7 0 (Var (V_TEMP 0x354f00))) $;
	Move (V_TEMP 0x355100) (BinOp OP_AND (Var (V_TEMP 0x355000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355100))) $;
	Move (V_TEMP 0x355400) (BinOp OP_LSHIFT (Var (V_TEMP 0x355300)) (Word 0x8 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355200)) (Var (V_TEMP 0x355400))) $;
	Move (V_TEMP 0x355800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffdff 32)) $;
	Move (V_TEMP 0x355500) (BinOp OP_RSHIFT (Var R_YMM1) (Word 79 256)) $;
	Move (V_TEMP 0x355600) (Extract 7 0 (Var (V_TEMP 0x355500))) $;
	Move (V_TEMP 0x355700) (BinOp OP_AND (Var (V_TEMP 0x355600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355700))) $;
	Move (V_TEMP 0x355a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x355900)) (Word 0x9 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355800)) (Var (V_TEMP 0x355a00))) $;
	Move (V_TEMP 0x355e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffbff 32)) $;
	Move (V_TEMP 0x355b00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 87 256)) $;
	Move (V_TEMP 0x355c00) (Extract 7 0 (Var (V_TEMP 0x355b00))) $;
	Move (V_TEMP 0x355d00) (BinOp OP_AND (Var (V_TEMP 0x355c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355d00))) $;
	Move (V_TEMP 0x356000) (BinOp OP_LSHIFT (Var (V_TEMP 0x355f00)) (Word 0xa 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355e00)) (Var (V_TEMP 0x356000))) $;
	Move (V_TEMP 0x356400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffff7ff 32)) $;
	Move (V_TEMP 0x356100) (BinOp OP_RSHIFT (Var R_YMM1) (Word 95 256)) $;
	Move (V_TEMP 0x356200) (Extract 7 0 (Var (V_TEMP 0x356100))) $;
	Move (V_TEMP 0x356300) (BinOp OP_AND (Var (V_TEMP 0x356200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x356500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356300))) $;
	Move (V_TEMP 0x356600) (BinOp OP_LSHIFT (Var (V_TEMP 0x356500)) (Word 0xb 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x356400)) (Var (V_TEMP 0x356600))) $;
	Move (V_TEMP 0x356a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffefff 32)) $;
	Move (V_TEMP 0x356700) (BinOp OP_RSHIFT (Var R_YMM1) (Word 103 256)) $;
	Move (V_TEMP 0x356800) (Extract 7 0 (Var (V_TEMP 0x356700))) $;
	Move (V_TEMP 0x356900) (BinOp OP_AND (Var (V_TEMP 0x356800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x356b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356900))) $;
	Move (V_TEMP 0x356c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x356b00)) (Word 0xc 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x356a00)) (Var (V_TEMP 0x356c00))) $;
	Move (V_TEMP 0x357000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffdfff 32)) $;
	Move (V_TEMP 0x356d00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 111 256)) $;
	Move (V_TEMP 0x356e00) (Extract 7 0 (Var (V_TEMP 0x356d00))) $;
	Move (V_TEMP 0x356f00) (BinOp OP_AND (Var (V_TEMP 0x356e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356f00))) $;
	Move (V_TEMP 0x357200) (BinOp OP_LSHIFT (Var (V_TEMP 0x357100)) (Word 0xd 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357000)) (Var (V_TEMP 0x357200))) $;
	Move (V_TEMP 0x357600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffbfff 32)) $;
	Move (V_TEMP 0x357300) (BinOp OP_RSHIFT (Var R_YMM1) (Word 119 256)) $;
	Move (V_TEMP 0x357400) (Extract 7 0 (Var (V_TEMP 0x357300))) $;
	Move (V_TEMP 0x357500) (BinOp OP_AND (Var (V_TEMP 0x357400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x357500))) $;
	Move (V_TEMP 0x357800) (BinOp OP_LSHIFT (Var (V_TEMP 0x357700)) (Word 0xe 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357600)) (Var (V_TEMP 0x357800))) $;
	Move (V_TEMP 0x357c00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffff7fff 32)) $;
	Move (V_TEMP 0x357900) (BinOp OP_RSHIFT (Var R_YMM1) (Word 127 256)) $;
	Move (V_TEMP 0x357a00) (Extract 7 0 (Var (V_TEMP 0x357900))) $;
	Move (V_TEMP 0x357b00) (BinOp OP_AND (Var (V_TEMP 0x357a00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357d00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x357b00))) $;
	Move (V_TEMP 0x357e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x357d00)) (Word 0xf 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357c00)) (Var (V_TEMP 0x357e00))) $;
	Move (V_TEMP 0x358200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffeffff 32)) $;
	Move (V_TEMP 0x357f00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 135 256)) $;
	Move (V_TEMP 0x358000) (Extract 7 0 (Var (V_TEMP 0x357f00))) $;
	Move (V_TEMP 0x358100) (BinOp OP_AND (Var (V_TEMP 0x358000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358100))) $;
	Move (V_TEMP 0x358400) (BinOp OP_LSHIFT (Var (V_TEMP 0x358300)) (Word 0x10 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358200)) (Var (V_TEMP 0x358400))) $;
	Move (V_TEMP 0x358800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffdffff 32)) $;
	Move (V_TEMP 0x358500) (BinOp OP_RSHIFT (Var R_YMM1) (Word 143 256)) $;
	Move (V_TEMP 0x358600) (Extract 7 0 (Var (V_TEMP 0x358500))) $;
	Move (V_TEMP 0x358700) (BinOp OP_AND (Var (V_TEMP 0x358600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358700))) $;
	Move (V_TEMP 0x358a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x358900)) (Word 0x11 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358800)) (Var (V_TEMP 0x358a00))) $;
	Move (V_TEMP 0x358e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffbffff 32)) $;
	Move (V_TEMP 0x358b00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 151 256)) $;
	Move (V_TEMP 0x358c00) (Extract 7 0 (Var (V_TEMP 0x358b00))) $;
	Move (V_TEMP 0x358d00) (BinOp OP_AND (Var (V_TEMP 0x358c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358d00))) $;
	Move (V_TEMP 0x359000) (BinOp OP_LSHIFT (Var (V_TEMP 0x358f00)) (Word 0x12 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358e00)) (Var (V_TEMP 0x359000))) $;
	Move (V_TEMP 0x359400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfff7ffff 32)) $;
	Move (V_TEMP 0x359100) (BinOp OP_RSHIFT (Var R_YMM1) (Word 159 256)) $;
	Move (V_TEMP 0x359200) (Extract 7 0 (Var (V_TEMP 0x359100))) $;
	Move (V_TEMP 0x359300) (BinOp OP_AND (Var (V_TEMP 0x359200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x359500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359300))) $;
	Move (V_TEMP 0x359600) (BinOp OP_LSHIFT (Var (V_TEMP 0x359500)) (Word 0x13 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x359400)) (Var (V_TEMP 0x359600))) $;
	Move (V_TEMP 0x359a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffefffff 32)) $;
	Move (V_TEMP 0x359700) (BinOp OP_RSHIFT (Var R_YMM1) (Word 167 256)) $;
	Move (V_TEMP 0x359800) (Extract 7 0 (Var (V_TEMP 0x359700))) $;
	Move (V_TEMP 0x359900) (BinOp OP_AND (Var (V_TEMP 0x359800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x359b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359900))) $;
	Move (V_TEMP 0x359c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x359b00)) (Word 0x14 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x359a00)) (Var (V_TEMP 0x359c00))) $;
	Move (V_TEMP 0x35a000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffdfffff 32)) $;
	Move (V_TEMP 0x359d00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 175 256)) $;
	Move (V_TEMP 0x359e00) (Extract 7 0 (Var (V_TEMP 0x359d00))) $;
	Move (V_TEMP 0x359f00) (BinOp OP_AND (Var (V_TEMP 0x359e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35a100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359f00))) $;
	Move (V_TEMP 0x35a200) (BinOp OP_LSHIFT (Var (V_TEMP 0x35a100)) (Word 0x15 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35a000)) (Var (V_TEMP 0x35a200))) $;
	Move (V_TEMP 0x35a600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffbfffff 32)) $;
	Move (V_TEMP 0x35a300) (BinOp OP_RSHIFT (Var R_YMM1) (Word 183 256)) $;
	Move (V_TEMP 0x35a400) (Extract 7 0 (Var (V_TEMP 0x35a300))) $;
	Move (V_TEMP 0x35a500) (BinOp OP_AND (Var (V_TEMP 0x35a400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35a700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35a500))) $;
	Move (V_TEMP 0x35a800) (BinOp OP_LSHIFT (Var (V_TEMP 0x35a700)) (Word 0x16 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35a600)) (Var (V_TEMP 0x35a800))) $;
	Move (V_TEMP 0x35ac00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xff7fffff 32)) $;
	Move (V_TEMP 0x35a900) (BinOp OP_RSHIFT (Var R_YMM1) (Word 191 256)) $;
	Move (V_TEMP 0x35aa00) (Extract 7 0 (Var (V_TEMP 0x35a900))) $;
	Move (V_TEMP 0x35ab00) (BinOp OP_AND (Var (V_TEMP 0x35aa00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35ad00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35ab00))) $;
	Move (V_TEMP 0x35ae00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35ad00)) (Word 0x17 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35ac00)) (Var (V_TEMP 0x35ae00))) $;
	Move (V_TEMP 0x35b200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfeffffff 32)) $;
	Move (V_TEMP 0x35af00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 199 256)) $;
	Move (V_TEMP 0x35b000) (Extract 7 0 (Var (V_TEMP 0x35af00))) $;
	Move (V_TEMP 0x35b100) (BinOp OP_AND (Var (V_TEMP 0x35b000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35b300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35b100))) $;
	Move (V_TEMP 0x35b400) (BinOp OP_LSHIFT (Var (V_TEMP 0x35b300)) (Word 0x18 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35b200)) (Var (V_TEMP 0x35b400))) $;
	Move (V_TEMP 0x35b800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfdffffff 32)) $;
	Move (V_TEMP 0x35b500) (BinOp OP_RSHIFT (Var R_YMM1) (Word 207 256)) $;
	Move (V_TEMP 0x35b600) (Extract 7 0 (Var (V_TEMP 0x35b500))) $;
	Move (V_TEMP 0x35b700) (BinOp OP_AND (Var (V_TEMP 0x35b600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35b900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35b700))) $;
	Move (V_TEMP 0x35ba00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35b900)) (Word 0x19 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35b800)) (Var (V_TEMP 0x35ba00))) $;
	Move (V_TEMP 0x35be00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfbffffff 32)) $;
	Move (V_TEMP 0x35bb00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 215 256)) $;
	Move (V_TEMP 0x35bc00) (Extract 7 0 (Var (V_TEMP 0x35bb00))) $;
	Move (V_TEMP 0x35bd00) (BinOp OP_AND (Var (V_TEMP 0x35bc00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35bf00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35bd00))) $;
	Move (V_TEMP 0x35c000) (BinOp OP_LSHIFT (Var (V_TEMP 0x35bf00)) (Word 0x1a 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35be00)) (Var (V_TEMP 0x35c000))) $;
	Move (V_TEMP 0x35c400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xf7ffffff 32)) $;
	Move (V_TEMP 0x35c100) (BinOp OP_RSHIFT (Var R_YMM1) (Word 223 256)) $;
	Move (V_TEMP 0x35c200) (Extract 7 0 (Var (V_TEMP 0x35c100))) $;
	Move (V_TEMP 0x35c300) (BinOp OP_AND (Var (V_TEMP 0x35c200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35c500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35c300))) $;
	Move (V_TEMP 0x35c600) (BinOp OP_LSHIFT (Var (V_TEMP 0x35c500)) (Word 0x1b 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35c400)) (Var (V_TEMP 0x35c600))) $;
	Move (V_TEMP 0x35ca00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xefffffff 32)) $;
	Move (V_TEMP 0x35c700) (BinOp OP_RSHIFT (Var R_YMM1) (Word 231 256)) $;
	Move (V_TEMP 0x35c800) (Extract 7 0 (Var (V_TEMP 0x35c700))) $;
	Move (V_TEMP 0x35c900) (BinOp OP_AND (Var (V_TEMP 0x35c800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35cb00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35c900))) $;
	Move (V_TEMP 0x35cc00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35cb00)) (Word 0x1c 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35ca00)) (Var (V_TEMP 0x35cc00))) $;
	Move (V_TEMP 0x35d000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xdfffffff 32)) $;
	Move (V_TEMP 0x35cd00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 239 256)) $;
	Move (V_TEMP 0x35ce00) (Extract 7 0 (Var (V_TEMP 0x35cd00))) $;
	Move (V_TEMP 0x35cf00) (BinOp OP_AND (Var (V_TEMP 0x35ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35d100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35cf00))) $;
	Move (V_TEMP 0x35d200) (BinOp OP_LSHIFT (Var (V_TEMP 0x35d100)) (Word 0x1d 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35d000)) (Var (V_TEMP 0x35d200))) $;
	Move (V_TEMP 0x35d600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xbfffffff 32)) $;
	Move (V_TEMP 0x35d300) (BinOp OP_RSHIFT (Var R_YMM1) (Word 247 256)) $;
	Move (V_TEMP 0x35d400) (Extract 7 0 (Var (V_TEMP 0x35d300))) $;
	Move (V_TEMP 0x35d500) (BinOp OP_AND (Var (V_TEMP 0x35d400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35d700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35d500))) $;
	Move (V_TEMP 0x35d800) (BinOp OP_LSHIFT (Var (V_TEMP 0x35d700)) (Word 0x1e 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35d600)) (Var (V_TEMP 0x35d800))) $;
	Move (V_TEMP 0x35dc00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0x7fffffff 32)) $;
	Move (V_TEMP 0x35d900) (BinOp OP_RSHIFT (Var R_YMM1) (Word 255 256)) $;
	Move (V_TEMP 0x35da00) (Extract 7 0 (Var (V_TEMP 0x35d900))) $;
	Move (V_TEMP 0x35db00) (BinOp OP_AND (Var (V_TEMP 0x35da00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35dd00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35db00))) $;
	Move (V_TEMP 0x35de00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35dd00)) (Word 0x1f 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35dc00)) (Var (V_TEMP 0x35de00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029f4f0: SUB RDI,RDX *)
(*    2749680: SUB RDI,RDX *)
| 0x29f4f0 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDI) (Var R_RDX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDI) (Var R_RDX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDI) (Var R_RDX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_MINUS (Var R_RDI) (Var R_RDX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f4f3: TEST EAX,EAX *)
(*    2749683: TEST EAX,EAX *)
| 0x29f4f3 => Some (2,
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

(* 0x0029f4f5: JNZ 0x0029f530 *)
(*    2749685: JNZ 0x0029f530 *)
| 0x29f4f5 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29f530 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029f4f7: VPCMPEQB YMM2,YMM0,YMM2 *)
(*    2749687: VPCMPEQB YMM2,YMM0,YMM2 *)
| 0x29f4f7 => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM0)) (Extract 255 248 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM0)) (Extract 247 240 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM0)) (Extract 239 232 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM0)) (Extract 231 224 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM0)) (Extract 223 216 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM0)) (Extract 215 208 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM0)) (Extract 207 200 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM0)) (Extract 199 192 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM0)) (Extract 191 184 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM0)) (Extract 183 176 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM0)) (Extract 175 168 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM0)) (Extract 167 160 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM0)) (Extract 159 152 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM0)) (Extract 151 144 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM0)) (Extract 143 136 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM0)) (Extract 135 128 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var R_YMM2)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var R_YMM2)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029f4fb: VPMOVMSKB EAX,YMM2 *)
(*    2749691: VPMOVMSKB EAX,YMM2 *)
| 0x29f4fb => Some (4,
	Move (V_TEMP 0x351f00) (Word 0x0 32) $;
	Move (V_TEMP 0x352300) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffe 32)) $;
	Move (V_TEMP 0x352000) (BinOp OP_RSHIFT (Var R_YMM2) (Word 7 256)) $;
	Move (V_TEMP 0x352100) (Extract 7 0 (Var (V_TEMP 0x352000))) $;
	Move (V_TEMP 0x352200) (BinOp OP_AND (Var (V_TEMP 0x352100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352200))) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352300)) (Var (V_TEMP 0x352400))) $;
	Move (V_TEMP 0x352800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffd 32)) $;
	Move (V_TEMP 0x352500) (BinOp OP_RSHIFT (Var R_YMM2) (Word 15 256)) $;
	Move (V_TEMP 0x352600) (Extract 7 0 (Var (V_TEMP 0x352500))) $;
	Move (V_TEMP 0x352700) (BinOp OP_AND (Var (V_TEMP 0x352600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352700))) $;
	Move (V_TEMP 0x352a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x352900)) (Word 0x1 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352800)) (Var (V_TEMP 0x352a00))) $;
	Move (V_TEMP 0x352e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffb 32)) $;
	Move (V_TEMP 0x352b00) (BinOp OP_RSHIFT (Var R_YMM2) (Word 23 256)) $;
	Move (V_TEMP 0x352c00) (Extract 7 0 (Var (V_TEMP 0x352b00))) $;
	Move (V_TEMP 0x352d00) (BinOp OP_AND (Var (V_TEMP 0x352c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352d00))) $;
	Move (V_TEMP 0x353000) (BinOp OP_LSHIFT (Var (V_TEMP 0x352f00)) (Word 0x2 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352e00)) (Var (V_TEMP 0x353000))) $;
	Move (V_TEMP 0x353400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffff7 32)) $;
	Move (V_TEMP 0x353100) (BinOp OP_RSHIFT (Var R_YMM2) (Word 31 256)) $;
	Move (V_TEMP 0x353200) (Extract 7 0 (Var (V_TEMP 0x353100))) $;
	Move (V_TEMP 0x353300) (BinOp OP_AND (Var (V_TEMP 0x353200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x353500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353300))) $;
	Move (V_TEMP 0x353600) (BinOp OP_LSHIFT (Var (V_TEMP 0x353500)) (Word 0x3 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x353400)) (Var (V_TEMP 0x353600))) $;
	Move (V_TEMP 0x353a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffef 32)) $;
	Move (V_TEMP 0x353700) (BinOp OP_RSHIFT (Var R_YMM2) (Word 39 256)) $;
	Move (V_TEMP 0x353800) (Extract 7 0 (Var (V_TEMP 0x353700))) $;
	Move (V_TEMP 0x353900) (BinOp OP_AND (Var (V_TEMP 0x353800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x353b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353900))) $;
	Move (V_TEMP 0x353c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x353b00)) (Word 0x4 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x353a00)) (Var (V_TEMP 0x353c00))) $;
	Move (V_TEMP 0x354000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffdf 32)) $;
	Move (V_TEMP 0x353d00) (BinOp OP_RSHIFT (Var R_YMM2) (Word 47 256)) $;
	Move (V_TEMP 0x353e00) (Extract 7 0 (Var (V_TEMP 0x353d00))) $;
	Move (V_TEMP 0x353f00) (BinOp OP_AND (Var (V_TEMP 0x353e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353f00))) $;
	Move (V_TEMP 0x354200) (BinOp OP_LSHIFT (Var (V_TEMP 0x354100)) (Word 0x5 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354000)) (Var (V_TEMP 0x354200))) $;
	Move (V_TEMP 0x354600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffbf 32)) $;
	Move (V_TEMP 0x354300) (BinOp OP_RSHIFT (Var R_YMM2) (Word 55 256)) $;
	Move (V_TEMP 0x354400) (Extract 7 0 (Var (V_TEMP 0x354300))) $;
	Move (V_TEMP 0x354500) (BinOp OP_AND (Var (V_TEMP 0x354400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x354500))) $;
	Move (V_TEMP 0x354800) (BinOp OP_LSHIFT (Var (V_TEMP 0x354700)) (Word 0x6 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354600)) (Var (V_TEMP 0x354800))) $;
	Move (V_TEMP 0x354c00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffff7f 32)) $;
	Move (V_TEMP 0x354900) (BinOp OP_RSHIFT (Var R_YMM2) (Word 63 256)) $;
	Move (V_TEMP 0x354a00) (Extract 7 0 (Var (V_TEMP 0x354900))) $;
	Move (V_TEMP 0x354b00) (BinOp OP_AND (Var (V_TEMP 0x354a00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354d00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x354b00))) $;
	Move (V_TEMP 0x354e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x354d00)) (Word 0x7 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354c00)) (Var (V_TEMP 0x354e00))) $;
	Move (V_TEMP 0x355200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffeff 32)) $;
	Move (V_TEMP 0x354f00) (BinOp OP_RSHIFT (Var R_YMM2) (Word 71 256)) $;
	Move (V_TEMP 0x355000) (Extract 7 0 (Var (V_TEMP 0x354f00))) $;
	Move (V_TEMP 0x355100) (BinOp OP_AND (Var (V_TEMP 0x355000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355100))) $;
	Move (V_TEMP 0x355400) (BinOp OP_LSHIFT (Var (V_TEMP 0x355300)) (Word 0x8 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355200)) (Var (V_TEMP 0x355400))) $;
	Move (V_TEMP 0x355800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffdff 32)) $;
	Move (V_TEMP 0x355500) (BinOp OP_RSHIFT (Var R_YMM2) (Word 79 256)) $;
	Move (V_TEMP 0x355600) (Extract 7 0 (Var (V_TEMP 0x355500))) $;
	Move (V_TEMP 0x355700) (BinOp OP_AND (Var (V_TEMP 0x355600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355700))) $;
	Move (V_TEMP 0x355a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x355900)) (Word 0x9 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355800)) (Var (V_TEMP 0x355a00))) $;
	Move (V_TEMP 0x355e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffbff 32)) $;
	Move (V_TEMP 0x355b00) (BinOp OP_RSHIFT (Var R_YMM2) (Word 87 256)) $;
	Move (V_TEMP 0x355c00) (Extract 7 0 (Var (V_TEMP 0x355b00))) $;
	Move (V_TEMP 0x355d00) (BinOp OP_AND (Var (V_TEMP 0x355c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355d00))) $;
	Move (V_TEMP 0x356000) (BinOp OP_LSHIFT (Var (V_TEMP 0x355f00)) (Word 0xa 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355e00)) (Var (V_TEMP 0x356000))) $;
	Move (V_TEMP 0x356400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffff7ff 32)) $;
	Move (V_TEMP 0x356100) (BinOp OP_RSHIFT (Var R_YMM2) (Word 95 256)) $;
	Move (V_TEMP 0x356200) (Extract 7 0 (Var (V_TEMP 0x356100))) $;
	Move (V_TEMP 0x356300) (BinOp OP_AND (Var (V_TEMP 0x356200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x356500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356300))) $;
	Move (V_TEMP 0x356600) (BinOp OP_LSHIFT (Var (V_TEMP 0x356500)) (Word 0xb 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x356400)) (Var (V_TEMP 0x356600))) $;
	Move (V_TEMP 0x356a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffefff 32)) $;
	Move (V_TEMP 0x356700) (BinOp OP_RSHIFT (Var R_YMM2) (Word 103 256)) $;
	Move (V_TEMP 0x356800) (Extract 7 0 (Var (V_TEMP 0x356700))) $;
	Move (V_TEMP 0x356900) (BinOp OP_AND (Var (V_TEMP 0x356800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x356b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356900))) $;
	Move (V_TEMP 0x356c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x356b00)) (Word 0xc 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x356a00)) (Var (V_TEMP 0x356c00))) $;
	Move (V_TEMP 0x357000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffdfff 32)) $;
	Move (V_TEMP 0x356d00) (BinOp OP_RSHIFT (Var R_YMM2) (Word 111 256)) $;
	Move (V_TEMP 0x356e00) (Extract 7 0 (Var (V_TEMP 0x356d00))) $;
	Move (V_TEMP 0x356f00) (BinOp OP_AND (Var (V_TEMP 0x356e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356f00))) $;
	Move (V_TEMP 0x357200) (BinOp OP_LSHIFT (Var (V_TEMP 0x357100)) (Word 0xd 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357000)) (Var (V_TEMP 0x357200))) $;
	Move (V_TEMP 0x357600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffbfff 32)) $;
	Move (V_TEMP 0x357300) (BinOp OP_RSHIFT (Var R_YMM2) (Word 119 256)) $;
	Move (V_TEMP 0x357400) (Extract 7 0 (Var (V_TEMP 0x357300))) $;
	Move (V_TEMP 0x357500) (BinOp OP_AND (Var (V_TEMP 0x357400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x357500))) $;
	Move (V_TEMP 0x357800) (BinOp OP_LSHIFT (Var (V_TEMP 0x357700)) (Word 0xe 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357600)) (Var (V_TEMP 0x357800))) $;
	Move (V_TEMP 0x357c00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffff7fff 32)) $;
	Move (V_TEMP 0x357900) (BinOp OP_RSHIFT (Var R_YMM2) (Word 127 256)) $;
	Move (V_TEMP 0x357a00) (Extract 7 0 (Var (V_TEMP 0x357900))) $;
	Move (V_TEMP 0x357b00) (BinOp OP_AND (Var (V_TEMP 0x357a00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357d00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x357b00))) $;
	Move (V_TEMP 0x357e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x357d00)) (Word 0xf 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357c00)) (Var (V_TEMP 0x357e00))) $;
	Move (V_TEMP 0x358200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffeffff 32)) $;
	Move (V_TEMP 0x357f00) (BinOp OP_RSHIFT (Var R_YMM2) (Word 135 256)) $;
	Move (V_TEMP 0x358000) (Extract 7 0 (Var (V_TEMP 0x357f00))) $;
	Move (V_TEMP 0x358100) (BinOp OP_AND (Var (V_TEMP 0x358000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358100))) $;
	Move (V_TEMP 0x358400) (BinOp OP_LSHIFT (Var (V_TEMP 0x358300)) (Word 0x10 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358200)) (Var (V_TEMP 0x358400))) $;
	Move (V_TEMP 0x358800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffdffff 32)) $;
	Move (V_TEMP 0x358500) (BinOp OP_RSHIFT (Var R_YMM2) (Word 143 256)) $;
	Move (V_TEMP 0x358600) (Extract 7 0 (Var (V_TEMP 0x358500))) $;
	Move (V_TEMP 0x358700) (BinOp OP_AND (Var (V_TEMP 0x358600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358700))) $;
	Move (V_TEMP 0x358a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x358900)) (Word 0x11 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358800)) (Var (V_TEMP 0x358a00))) $;
	Move (V_TEMP 0x358e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffbffff 32)) $;
	Move (V_TEMP 0x358b00) (BinOp OP_RSHIFT (Var R_YMM2) (Word 151 256)) $;
	Move (V_TEMP 0x358c00) (Extract 7 0 (Var (V_TEMP 0x358b00))) $;
	Move (V_TEMP 0x358d00) (BinOp OP_AND (Var (V_TEMP 0x358c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358d00))) $;
	Move (V_TEMP 0x359000) (BinOp OP_LSHIFT (Var (V_TEMP 0x358f00)) (Word 0x12 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358e00)) (Var (V_TEMP 0x359000))) $;
	Move (V_TEMP 0x359400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfff7ffff 32)) $;
	Move (V_TEMP 0x359100) (BinOp OP_RSHIFT (Var R_YMM2) (Word 159 256)) $;
	Move (V_TEMP 0x359200) (Extract 7 0 (Var (V_TEMP 0x359100))) $;
	Move (V_TEMP 0x359300) (BinOp OP_AND (Var (V_TEMP 0x359200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x359500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359300))) $;
	Move (V_TEMP 0x359600) (BinOp OP_LSHIFT (Var (V_TEMP 0x359500)) (Word 0x13 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x359400)) (Var (V_TEMP 0x359600))) $;
	Move (V_TEMP 0x359a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffefffff 32)) $;
	Move (V_TEMP 0x359700) (BinOp OP_RSHIFT (Var R_YMM2) (Word 167 256)) $;
	Move (V_TEMP 0x359800) (Extract 7 0 (Var (V_TEMP 0x359700))) $;
	Move (V_TEMP 0x359900) (BinOp OP_AND (Var (V_TEMP 0x359800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x359b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359900))) $;
	Move (V_TEMP 0x359c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x359b00)) (Word 0x14 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x359a00)) (Var (V_TEMP 0x359c00))) $;
	Move (V_TEMP 0x35a000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffdfffff 32)) $;
	Move (V_TEMP 0x359d00) (BinOp OP_RSHIFT (Var R_YMM2) (Word 175 256)) $;
	Move (V_TEMP 0x359e00) (Extract 7 0 (Var (V_TEMP 0x359d00))) $;
	Move (V_TEMP 0x359f00) (BinOp OP_AND (Var (V_TEMP 0x359e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35a100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359f00))) $;
	Move (V_TEMP 0x35a200) (BinOp OP_LSHIFT (Var (V_TEMP 0x35a100)) (Word 0x15 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35a000)) (Var (V_TEMP 0x35a200))) $;
	Move (V_TEMP 0x35a600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffbfffff 32)) $;
	Move (V_TEMP 0x35a300) (BinOp OP_RSHIFT (Var R_YMM2) (Word 183 256)) $;
	Move (V_TEMP 0x35a400) (Extract 7 0 (Var (V_TEMP 0x35a300))) $;
	Move (V_TEMP 0x35a500) (BinOp OP_AND (Var (V_TEMP 0x35a400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35a700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35a500))) $;
	Move (V_TEMP 0x35a800) (BinOp OP_LSHIFT (Var (V_TEMP 0x35a700)) (Word 0x16 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35a600)) (Var (V_TEMP 0x35a800))) $;
	Move (V_TEMP 0x35ac00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xff7fffff 32)) $;
	Move (V_TEMP 0x35a900) (BinOp OP_RSHIFT (Var R_YMM2) (Word 191 256)) $;
	Move (V_TEMP 0x35aa00) (Extract 7 0 (Var (V_TEMP 0x35a900))) $;
	Move (V_TEMP 0x35ab00) (BinOp OP_AND (Var (V_TEMP 0x35aa00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35ad00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35ab00))) $;
	Move (V_TEMP 0x35ae00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35ad00)) (Word 0x17 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35ac00)) (Var (V_TEMP 0x35ae00))) $;
	Move (V_TEMP 0x35b200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfeffffff 32)) $;
	Move (V_TEMP 0x35af00) (BinOp OP_RSHIFT (Var R_YMM2) (Word 199 256)) $;
	Move (V_TEMP 0x35b000) (Extract 7 0 (Var (V_TEMP 0x35af00))) $;
	Move (V_TEMP 0x35b100) (BinOp OP_AND (Var (V_TEMP 0x35b000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35b300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35b100))) $;
	Move (V_TEMP 0x35b400) (BinOp OP_LSHIFT (Var (V_TEMP 0x35b300)) (Word 0x18 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35b200)) (Var (V_TEMP 0x35b400))) $;
	Move (V_TEMP 0x35b800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfdffffff 32)) $;
	Move (V_TEMP 0x35b500) (BinOp OP_RSHIFT (Var R_YMM2) (Word 207 256)) $;
	Move (V_TEMP 0x35b600) (Extract 7 0 (Var (V_TEMP 0x35b500))) $;
	Move (V_TEMP 0x35b700) (BinOp OP_AND (Var (V_TEMP 0x35b600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35b900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35b700))) $;
	Move (V_TEMP 0x35ba00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35b900)) (Word 0x19 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35b800)) (Var (V_TEMP 0x35ba00))) $;
	Move (V_TEMP 0x35be00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfbffffff 32)) $;
	Move (V_TEMP 0x35bb00) (BinOp OP_RSHIFT (Var R_YMM2) (Word 215 256)) $;
	Move (V_TEMP 0x35bc00) (Extract 7 0 (Var (V_TEMP 0x35bb00))) $;
	Move (V_TEMP 0x35bd00) (BinOp OP_AND (Var (V_TEMP 0x35bc00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35bf00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35bd00))) $;
	Move (V_TEMP 0x35c000) (BinOp OP_LSHIFT (Var (V_TEMP 0x35bf00)) (Word 0x1a 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35be00)) (Var (V_TEMP 0x35c000))) $;
	Move (V_TEMP 0x35c400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xf7ffffff 32)) $;
	Move (V_TEMP 0x35c100) (BinOp OP_RSHIFT (Var R_YMM2) (Word 223 256)) $;
	Move (V_TEMP 0x35c200) (Extract 7 0 (Var (V_TEMP 0x35c100))) $;
	Move (V_TEMP 0x35c300) (BinOp OP_AND (Var (V_TEMP 0x35c200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35c500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35c300))) $;
	Move (V_TEMP 0x35c600) (BinOp OP_LSHIFT (Var (V_TEMP 0x35c500)) (Word 0x1b 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35c400)) (Var (V_TEMP 0x35c600))) $;
	Move (V_TEMP 0x35ca00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xefffffff 32)) $;
	Move (V_TEMP 0x35c700) (BinOp OP_RSHIFT (Var R_YMM2) (Word 231 256)) $;
	Move (V_TEMP 0x35c800) (Extract 7 0 (Var (V_TEMP 0x35c700))) $;
	Move (V_TEMP 0x35c900) (BinOp OP_AND (Var (V_TEMP 0x35c800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35cb00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35c900))) $;
	Move (V_TEMP 0x35cc00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35cb00)) (Word 0x1c 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35ca00)) (Var (V_TEMP 0x35cc00))) $;
	Move (V_TEMP 0x35d000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xdfffffff 32)) $;
	Move (V_TEMP 0x35cd00) (BinOp OP_RSHIFT (Var R_YMM2) (Word 239 256)) $;
	Move (V_TEMP 0x35ce00) (Extract 7 0 (Var (V_TEMP 0x35cd00))) $;
	Move (V_TEMP 0x35cf00) (BinOp OP_AND (Var (V_TEMP 0x35ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35d100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35cf00))) $;
	Move (V_TEMP 0x35d200) (BinOp OP_LSHIFT (Var (V_TEMP 0x35d100)) (Word 0x1d 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35d000)) (Var (V_TEMP 0x35d200))) $;
	Move (V_TEMP 0x35d600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xbfffffff 32)) $;
	Move (V_TEMP 0x35d300) (BinOp OP_RSHIFT (Var R_YMM2) (Word 247 256)) $;
	Move (V_TEMP 0x35d400) (Extract 7 0 (Var (V_TEMP 0x35d300))) $;
	Move (V_TEMP 0x35d500) (BinOp OP_AND (Var (V_TEMP 0x35d400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35d700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35d500))) $;
	Move (V_TEMP 0x35d800) (BinOp OP_LSHIFT (Var (V_TEMP 0x35d700)) (Word 0x1e 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35d600)) (Var (V_TEMP 0x35d800))) $;
	Move (V_TEMP 0x35dc00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0x7fffffff 32)) $;
	Move (V_TEMP 0x35d900) (BinOp OP_RSHIFT (Var R_YMM2) (Word 255 256)) $;
	Move (V_TEMP 0x35da00) (Extract 7 0 (Var (V_TEMP 0x35d900))) $;
	Move (V_TEMP 0x35db00) (BinOp OP_AND (Var (V_TEMP 0x35da00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35dd00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35db00))) $;
	Move (V_TEMP 0x35de00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35dd00)) (Word 0x1f 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35dc00)) (Var (V_TEMP 0x35de00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029f4ff: TEST EAX,EAX *)
(*    2749695: TEST EAX,EAX *)
| 0x29f4ff => Some (2,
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

(* 0x0029f501: JNZ 0x0029f540 *)
(*    2749697: JNZ 0x0029f540 *)
| 0x29f501 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29f540 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029f503: VPCMPEQB YMM3,YMM0,YMM3 *)
(*    2749699: VPCMPEQB YMM3,YMM0,YMM3 *)
| 0x29f503 => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM0)) (Extract 255 248 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM0)) (Extract 247 240 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM0)) (Extract 239 232 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM0)) (Extract 231 224 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM0)) (Extract 223 216 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM0)) (Extract 215 208 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM0)) (Extract 207 200 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM0)) (Extract 199 192 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM0)) (Extract 191 184 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM0)) (Extract 183 176 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM0)) (Extract 175 168 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM0)) (Extract 167 160 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM0)) (Extract 159 152 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM0)) (Extract 151 144 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM0)) (Extract 143 136 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM0)) (Extract 135 128 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var R_YMM3)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var R_YMM3)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM3 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029f507: VPMOVMSKB EAX,YMM3 *)
(*    2749703: VPMOVMSKB EAX,YMM3 *)
| 0x29f507 => Some (4,
	Move (V_TEMP 0x351f00) (Word 0x0 32) $;
	Move (V_TEMP 0x352300) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffe 32)) $;
	Move (V_TEMP 0x352000) (BinOp OP_RSHIFT (Var R_YMM3) (Word 7 256)) $;
	Move (V_TEMP 0x352100) (Extract 7 0 (Var (V_TEMP 0x352000))) $;
	Move (V_TEMP 0x352200) (BinOp OP_AND (Var (V_TEMP 0x352100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352200))) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352300)) (Var (V_TEMP 0x352400))) $;
	Move (V_TEMP 0x352800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffd 32)) $;
	Move (V_TEMP 0x352500) (BinOp OP_RSHIFT (Var R_YMM3) (Word 15 256)) $;
	Move (V_TEMP 0x352600) (Extract 7 0 (Var (V_TEMP 0x352500))) $;
	Move (V_TEMP 0x352700) (BinOp OP_AND (Var (V_TEMP 0x352600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352700))) $;
	Move (V_TEMP 0x352a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x352900)) (Word 0x1 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352800)) (Var (V_TEMP 0x352a00))) $;
	Move (V_TEMP 0x352e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffb 32)) $;
	Move (V_TEMP 0x352b00) (BinOp OP_RSHIFT (Var R_YMM3) (Word 23 256)) $;
	Move (V_TEMP 0x352c00) (Extract 7 0 (Var (V_TEMP 0x352b00))) $;
	Move (V_TEMP 0x352d00) (BinOp OP_AND (Var (V_TEMP 0x352c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352d00))) $;
	Move (V_TEMP 0x353000) (BinOp OP_LSHIFT (Var (V_TEMP 0x352f00)) (Word 0x2 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352e00)) (Var (V_TEMP 0x353000))) $;
	Move (V_TEMP 0x353400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffff7 32)) $;
	Move (V_TEMP 0x353100) (BinOp OP_RSHIFT (Var R_YMM3) (Word 31 256)) $;
	Move (V_TEMP 0x353200) (Extract 7 0 (Var (V_TEMP 0x353100))) $;
	Move (V_TEMP 0x353300) (BinOp OP_AND (Var (V_TEMP 0x353200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x353500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353300))) $;
	Move (V_TEMP 0x353600) (BinOp OP_LSHIFT (Var (V_TEMP 0x353500)) (Word 0x3 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x353400)) (Var (V_TEMP 0x353600))) $;
	Move (V_TEMP 0x353a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffef 32)) $;
	Move (V_TEMP 0x353700) (BinOp OP_RSHIFT (Var R_YMM3) (Word 39 256)) $;
	Move (V_TEMP 0x353800) (Extract 7 0 (Var (V_TEMP 0x353700))) $;
	Move (V_TEMP 0x353900) (BinOp OP_AND (Var (V_TEMP 0x353800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x353b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353900))) $;
	Move (V_TEMP 0x353c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x353b00)) (Word 0x4 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x353a00)) (Var (V_TEMP 0x353c00))) $;
	Move (V_TEMP 0x354000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffdf 32)) $;
	Move (V_TEMP 0x353d00) (BinOp OP_RSHIFT (Var R_YMM3) (Word 47 256)) $;
	Move (V_TEMP 0x353e00) (Extract 7 0 (Var (V_TEMP 0x353d00))) $;
	Move (V_TEMP 0x353f00) (BinOp OP_AND (Var (V_TEMP 0x353e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353f00))) $;
	Move (V_TEMP 0x354200) (BinOp OP_LSHIFT (Var (V_TEMP 0x354100)) (Word 0x5 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354000)) (Var (V_TEMP 0x354200))) $;
	Move (V_TEMP 0x354600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffbf 32)) $;
	Move (V_TEMP 0x354300) (BinOp OP_RSHIFT (Var R_YMM3) (Word 55 256)) $;
	Move (V_TEMP 0x354400) (Extract 7 0 (Var (V_TEMP 0x354300))) $;
	Move (V_TEMP 0x354500) (BinOp OP_AND (Var (V_TEMP 0x354400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x354500))) $;
	Move (V_TEMP 0x354800) (BinOp OP_LSHIFT (Var (V_TEMP 0x354700)) (Word 0x6 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354600)) (Var (V_TEMP 0x354800))) $;
	Move (V_TEMP 0x354c00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffff7f 32)) $;
	Move (V_TEMP 0x354900) (BinOp OP_RSHIFT (Var R_YMM3) (Word 63 256)) $;
	Move (V_TEMP 0x354a00) (Extract 7 0 (Var (V_TEMP 0x354900))) $;
	Move (V_TEMP 0x354b00) (BinOp OP_AND (Var (V_TEMP 0x354a00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354d00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x354b00))) $;
	Move (V_TEMP 0x354e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x354d00)) (Word 0x7 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354c00)) (Var (V_TEMP 0x354e00))) $;
	Move (V_TEMP 0x355200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffeff 32)) $;
	Move (V_TEMP 0x354f00) (BinOp OP_RSHIFT (Var R_YMM3) (Word 71 256)) $;
	Move (V_TEMP 0x355000) (Extract 7 0 (Var (V_TEMP 0x354f00))) $;
	Move (V_TEMP 0x355100) (BinOp OP_AND (Var (V_TEMP 0x355000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355100))) $;
	Move (V_TEMP 0x355400) (BinOp OP_LSHIFT (Var (V_TEMP 0x355300)) (Word 0x8 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355200)) (Var (V_TEMP 0x355400))) $;
	Move (V_TEMP 0x355800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffdff 32)) $;
	Move (V_TEMP 0x355500) (BinOp OP_RSHIFT (Var R_YMM3) (Word 79 256)) $;
	Move (V_TEMP 0x355600) (Extract 7 0 (Var (V_TEMP 0x355500))) $;
	Move (V_TEMP 0x355700) (BinOp OP_AND (Var (V_TEMP 0x355600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355700))) $;
	Move (V_TEMP 0x355a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x355900)) (Word 0x9 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355800)) (Var (V_TEMP 0x355a00))) $;
	Move (V_TEMP 0x355e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffbff 32)) $;
	Move (V_TEMP 0x355b00) (BinOp OP_RSHIFT (Var R_YMM3) (Word 87 256)) $;
	Move (V_TEMP 0x355c00) (Extract 7 0 (Var (V_TEMP 0x355b00))) $;
	Move (V_TEMP 0x355d00) (BinOp OP_AND (Var (V_TEMP 0x355c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355d00))) $;
	Move (V_TEMP 0x356000) (BinOp OP_LSHIFT (Var (V_TEMP 0x355f00)) (Word 0xa 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355e00)) (Var (V_TEMP 0x356000))) $;
	Move (V_TEMP 0x356400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffff7ff 32)) $;
	Move (V_TEMP 0x356100) (BinOp OP_RSHIFT (Var R_YMM3) (Word 95 256)) $;
	Move (V_TEMP 0x356200) (Extract 7 0 (Var (V_TEMP 0x356100))) $;
	Move (V_TEMP 0x356300) (BinOp OP_AND (Var (V_TEMP 0x356200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x356500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356300))) $;
	Move (V_TEMP 0x356600) (BinOp OP_LSHIFT (Var (V_TEMP 0x356500)) (Word 0xb 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x356400)) (Var (V_TEMP 0x356600))) $;
	Move (V_TEMP 0x356a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffefff 32)) $;
	Move (V_TEMP 0x356700) (BinOp OP_RSHIFT (Var R_YMM3) (Word 103 256)) $;
	Move (V_TEMP 0x356800) (Extract 7 0 (Var (V_TEMP 0x356700))) $;
	Move (V_TEMP 0x356900) (BinOp OP_AND (Var (V_TEMP 0x356800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x356b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356900))) $;
	Move (V_TEMP 0x356c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x356b00)) (Word 0xc 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x356a00)) (Var (V_TEMP 0x356c00))) $;
	Move (V_TEMP 0x357000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffdfff 32)) $;
	Move (V_TEMP 0x356d00) (BinOp OP_RSHIFT (Var R_YMM3) (Word 111 256)) $;
	Move (V_TEMP 0x356e00) (Extract 7 0 (Var (V_TEMP 0x356d00))) $;
	Move (V_TEMP 0x356f00) (BinOp OP_AND (Var (V_TEMP 0x356e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356f00))) $;
	Move (V_TEMP 0x357200) (BinOp OP_LSHIFT (Var (V_TEMP 0x357100)) (Word 0xd 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357000)) (Var (V_TEMP 0x357200))) $;
	Move (V_TEMP 0x357600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffbfff 32)) $;
	Move (V_TEMP 0x357300) (BinOp OP_RSHIFT (Var R_YMM3) (Word 119 256)) $;
	Move (V_TEMP 0x357400) (Extract 7 0 (Var (V_TEMP 0x357300))) $;
	Move (V_TEMP 0x357500) (BinOp OP_AND (Var (V_TEMP 0x357400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x357500))) $;
	Move (V_TEMP 0x357800) (BinOp OP_LSHIFT (Var (V_TEMP 0x357700)) (Word 0xe 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357600)) (Var (V_TEMP 0x357800))) $;
	Move (V_TEMP 0x357c00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffff7fff 32)) $;
	Move (V_TEMP 0x357900) (BinOp OP_RSHIFT (Var R_YMM3) (Word 127 256)) $;
	Move (V_TEMP 0x357a00) (Extract 7 0 (Var (V_TEMP 0x357900))) $;
	Move (V_TEMP 0x357b00) (BinOp OP_AND (Var (V_TEMP 0x357a00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357d00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x357b00))) $;
	Move (V_TEMP 0x357e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x357d00)) (Word 0xf 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357c00)) (Var (V_TEMP 0x357e00))) $;
	Move (V_TEMP 0x358200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffeffff 32)) $;
	Move (V_TEMP 0x357f00) (BinOp OP_RSHIFT (Var R_YMM3) (Word 135 256)) $;
	Move (V_TEMP 0x358000) (Extract 7 0 (Var (V_TEMP 0x357f00))) $;
	Move (V_TEMP 0x358100) (BinOp OP_AND (Var (V_TEMP 0x358000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358100))) $;
	Move (V_TEMP 0x358400) (BinOp OP_LSHIFT (Var (V_TEMP 0x358300)) (Word 0x10 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358200)) (Var (V_TEMP 0x358400))) $;
	Move (V_TEMP 0x358800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffdffff 32)) $;
	Move (V_TEMP 0x358500) (BinOp OP_RSHIFT (Var R_YMM3) (Word 143 256)) $;
	Move (V_TEMP 0x358600) (Extract 7 0 (Var (V_TEMP 0x358500))) $;
	Move (V_TEMP 0x358700) (BinOp OP_AND (Var (V_TEMP 0x358600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358700))) $;
	Move (V_TEMP 0x358a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x358900)) (Word 0x11 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358800)) (Var (V_TEMP 0x358a00))) $;
	Move (V_TEMP 0x358e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffbffff 32)) $;
	Move (V_TEMP 0x358b00) (BinOp OP_RSHIFT (Var R_YMM3) (Word 151 256)) $;
	Move (V_TEMP 0x358c00) (Extract 7 0 (Var (V_TEMP 0x358b00))) $;
	Move (V_TEMP 0x358d00) (BinOp OP_AND (Var (V_TEMP 0x358c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358d00))) $;
	Move (V_TEMP 0x359000) (BinOp OP_LSHIFT (Var (V_TEMP 0x358f00)) (Word 0x12 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358e00)) (Var (V_TEMP 0x359000))) $;
	Move (V_TEMP 0x359400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfff7ffff 32)) $;
	Move (V_TEMP 0x359100) (BinOp OP_RSHIFT (Var R_YMM3) (Word 159 256)) $;
	Move (V_TEMP 0x359200) (Extract 7 0 (Var (V_TEMP 0x359100))) $;
	Move (V_TEMP 0x359300) (BinOp OP_AND (Var (V_TEMP 0x359200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x359500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359300))) $;
	Move (V_TEMP 0x359600) (BinOp OP_LSHIFT (Var (V_TEMP 0x359500)) (Word 0x13 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x359400)) (Var (V_TEMP 0x359600))) $;
	Move (V_TEMP 0x359a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffefffff 32)) $;
	Move (V_TEMP 0x359700) (BinOp OP_RSHIFT (Var R_YMM3) (Word 167 256)) $;
	Move (V_TEMP 0x359800) (Extract 7 0 (Var (V_TEMP 0x359700))) $;
	Move (V_TEMP 0x359900) (BinOp OP_AND (Var (V_TEMP 0x359800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x359b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359900))) $;
	Move (V_TEMP 0x359c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x359b00)) (Word 0x14 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x359a00)) (Var (V_TEMP 0x359c00))) $;
	Move (V_TEMP 0x35a000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffdfffff 32)) $;
	Move (V_TEMP 0x359d00) (BinOp OP_RSHIFT (Var R_YMM3) (Word 175 256)) $;
	Move (V_TEMP 0x359e00) (Extract 7 0 (Var (V_TEMP 0x359d00))) $;
	Move (V_TEMP 0x359f00) (BinOp OP_AND (Var (V_TEMP 0x359e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35a100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359f00))) $;
	Move (V_TEMP 0x35a200) (BinOp OP_LSHIFT (Var (V_TEMP 0x35a100)) (Word 0x15 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35a000)) (Var (V_TEMP 0x35a200))) $;
	Move (V_TEMP 0x35a600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffbfffff 32)) $;
	Move (V_TEMP 0x35a300) (BinOp OP_RSHIFT (Var R_YMM3) (Word 183 256)) $;
	Move (V_TEMP 0x35a400) (Extract 7 0 (Var (V_TEMP 0x35a300))) $;
	Move (V_TEMP 0x35a500) (BinOp OP_AND (Var (V_TEMP 0x35a400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35a700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35a500))) $;
	Move (V_TEMP 0x35a800) (BinOp OP_LSHIFT (Var (V_TEMP 0x35a700)) (Word 0x16 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35a600)) (Var (V_TEMP 0x35a800))) $;
	Move (V_TEMP 0x35ac00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xff7fffff 32)) $;
	Move (V_TEMP 0x35a900) (BinOp OP_RSHIFT (Var R_YMM3) (Word 191 256)) $;
	Move (V_TEMP 0x35aa00) (Extract 7 0 (Var (V_TEMP 0x35a900))) $;
	Move (V_TEMP 0x35ab00) (BinOp OP_AND (Var (V_TEMP 0x35aa00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35ad00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35ab00))) $;
	Move (V_TEMP 0x35ae00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35ad00)) (Word 0x17 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35ac00)) (Var (V_TEMP 0x35ae00))) $;
	Move (V_TEMP 0x35b200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfeffffff 32)) $;
	Move (V_TEMP 0x35af00) (BinOp OP_RSHIFT (Var R_YMM3) (Word 199 256)) $;
	Move (V_TEMP 0x35b000) (Extract 7 0 (Var (V_TEMP 0x35af00))) $;
	Move (V_TEMP 0x35b100) (BinOp OP_AND (Var (V_TEMP 0x35b000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35b300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35b100))) $;
	Move (V_TEMP 0x35b400) (BinOp OP_LSHIFT (Var (V_TEMP 0x35b300)) (Word 0x18 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35b200)) (Var (V_TEMP 0x35b400))) $;
	Move (V_TEMP 0x35b800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfdffffff 32)) $;
	Move (V_TEMP 0x35b500) (BinOp OP_RSHIFT (Var R_YMM3) (Word 207 256)) $;
	Move (V_TEMP 0x35b600) (Extract 7 0 (Var (V_TEMP 0x35b500))) $;
	Move (V_TEMP 0x35b700) (BinOp OP_AND (Var (V_TEMP 0x35b600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35b900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35b700))) $;
	Move (V_TEMP 0x35ba00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35b900)) (Word 0x19 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35b800)) (Var (V_TEMP 0x35ba00))) $;
	Move (V_TEMP 0x35be00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfbffffff 32)) $;
	Move (V_TEMP 0x35bb00) (BinOp OP_RSHIFT (Var R_YMM3) (Word 215 256)) $;
	Move (V_TEMP 0x35bc00) (Extract 7 0 (Var (V_TEMP 0x35bb00))) $;
	Move (V_TEMP 0x35bd00) (BinOp OP_AND (Var (V_TEMP 0x35bc00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35bf00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35bd00))) $;
	Move (V_TEMP 0x35c000) (BinOp OP_LSHIFT (Var (V_TEMP 0x35bf00)) (Word 0x1a 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35be00)) (Var (V_TEMP 0x35c000))) $;
	Move (V_TEMP 0x35c400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xf7ffffff 32)) $;
	Move (V_TEMP 0x35c100) (BinOp OP_RSHIFT (Var R_YMM3) (Word 223 256)) $;
	Move (V_TEMP 0x35c200) (Extract 7 0 (Var (V_TEMP 0x35c100))) $;
	Move (V_TEMP 0x35c300) (BinOp OP_AND (Var (V_TEMP 0x35c200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35c500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35c300))) $;
	Move (V_TEMP 0x35c600) (BinOp OP_LSHIFT (Var (V_TEMP 0x35c500)) (Word 0x1b 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35c400)) (Var (V_TEMP 0x35c600))) $;
	Move (V_TEMP 0x35ca00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xefffffff 32)) $;
	Move (V_TEMP 0x35c700) (BinOp OP_RSHIFT (Var R_YMM3) (Word 231 256)) $;
	Move (V_TEMP 0x35c800) (Extract 7 0 (Var (V_TEMP 0x35c700))) $;
	Move (V_TEMP 0x35c900) (BinOp OP_AND (Var (V_TEMP 0x35c800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35cb00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35c900))) $;
	Move (V_TEMP 0x35cc00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35cb00)) (Word 0x1c 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35ca00)) (Var (V_TEMP 0x35cc00))) $;
	Move (V_TEMP 0x35d000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xdfffffff 32)) $;
	Move (V_TEMP 0x35cd00) (BinOp OP_RSHIFT (Var R_YMM3) (Word 239 256)) $;
	Move (V_TEMP 0x35ce00) (Extract 7 0 (Var (V_TEMP 0x35cd00))) $;
	Move (V_TEMP 0x35cf00) (BinOp OP_AND (Var (V_TEMP 0x35ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35d100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35cf00))) $;
	Move (V_TEMP 0x35d200) (BinOp OP_LSHIFT (Var (V_TEMP 0x35d100)) (Word 0x1d 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35d000)) (Var (V_TEMP 0x35d200))) $;
	Move (V_TEMP 0x35d600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xbfffffff 32)) $;
	Move (V_TEMP 0x35d300) (BinOp OP_RSHIFT (Var R_YMM3) (Word 247 256)) $;
	Move (V_TEMP 0x35d400) (Extract 7 0 (Var (V_TEMP 0x35d300))) $;
	Move (V_TEMP 0x35d500) (BinOp OP_AND (Var (V_TEMP 0x35d400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35d700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35d500))) $;
	Move (V_TEMP 0x35d800) (BinOp OP_LSHIFT (Var (V_TEMP 0x35d700)) (Word 0x1e 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35d600)) (Var (V_TEMP 0x35d800))) $;
	Move (V_TEMP 0x35dc00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0x7fffffff 32)) $;
	Move (V_TEMP 0x35d900) (BinOp OP_RSHIFT (Var R_YMM3) (Word 255 256)) $;
	Move (V_TEMP 0x35da00) (Extract 7 0 (Var (V_TEMP 0x35d900))) $;
	Move (V_TEMP 0x35db00) (BinOp OP_AND (Var (V_TEMP 0x35da00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35dd00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35db00))) $;
	Move (V_TEMP 0x35de00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35dd00)) (Word 0x1f 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35dc00)) (Var (V_TEMP 0x35de00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029f50b: SHL RCX,0x20 *)
(*    2749707: SHL RCX,0x20 *)
| 0x29f50b => Some (4,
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

(* 0x0029f50f: OR RAX,RCX *)
(*    2749711: OR RAX,RCX *)
| 0x29f50f => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (BinOp OP_OR (Var R_RAX) (Var R_RCX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f512: TZCNT RAX,RAX *)
(*    2749714: TZCNT RAX,RAX *)
| 0x29f512 => Some (5,
	Move (V_TEMP 0x480900) (Word 0x0 64) $;
	Move (V_TEMP 0x480a00) (Var R_RAX) $;
	Rep (Word 65 64) (
			Move (V_TEMP 0x480900) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND (Var (V_TEMP 0x480a00)) (Word 0x1 64))) (Word 0x0 64))))) (Var (V_TEMP 0x480900)) (BinOp OP_PLUS (Var (V_TEMP 0x480900)) (Word 0x1 64))) $;
			Move (V_TEMP 0x480a00) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND (Var (V_TEMP 0x480a00)) (Word 0x1 64))) (Word 0x0 64))))) (Var (V_TEMP 0x480a00)) (BinOp OP_OR ((BinOp OP_RSHIFT (Var (V_TEMP 0x480a00)) (Word 1 64))) (Word 0x8000000000000000 64)))
		) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x480900)) (Word 0x0 64)))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move R_RAX (Var (V_TEMP 0x480900))
)

(* 0x0029f517: SUB RDI,0x3f *)
(*    2749719: SUB RDI,0x3f *)
| 0x29f517 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDI) (Word 0x3f 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDI) (Word 0x3f 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDI) (Word 0x3f 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x3f 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_MINUS (Var R_RDI) (Word 0x3f 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f51b: ADD RAX,RDI *)
(*    2749723: ADD RAX,RDI *)
| 0x29f51b => Some (3,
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

(* 0x0029f51e: VZEROUPPER *)
(*    2749726: VZEROUPPER *)
| 0x29f51e => Some (3,
	Move R_YMM0 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM0))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM1 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM1))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM2 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM2))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM3 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM3))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM4 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM4))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM5 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM5))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM6 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM6))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM7 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM7))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM8 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM8))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM9 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM9))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM10 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM10))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM11 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM11))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM12 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM12))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM13 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM13))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM14 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM14))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM15 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM15)))
)

(* 0x0029f521: RET *)
(*    2749729: RET *)
| 0x29f521 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029f530: TZCNT EAX,EAX *)
(*    2749744: TZCNT EAX,EAX *)
| 0x29f530 => Some (4,
	Move (V_TEMP 0x480200) (Word 0x0 32) $;
	Move (V_TEMP 0x480300) (Extract 31 0 (Var R_RAX)) $;
	Rep (Word 33 32) (
			Move (V_TEMP 0x480200) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND (Var (V_TEMP 0x480300)) (Word 0x1 32))) (Word 0x0 32))))) (Var (V_TEMP 0x480200)) (BinOp OP_PLUS (Var (V_TEMP 0x480200)) (Word 0x1 32))) $;
			Move (V_TEMP 0x480300) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND (Var (V_TEMP 0x480300)) (Word 0x1 32))) (Word 0x0 32))))) (Var (V_TEMP 0x480300)) (BinOp OP_OR ((BinOp OP_RSHIFT (Var (V_TEMP 0x480300)) (Word 0x1 32))) (Word 0x80000000 32)))
		) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x480200)) (Word 0x0 32)))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x480200))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029f534: SUB RDI,0x7f *)
(*    2749748: SUB RDI,0x7f *)
| 0x29f534 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDI) (Word 0x7f 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDI) (Word 0x7f 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDI) (Word 0x7f 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x7f 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_MINUS (Var R_RDI) (Word 0x7f 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f538: ADD RAX,RDI *)
(*    2749752: ADD RAX,RDI *)
| 0x29f538 => Some (3,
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

(* 0x0029f53b: VZEROUPPER *)
(*    2749755: VZEROUPPER *)
| 0x29f53b => Some (3,
	Move R_YMM0 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM0))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM1 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM1))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM2 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM2))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM3 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM3))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM4 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM4))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM5 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM5))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM6 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM6))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM7 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM7))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM8 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM8))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM9 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM9))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM10 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM10))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM11 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM11))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM12 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM12))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM13 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM13))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM14 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM14))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM15 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM15)))
)

(* 0x0029f53e: RET *)
(*    2749758: RET *)
| 0x29f53e => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029f540: TZCNT EAX,EAX *)
(*    2749760: TZCNT EAX,EAX *)
| 0x29f540 => Some (4,
	Move (V_TEMP 0x480200) (Word 0x0 32) $;
	Move (V_TEMP 0x480300) (Extract 31 0 (Var R_RAX)) $;
	Rep (Word 33 32) (
			Move (V_TEMP 0x480200) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND (Var (V_TEMP 0x480300)) (Word 0x1 32))) (Word 0x0 32))))) (Var (V_TEMP 0x480200)) (BinOp OP_PLUS (Var (V_TEMP 0x480200)) (Word 0x1 32))) $;
			Move (V_TEMP 0x480300) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND (Var (V_TEMP 0x480300)) (Word 0x1 32))) (Word 0x0 32))))) (Var (V_TEMP 0x480300)) (BinOp OP_OR ((BinOp OP_RSHIFT (Var (V_TEMP 0x480300)) (Word 0x1 32))) (Word 0x80000000 32)))
		) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x480200)) (Word 0x0 32)))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x480200))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029f544: SUB RDI,0x5f *)
(*    2749764: SUB RDI,0x5f *)
| 0x29f544 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDI) (Word 0x5f 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDI) (Word 0x5f 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDI) (Word 0x5f 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x5f 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_MINUS (Var R_RDI) (Word 0x5f 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f548: ADD RAX,RDI *)
(*    2749768: ADD RAX,RDI *)
| 0x29f548 => Some (3,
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

(* 0x0029f54b: VZEROUPPER *)
(*    2749771: VZEROUPPER *)
| 0x29f54b => Some (3,
	Move R_YMM0 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM0))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM1 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM1))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM2 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM2))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM3 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM3))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM4 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM4))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM5 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM5))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM6 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM6))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM7 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM7))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM8 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM8))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM9 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM9))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM10 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM10))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM11 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM11))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM12 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM12))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM13 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM13))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM14 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM14))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM15 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM15)))
)

(* 0x0029f54e: RET *)
(*    2749774: RET *)
| 0x29f54e => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029f550: OR RDI,0x1f *)
(*    2749776: OR RDI,0x1f *)
| 0x29f550 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RDI (BinOp OP_OR (Var R_RDI) (Word 0x1f 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f554: VPCMPEQB YMM1,YMM0,ymmword ptr [RDI + -0x1f] *)
(*    2749780: VPCMPEQB YMM1,YMM0,ymmword ptr [RDI + -0x1f] *)
| 0x29f554 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0xffffffffffffffe1 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM0)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM0)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM0)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM0)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM0)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM0)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM0)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM0)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM0)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM0)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM0)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM0)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM0)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM0)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM0)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM0)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029f559: VPMOVMSKB EAX,YMM1 *)
(*    2749785: VPMOVMSKB EAX,YMM1 *)
| 0x29f559 => Some (4,
	Move (V_TEMP 0x351f00) (Word 0x0 32) $;
	Move (V_TEMP 0x352300) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffe 32)) $;
	Move (V_TEMP 0x352000) (BinOp OP_RSHIFT (Var R_YMM1) (Word 7 256)) $;
	Move (V_TEMP 0x352100) (Extract 7 0 (Var (V_TEMP 0x352000))) $;
	Move (V_TEMP 0x352200) (BinOp OP_AND (Var (V_TEMP 0x352100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352200))) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352300)) (Var (V_TEMP 0x352400))) $;
	Move (V_TEMP 0x352800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffd 32)) $;
	Move (V_TEMP 0x352500) (BinOp OP_RSHIFT (Var R_YMM1) (Word 15 256)) $;
	Move (V_TEMP 0x352600) (Extract 7 0 (Var (V_TEMP 0x352500))) $;
	Move (V_TEMP 0x352700) (BinOp OP_AND (Var (V_TEMP 0x352600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352700))) $;
	Move (V_TEMP 0x352a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x352900)) (Word 0x1 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352800)) (Var (V_TEMP 0x352a00))) $;
	Move (V_TEMP 0x352e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffb 32)) $;
	Move (V_TEMP 0x352b00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 23 256)) $;
	Move (V_TEMP 0x352c00) (Extract 7 0 (Var (V_TEMP 0x352b00))) $;
	Move (V_TEMP 0x352d00) (BinOp OP_AND (Var (V_TEMP 0x352c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352d00))) $;
	Move (V_TEMP 0x353000) (BinOp OP_LSHIFT (Var (V_TEMP 0x352f00)) (Word 0x2 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352e00)) (Var (V_TEMP 0x353000))) $;
	Move (V_TEMP 0x353400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffff7 32)) $;
	Move (V_TEMP 0x353100) (BinOp OP_RSHIFT (Var R_YMM1) (Word 31 256)) $;
	Move (V_TEMP 0x353200) (Extract 7 0 (Var (V_TEMP 0x353100))) $;
	Move (V_TEMP 0x353300) (BinOp OP_AND (Var (V_TEMP 0x353200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x353500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353300))) $;
	Move (V_TEMP 0x353600) (BinOp OP_LSHIFT (Var (V_TEMP 0x353500)) (Word 0x3 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x353400)) (Var (V_TEMP 0x353600))) $;
	Move (V_TEMP 0x353a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffef 32)) $;
	Move (V_TEMP 0x353700) (BinOp OP_RSHIFT (Var R_YMM1) (Word 39 256)) $;
	Move (V_TEMP 0x353800) (Extract 7 0 (Var (V_TEMP 0x353700))) $;
	Move (V_TEMP 0x353900) (BinOp OP_AND (Var (V_TEMP 0x353800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x353b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353900))) $;
	Move (V_TEMP 0x353c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x353b00)) (Word 0x4 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x353a00)) (Var (V_TEMP 0x353c00))) $;
	Move (V_TEMP 0x354000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffdf 32)) $;
	Move (V_TEMP 0x353d00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 47 256)) $;
	Move (V_TEMP 0x353e00) (Extract 7 0 (Var (V_TEMP 0x353d00))) $;
	Move (V_TEMP 0x353f00) (BinOp OP_AND (Var (V_TEMP 0x353e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353f00))) $;
	Move (V_TEMP 0x354200) (BinOp OP_LSHIFT (Var (V_TEMP 0x354100)) (Word 0x5 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354000)) (Var (V_TEMP 0x354200))) $;
	Move (V_TEMP 0x354600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffbf 32)) $;
	Move (V_TEMP 0x354300) (BinOp OP_RSHIFT (Var R_YMM1) (Word 55 256)) $;
	Move (V_TEMP 0x354400) (Extract 7 0 (Var (V_TEMP 0x354300))) $;
	Move (V_TEMP 0x354500) (BinOp OP_AND (Var (V_TEMP 0x354400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x354500))) $;
	Move (V_TEMP 0x354800) (BinOp OP_LSHIFT (Var (V_TEMP 0x354700)) (Word 0x6 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354600)) (Var (V_TEMP 0x354800))) $;
	Move (V_TEMP 0x354c00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffff7f 32)) $;
	Move (V_TEMP 0x354900) (BinOp OP_RSHIFT (Var R_YMM1) (Word 63 256)) $;
	Move (V_TEMP 0x354a00) (Extract 7 0 (Var (V_TEMP 0x354900))) $;
	Move (V_TEMP 0x354b00) (BinOp OP_AND (Var (V_TEMP 0x354a00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354d00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x354b00))) $;
	Move (V_TEMP 0x354e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x354d00)) (Word 0x7 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354c00)) (Var (V_TEMP 0x354e00))) $;
	Move (V_TEMP 0x355200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffeff 32)) $;
	Move (V_TEMP 0x354f00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 71 256)) $;
	Move (V_TEMP 0x355000) (Extract 7 0 (Var (V_TEMP 0x354f00))) $;
	Move (V_TEMP 0x355100) (BinOp OP_AND (Var (V_TEMP 0x355000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355100))) $;
	Move (V_TEMP 0x355400) (BinOp OP_LSHIFT (Var (V_TEMP 0x355300)) (Word 0x8 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355200)) (Var (V_TEMP 0x355400))) $;
	Move (V_TEMP 0x355800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffdff 32)) $;
	Move (V_TEMP 0x355500) (BinOp OP_RSHIFT (Var R_YMM1) (Word 79 256)) $;
	Move (V_TEMP 0x355600) (Extract 7 0 (Var (V_TEMP 0x355500))) $;
	Move (V_TEMP 0x355700) (BinOp OP_AND (Var (V_TEMP 0x355600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355700))) $;
	Move (V_TEMP 0x355a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x355900)) (Word 0x9 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355800)) (Var (V_TEMP 0x355a00))) $;
	Move (V_TEMP 0x355e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffbff 32)) $;
	Move (V_TEMP 0x355b00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 87 256)) $;
	Move (V_TEMP 0x355c00) (Extract 7 0 (Var (V_TEMP 0x355b00))) $;
	Move (V_TEMP 0x355d00) (BinOp OP_AND (Var (V_TEMP 0x355c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355d00))) $;
	Move (V_TEMP 0x356000) (BinOp OP_LSHIFT (Var (V_TEMP 0x355f00)) (Word 0xa 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355e00)) (Var (V_TEMP 0x356000))) $;
	Move (V_TEMP 0x356400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffff7ff 32)) $;
	Move (V_TEMP 0x356100) (BinOp OP_RSHIFT (Var R_YMM1) (Word 95 256)) $;
	Move (V_TEMP 0x356200) (Extract 7 0 (Var (V_TEMP 0x356100))) $;
	Move (V_TEMP 0x356300) (BinOp OP_AND (Var (V_TEMP 0x356200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x356500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356300))) $;
	Move (V_TEMP 0x356600) (BinOp OP_LSHIFT (Var (V_TEMP 0x356500)) (Word 0xb 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x356400)) (Var (V_TEMP 0x356600))) $;
	Move (V_TEMP 0x356a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffefff 32)) $;
	Move (V_TEMP 0x356700) (BinOp OP_RSHIFT (Var R_YMM1) (Word 103 256)) $;
	Move (V_TEMP 0x356800) (Extract 7 0 (Var (V_TEMP 0x356700))) $;
	Move (V_TEMP 0x356900) (BinOp OP_AND (Var (V_TEMP 0x356800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x356b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356900))) $;
	Move (V_TEMP 0x356c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x356b00)) (Word 0xc 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x356a00)) (Var (V_TEMP 0x356c00))) $;
	Move (V_TEMP 0x357000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffdfff 32)) $;
	Move (V_TEMP 0x356d00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 111 256)) $;
	Move (V_TEMP 0x356e00) (Extract 7 0 (Var (V_TEMP 0x356d00))) $;
	Move (V_TEMP 0x356f00) (BinOp OP_AND (Var (V_TEMP 0x356e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356f00))) $;
	Move (V_TEMP 0x357200) (BinOp OP_LSHIFT (Var (V_TEMP 0x357100)) (Word 0xd 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357000)) (Var (V_TEMP 0x357200))) $;
	Move (V_TEMP 0x357600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffbfff 32)) $;
	Move (V_TEMP 0x357300) (BinOp OP_RSHIFT (Var R_YMM1) (Word 119 256)) $;
	Move (V_TEMP 0x357400) (Extract 7 0 (Var (V_TEMP 0x357300))) $;
	Move (V_TEMP 0x357500) (BinOp OP_AND (Var (V_TEMP 0x357400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x357500))) $;
	Move (V_TEMP 0x357800) (BinOp OP_LSHIFT (Var (V_TEMP 0x357700)) (Word 0xe 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357600)) (Var (V_TEMP 0x357800))) $;
	Move (V_TEMP 0x357c00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffff7fff 32)) $;
	Move (V_TEMP 0x357900) (BinOp OP_RSHIFT (Var R_YMM1) (Word 127 256)) $;
	Move (V_TEMP 0x357a00) (Extract 7 0 (Var (V_TEMP 0x357900))) $;
	Move (V_TEMP 0x357b00) (BinOp OP_AND (Var (V_TEMP 0x357a00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357d00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x357b00))) $;
	Move (V_TEMP 0x357e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x357d00)) (Word 0xf 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357c00)) (Var (V_TEMP 0x357e00))) $;
	Move (V_TEMP 0x358200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffeffff 32)) $;
	Move (V_TEMP 0x357f00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 135 256)) $;
	Move (V_TEMP 0x358000) (Extract 7 0 (Var (V_TEMP 0x357f00))) $;
	Move (V_TEMP 0x358100) (BinOp OP_AND (Var (V_TEMP 0x358000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358100))) $;
	Move (V_TEMP 0x358400) (BinOp OP_LSHIFT (Var (V_TEMP 0x358300)) (Word 0x10 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358200)) (Var (V_TEMP 0x358400))) $;
	Move (V_TEMP 0x358800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffdffff 32)) $;
	Move (V_TEMP 0x358500) (BinOp OP_RSHIFT (Var R_YMM1) (Word 143 256)) $;
	Move (V_TEMP 0x358600) (Extract 7 0 (Var (V_TEMP 0x358500))) $;
	Move (V_TEMP 0x358700) (BinOp OP_AND (Var (V_TEMP 0x358600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358700))) $;
	Move (V_TEMP 0x358a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x358900)) (Word 0x11 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358800)) (Var (V_TEMP 0x358a00))) $;
	Move (V_TEMP 0x358e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffbffff 32)) $;
	Move (V_TEMP 0x358b00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 151 256)) $;
	Move (V_TEMP 0x358c00) (Extract 7 0 (Var (V_TEMP 0x358b00))) $;
	Move (V_TEMP 0x358d00) (BinOp OP_AND (Var (V_TEMP 0x358c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358d00))) $;
	Move (V_TEMP 0x359000) (BinOp OP_LSHIFT (Var (V_TEMP 0x358f00)) (Word 0x12 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358e00)) (Var (V_TEMP 0x359000))) $;
	Move (V_TEMP 0x359400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfff7ffff 32)) $;
	Move (V_TEMP 0x359100) (BinOp OP_RSHIFT (Var R_YMM1) (Word 159 256)) $;
	Move (V_TEMP 0x359200) (Extract 7 0 (Var (V_TEMP 0x359100))) $;
	Move (V_TEMP 0x359300) (BinOp OP_AND (Var (V_TEMP 0x359200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x359500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359300))) $;
	Move (V_TEMP 0x359600) (BinOp OP_LSHIFT (Var (V_TEMP 0x359500)) (Word 0x13 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x359400)) (Var (V_TEMP 0x359600))) $;
	Move (V_TEMP 0x359a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffefffff 32)) $;
	Move (V_TEMP 0x359700) (BinOp OP_RSHIFT (Var R_YMM1) (Word 167 256)) $;
	Move (V_TEMP 0x359800) (Extract 7 0 (Var (V_TEMP 0x359700))) $;
	Move (V_TEMP 0x359900) (BinOp OP_AND (Var (V_TEMP 0x359800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x359b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359900))) $;
	Move (V_TEMP 0x359c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x359b00)) (Word 0x14 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x359a00)) (Var (V_TEMP 0x359c00))) $;
	Move (V_TEMP 0x35a000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffdfffff 32)) $;
	Move (V_TEMP 0x359d00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 175 256)) $;
	Move (V_TEMP 0x359e00) (Extract 7 0 (Var (V_TEMP 0x359d00))) $;
	Move (V_TEMP 0x359f00) (BinOp OP_AND (Var (V_TEMP 0x359e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35a100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359f00))) $;
	Move (V_TEMP 0x35a200) (BinOp OP_LSHIFT (Var (V_TEMP 0x35a100)) (Word 0x15 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35a000)) (Var (V_TEMP 0x35a200))) $;
	Move (V_TEMP 0x35a600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffbfffff 32)) $;
	Move (V_TEMP 0x35a300) (BinOp OP_RSHIFT (Var R_YMM1) (Word 183 256)) $;
	Move (V_TEMP 0x35a400) (Extract 7 0 (Var (V_TEMP 0x35a300))) $;
	Move (V_TEMP 0x35a500) (BinOp OP_AND (Var (V_TEMP 0x35a400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35a700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35a500))) $;
	Move (V_TEMP 0x35a800) (BinOp OP_LSHIFT (Var (V_TEMP 0x35a700)) (Word 0x16 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35a600)) (Var (V_TEMP 0x35a800))) $;
	Move (V_TEMP 0x35ac00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xff7fffff 32)) $;
	Move (V_TEMP 0x35a900) (BinOp OP_RSHIFT (Var R_YMM1) (Word 191 256)) $;
	Move (V_TEMP 0x35aa00) (Extract 7 0 (Var (V_TEMP 0x35a900))) $;
	Move (V_TEMP 0x35ab00) (BinOp OP_AND (Var (V_TEMP 0x35aa00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35ad00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35ab00))) $;
	Move (V_TEMP 0x35ae00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35ad00)) (Word 0x17 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35ac00)) (Var (V_TEMP 0x35ae00))) $;
	Move (V_TEMP 0x35b200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfeffffff 32)) $;
	Move (V_TEMP 0x35af00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 199 256)) $;
	Move (V_TEMP 0x35b000) (Extract 7 0 (Var (V_TEMP 0x35af00))) $;
	Move (V_TEMP 0x35b100) (BinOp OP_AND (Var (V_TEMP 0x35b000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35b300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35b100))) $;
	Move (V_TEMP 0x35b400) (BinOp OP_LSHIFT (Var (V_TEMP 0x35b300)) (Word 0x18 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35b200)) (Var (V_TEMP 0x35b400))) $;
	Move (V_TEMP 0x35b800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfdffffff 32)) $;
	Move (V_TEMP 0x35b500) (BinOp OP_RSHIFT (Var R_YMM1) (Word 207 256)) $;
	Move (V_TEMP 0x35b600) (Extract 7 0 (Var (V_TEMP 0x35b500))) $;
	Move (V_TEMP 0x35b700) (BinOp OP_AND (Var (V_TEMP 0x35b600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35b900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35b700))) $;
	Move (V_TEMP 0x35ba00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35b900)) (Word 0x19 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35b800)) (Var (V_TEMP 0x35ba00))) $;
	Move (V_TEMP 0x35be00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfbffffff 32)) $;
	Move (V_TEMP 0x35bb00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 215 256)) $;
	Move (V_TEMP 0x35bc00) (Extract 7 0 (Var (V_TEMP 0x35bb00))) $;
	Move (V_TEMP 0x35bd00) (BinOp OP_AND (Var (V_TEMP 0x35bc00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35bf00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35bd00))) $;
	Move (V_TEMP 0x35c000) (BinOp OP_LSHIFT (Var (V_TEMP 0x35bf00)) (Word 0x1a 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35be00)) (Var (V_TEMP 0x35c000))) $;
	Move (V_TEMP 0x35c400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xf7ffffff 32)) $;
	Move (V_TEMP 0x35c100) (BinOp OP_RSHIFT (Var R_YMM1) (Word 223 256)) $;
	Move (V_TEMP 0x35c200) (Extract 7 0 (Var (V_TEMP 0x35c100))) $;
	Move (V_TEMP 0x35c300) (BinOp OP_AND (Var (V_TEMP 0x35c200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35c500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35c300))) $;
	Move (V_TEMP 0x35c600) (BinOp OP_LSHIFT (Var (V_TEMP 0x35c500)) (Word 0x1b 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35c400)) (Var (V_TEMP 0x35c600))) $;
	Move (V_TEMP 0x35ca00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xefffffff 32)) $;
	Move (V_TEMP 0x35c700) (BinOp OP_RSHIFT (Var R_YMM1) (Word 231 256)) $;
	Move (V_TEMP 0x35c800) (Extract 7 0 (Var (V_TEMP 0x35c700))) $;
	Move (V_TEMP 0x35c900) (BinOp OP_AND (Var (V_TEMP 0x35c800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35cb00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35c900))) $;
	Move (V_TEMP 0x35cc00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35cb00)) (Word 0x1c 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35ca00)) (Var (V_TEMP 0x35cc00))) $;
	Move (V_TEMP 0x35d000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xdfffffff 32)) $;
	Move (V_TEMP 0x35cd00) (BinOp OP_RSHIFT (Var R_YMM1) (Word 239 256)) $;
	Move (V_TEMP 0x35ce00) (Extract 7 0 (Var (V_TEMP 0x35cd00))) $;
	Move (V_TEMP 0x35cf00) (BinOp OP_AND (Var (V_TEMP 0x35ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35d100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35cf00))) $;
	Move (V_TEMP 0x35d200) (BinOp OP_LSHIFT (Var (V_TEMP 0x35d100)) (Word 0x1d 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35d000)) (Var (V_TEMP 0x35d200))) $;
	Move (V_TEMP 0x35d600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xbfffffff 32)) $;
	Move (V_TEMP 0x35d300) (BinOp OP_RSHIFT (Var R_YMM1) (Word 247 256)) $;
	Move (V_TEMP 0x35d400) (Extract 7 0 (Var (V_TEMP 0x35d300))) $;
	Move (V_TEMP 0x35d500) (BinOp OP_AND (Var (V_TEMP 0x35d400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35d700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35d500))) $;
	Move (V_TEMP 0x35d800) (BinOp OP_LSHIFT (Var (V_TEMP 0x35d700)) (Word 0x1e 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35d600)) (Var (V_TEMP 0x35d800))) $;
	Move (V_TEMP 0x35dc00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0x7fffffff 32)) $;
	Move (V_TEMP 0x35d900) (BinOp OP_RSHIFT (Var R_YMM1) (Word 255 256)) $;
	Move (V_TEMP 0x35da00) (Extract 7 0 (Var (V_TEMP 0x35d900))) $;
	Move (V_TEMP 0x35db00) (BinOp OP_AND (Var (V_TEMP 0x35da00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35dd00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35db00))) $;
	Move (V_TEMP 0x35de00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35dd00)) (Word 0x1f 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35dc00)) (Var (V_TEMP 0x35de00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029f55d: SARX EAX,EAX,EDX *)
(*    2749789: SARX EAX,EAX,EDX *)
| 0x29f55d => Some (5,
	Move (V_TEMP 0x486a00) (BinOp OP_AND (Extract 31 0 (Var R_RDX)) (Word 0x1f 32)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_ARSHIFT (Extract 31 0 (Var R_RAX)) (Var (V_TEMP 0x486a00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029f562: TEST EAX,EAX *)
(*    2749794: TEST EAX,EAX *)
| 0x29f562 => Some (2,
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

(* 0x0029f564: JZ 0x0029f484 *)
(*    2749796: JZ 0x0029f484 *)
| 0x29f564 => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0x29f484 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029f56a: TZCNT EAX,EAX *)
(*    2749802: TZCNT EAX,EAX *)
| 0x29f56a => Some (4,
	Move (V_TEMP 0x480200) (Word 0x0 32) $;
	Move (V_TEMP 0x480300) (Extract 31 0 (Var R_RAX)) $;
	Rep (Word 33 32) (
			Move (V_TEMP 0x480200) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND (Var (V_TEMP 0x480300)) (Word 0x1 32))) (Word 0x0 32))))) (Var (V_TEMP 0x480200)) (BinOp OP_PLUS (Var (V_TEMP 0x480200)) (Word 0x1 32))) $;
			Move (V_TEMP 0x480300) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND (Var (V_TEMP 0x480300)) (Word 0x1 32))) (Word 0x0 32))))) (Var (V_TEMP 0x480300)) (BinOp OP_OR ((BinOp OP_RSHIFT (Var (V_TEMP 0x480300)) (Word 0x1 32))) (Word 0x80000000 32)))
		) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x480200)) (Word 0x0 32)))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x480200))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029f56e: VZEROUPPER *)
(*    2749806: VZEROUPPER *)
| 0x29f56e => Some (3,
	Move R_YMM0 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM0))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM1 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM1))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM2 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM2))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM3 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM3))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM4 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM4))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM5 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM5))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM6 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM6))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM7 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM7))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM8 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM8))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM9 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM9))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM10 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM10))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM11 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM11))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM12 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM12))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM13 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM13))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM14 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM14))) $;
	Nop $;
	Nop $;
	Nop $;
	Nop $;
	Move R_YMM15 (Concat (Concat (Word 0x0 64) (Word 0x0 64)) (Extract 127 0 (Var R_YMM15)))
)

(* 0x0029f571: RET *)
(*    2749809: RET *)
| 0x29f571 => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx strlen_avx2_amd64.
Proof. Picinae_typecheck. Qed.
