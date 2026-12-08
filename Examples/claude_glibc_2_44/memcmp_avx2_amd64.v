(* Automatically generated with pcode2coq
arch: amd64
file: libc.so.6
SHA256: 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
function: FUN_0029bf20
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition memcmp_avx2_amd64 : program := fun _ a => match a with

(* 0x0029bf20: ENDBR64 *)
(*    2735904: ENDBR64 *)
| 0x29bf20 => Some (4,
	Nop
)

(* 0x0029bf24: CMP RDX,0x20 *)
(*    2735908: CMP RDX,0x20 *)
| 0x29bf24 => Some (4,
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

(* 0x0029bf28: JC 0x0029c200 *)
(*    2735912: JC 0x0029c200 *)
| 0x29bf28 => Some (6,
	If (Var R_CF) (
		Jmp (Word 0x29c200 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029bf2e: VMOVDQU YMM1,ymmword ptr [RSI] *)
(*    2735918: VMOVDQU YMM1,ymmword ptr [RSI] *)
| 0x29bf2e => Some (4,
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var R_RSI) LittleE 32) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd800))))
)

(* 0x0029bf32: VPCMPEQB YMM1,YMM1,ymmword ptr [RDI] *)
(*    2735922: VPCMPEQB YMM1,YMM1,ymmword ptr [RDI] *)
| 0x29bf32 => Some (4,
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var R_RDI) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM1)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM1)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM1)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM1)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM1)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM1)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM1)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM1)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM1)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM1)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM1)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM1)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM1)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM1)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM1)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM1)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM1)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM1)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM1)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM1)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM1)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM1)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM1)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM1)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM1)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM1)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM1)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM1)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM1)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM1)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM1)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM1)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029bf36: VPMOVMSKB EAX,YMM1 *)
(*    2735926: VPMOVMSKB EAX,YMM1 *)
| 0x29bf36 => Some (4,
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

(* 0x0029bf3a: INC EAX *)
(*    2735930: INC EAX *)
| 0x29bf3a => Some (2,
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0x1 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0x1 32))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029bf3c: JNZ 0x0029c000 *)
(*    2735932: JNZ 0x0029c000 *)
| 0x29bf3c => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29c000 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029bf42: CMP RDX,0x40 *)
(*    2735938: CMP RDX,0x40 *)
| 0x29bf42 => Some (4,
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

(* 0x0029bf46: JBE 0x0029c184 *)
(*    2735942: JBE 0x0029c184 *)
| 0x29bf46 => Some (6,
	Move (V_TEMP 0x25100) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25100))) (
		Jmp (Word 0x29c184 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029bf4c: VMOVDQU YMM2,ymmword ptr [RSI + 0x20] *)
(*    2735948: VMOVDQU YMM2,ymmword ptr [RSI + 0x20] *)
| 0x29bf4c => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd800))))
)

(* 0x0029bf51: VPCMPEQB YMM2,YMM2,ymmword ptr [RDI + 0x20] *)
(*    2735953: VPCMPEQB YMM2,YMM2,ymmword ptr [RDI + 0x20] *)
| 0x29bf51 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM2)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM2)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM2)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM2)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM2)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM2)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM2)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM2)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM2)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM2)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM2)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM2)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM2)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM2)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM2)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM2)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM2)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM2)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM2)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM2)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM2)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM2)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM2)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM2)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM2)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM2)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM2)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM2)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM2)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM2)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM2)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM2)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029bf56: VPMOVMSKB EAX,YMM2 *)
(*    2735958: VPMOVMSKB EAX,YMM2 *)
| 0x29bf56 => Some (4,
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

(* 0x0029bf5a: INC EAX *)
(*    2735962: INC EAX *)
| 0x29bf5a => Some (2,
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0x1 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0x1 32))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029bf5c: JNZ 0x0029c020 *)
(*    2735964: JNZ 0x0029c020 *)
| 0x29bf5c => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29c020 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029bf62: CMP RDX,0x80 *)
(*    2735970: CMP RDX,0x80 *)
| 0x29bf62 => Some (7,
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

(* 0x0029bf69: JBE 0x0029c170 *)
(*    2735977: JBE 0x0029c170 *)
| 0x29bf69 => Some (6,
	Move (V_TEMP 0x25100) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25100))) (
		Jmp (Word 0x29c170 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029bf6f: VMOVDQU YMM3,ymmword ptr [RSI + 0x40] *)
(*    2735983: VMOVDQU YMM3,ymmword ptr [RSI + 0x40] *)
| 0x29bf6f => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x40 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move R_YMM3 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd800))))
)

(* 0x0029bf74: VPCMPEQB YMM3,YMM3,ymmword ptr [RDI + 0x40] *)
(*    2735988: VPCMPEQB YMM3,YMM3,ymmword ptr [RDI + 0x40] *)
| 0x29bf74 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x40 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM3)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM3)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM3)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM3)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM3)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM3)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM3)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM3)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM3)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM3)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM3)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM3)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM3)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM3)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM3)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM3)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM3)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM3)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM3)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM3)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM3)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM3)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM3)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM3)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM3)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM3)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM3)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM3)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM3)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM3)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM3)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM3)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM3 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029bf79: VPMOVMSKB EAX,YMM3 *)
(*    2735993: VPMOVMSKB EAX,YMM3 *)
| 0x29bf79 => Some (4,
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

(* 0x0029bf7d: INC EAX *)
(*    2735997: INC EAX *)
| 0x29bf7d => Some (2,
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0x1 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0x1 32))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029bf7f: JNZ 0x0029c040 *)
(*    2735999: JNZ 0x0029c040 *)
| 0x29bf7f => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29c040 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029bf85: VMOVDQU YMM4,ymmword ptr [RSI + 0x60] *)
(*    2736005: VMOVDQU YMM4,ymmword ptr [RSI + 0x60] *)
| 0x29bf85 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x60 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move R_YMM4 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd800))))
)

(* 0x0029bf8a: VPCMPEQB YMM4,YMM4,ymmword ptr [RDI + 0x60] *)
(*    2736010: VPCMPEQB YMM4,YMM4,ymmword ptr [RDI + 0x60] *)
| 0x29bf8a => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x60 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM4)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM4)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM4)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM4)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM4)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM4)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM4)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM4)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM4)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM4)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM4)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM4)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM4)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM4)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM4)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM4)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM4)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM4)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM4)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM4)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM4)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM4)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM4)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM4)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM4)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM4)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM4)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM4)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM4)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM4)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM4)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM4)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM4 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029bf8f: VPMOVMSKB ECX,YMM4 *)
(*    2736015: VPMOVMSKB ECX,YMM4 *)
| 0x29bf8f => Some (4,
	Move (V_TEMP 0x351f00) (Word 0x0 32) $;
	Move (V_TEMP 0x352300) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffe 32)) $;
	Move (V_TEMP 0x352000) (BinOp OP_RSHIFT (Var R_YMM4) (Word 7 256)) $;
	Move (V_TEMP 0x352100) (Extract 7 0 (Var (V_TEMP 0x352000))) $;
	Move (V_TEMP 0x352200) (BinOp OP_AND (Var (V_TEMP 0x352100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352200))) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352300)) (Var (V_TEMP 0x352400))) $;
	Move (V_TEMP 0x352800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffd 32)) $;
	Move (V_TEMP 0x352500) (BinOp OP_RSHIFT (Var R_YMM4) (Word 15 256)) $;
	Move (V_TEMP 0x352600) (Extract 7 0 (Var (V_TEMP 0x352500))) $;
	Move (V_TEMP 0x352700) (BinOp OP_AND (Var (V_TEMP 0x352600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352700))) $;
	Move (V_TEMP 0x352a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x352900)) (Word 0x1 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352800)) (Var (V_TEMP 0x352a00))) $;
	Move (V_TEMP 0x352e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffb 32)) $;
	Move (V_TEMP 0x352b00) (BinOp OP_RSHIFT (Var R_YMM4) (Word 23 256)) $;
	Move (V_TEMP 0x352c00) (Extract 7 0 (Var (V_TEMP 0x352b00))) $;
	Move (V_TEMP 0x352d00) (BinOp OP_AND (Var (V_TEMP 0x352c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352d00))) $;
	Move (V_TEMP 0x353000) (BinOp OP_LSHIFT (Var (V_TEMP 0x352f00)) (Word 0x2 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352e00)) (Var (V_TEMP 0x353000))) $;
	Move (V_TEMP 0x353400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffff7 32)) $;
	Move (V_TEMP 0x353100) (BinOp OP_RSHIFT (Var R_YMM4) (Word 31 256)) $;
	Move (V_TEMP 0x353200) (Extract 7 0 (Var (V_TEMP 0x353100))) $;
	Move (V_TEMP 0x353300) (BinOp OP_AND (Var (V_TEMP 0x353200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x353500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353300))) $;
	Move (V_TEMP 0x353600) (BinOp OP_LSHIFT (Var (V_TEMP 0x353500)) (Word 0x3 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x353400)) (Var (V_TEMP 0x353600))) $;
	Move (V_TEMP 0x353a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffef 32)) $;
	Move (V_TEMP 0x353700) (BinOp OP_RSHIFT (Var R_YMM4) (Word 39 256)) $;
	Move (V_TEMP 0x353800) (Extract 7 0 (Var (V_TEMP 0x353700))) $;
	Move (V_TEMP 0x353900) (BinOp OP_AND (Var (V_TEMP 0x353800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x353b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353900))) $;
	Move (V_TEMP 0x353c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x353b00)) (Word 0x4 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x353a00)) (Var (V_TEMP 0x353c00))) $;
	Move (V_TEMP 0x354000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffdf 32)) $;
	Move (V_TEMP 0x353d00) (BinOp OP_RSHIFT (Var R_YMM4) (Word 47 256)) $;
	Move (V_TEMP 0x353e00) (Extract 7 0 (Var (V_TEMP 0x353d00))) $;
	Move (V_TEMP 0x353f00) (BinOp OP_AND (Var (V_TEMP 0x353e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353f00))) $;
	Move (V_TEMP 0x354200) (BinOp OP_LSHIFT (Var (V_TEMP 0x354100)) (Word 0x5 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354000)) (Var (V_TEMP 0x354200))) $;
	Move (V_TEMP 0x354600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffbf 32)) $;
	Move (V_TEMP 0x354300) (BinOp OP_RSHIFT (Var R_YMM4) (Word 55 256)) $;
	Move (V_TEMP 0x354400) (Extract 7 0 (Var (V_TEMP 0x354300))) $;
	Move (V_TEMP 0x354500) (BinOp OP_AND (Var (V_TEMP 0x354400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x354500))) $;
	Move (V_TEMP 0x354800) (BinOp OP_LSHIFT (Var (V_TEMP 0x354700)) (Word 0x6 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354600)) (Var (V_TEMP 0x354800))) $;
	Move (V_TEMP 0x354c00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffff7f 32)) $;
	Move (V_TEMP 0x354900) (BinOp OP_RSHIFT (Var R_YMM4) (Word 63 256)) $;
	Move (V_TEMP 0x354a00) (Extract 7 0 (Var (V_TEMP 0x354900))) $;
	Move (V_TEMP 0x354b00) (BinOp OP_AND (Var (V_TEMP 0x354a00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354d00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x354b00))) $;
	Move (V_TEMP 0x354e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x354d00)) (Word 0x7 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354c00)) (Var (V_TEMP 0x354e00))) $;
	Move (V_TEMP 0x355200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffeff 32)) $;
	Move (V_TEMP 0x354f00) (BinOp OP_RSHIFT (Var R_YMM4) (Word 71 256)) $;
	Move (V_TEMP 0x355000) (Extract 7 0 (Var (V_TEMP 0x354f00))) $;
	Move (V_TEMP 0x355100) (BinOp OP_AND (Var (V_TEMP 0x355000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355100))) $;
	Move (V_TEMP 0x355400) (BinOp OP_LSHIFT (Var (V_TEMP 0x355300)) (Word 0x8 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355200)) (Var (V_TEMP 0x355400))) $;
	Move (V_TEMP 0x355800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffdff 32)) $;
	Move (V_TEMP 0x355500) (BinOp OP_RSHIFT (Var R_YMM4) (Word 79 256)) $;
	Move (V_TEMP 0x355600) (Extract 7 0 (Var (V_TEMP 0x355500))) $;
	Move (V_TEMP 0x355700) (BinOp OP_AND (Var (V_TEMP 0x355600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355700))) $;
	Move (V_TEMP 0x355a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x355900)) (Word 0x9 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355800)) (Var (V_TEMP 0x355a00))) $;
	Move (V_TEMP 0x355e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffbff 32)) $;
	Move (V_TEMP 0x355b00) (BinOp OP_RSHIFT (Var R_YMM4) (Word 87 256)) $;
	Move (V_TEMP 0x355c00) (Extract 7 0 (Var (V_TEMP 0x355b00))) $;
	Move (V_TEMP 0x355d00) (BinOp OP_AND (Var (V_TEMP 0x355c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355d00))) $;
	Move (V_TEMP 0x356000) (BinOp OP_LSHIFT (Var (V_TEMP 0x355f00)) (Word 0xa 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355e00)) (Var (V_TEMP 0x356000))) $;
	Move (V_TEMP 0x356400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffff7ff 32)) $;
	Move (V_TEMP 0x356100) (BinOp OP_RSHIFT (Var R_YMM4) (Word 95 256)) $;
	Move (V_TEMP 0x356200) (Extract 7 0 (Var (V_TEMP 0x356100))) $;
	Move (V_TEMP 0x356300) (BinOp OP_AND (Var (V_TEMP 0x356200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x356500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356300))) $;
	Move (V_TEMP 0x356600) (BinOp OP_LSHIFT (Var (V_TEMP 0x356500)) (Word 0xb 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x356400)) (Var (V_TEMP 0x356600))) $;
	Move (V_TEMP 0x356a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffefff 32)) $;
	Move (V_TEMP 0x356700) (BinOp OP_RSHIFT (Var R_YMM4) (Word 103 256)) $;
	Move (V_TEMP 0x356800) (Extract 7 0 (Var (V_TEMP 0x356700))) $;
	Move (V_TEMP 0x356900) (BinOp OP_AND (Var (V_TEMP 0x356800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x356b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356900))) $;
	Move (V_TEMP 0x356c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x356b00)) (Word 0xc 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x356a00)) (Var (V_TEMP 0x356c00))) $;
	Move (V_TEMP 0x357000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffdfff 32)) $;
	Move (V_TEMP 0x356d00) (BinOp OP_RSHIFT (Var R_YMM4) (Word 111 256)) $;
	Move (V_TEMP 0x356e00) (Extract 7 0 (Var (V_TEMP 0x356d00))) $;
	Move (V_TEMP 0x356f00) (BinOp OP_AND (Var (V_TEMP 0x356e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356f00))) $;
	Move (V_TEMP 0x357200) (BinOp OP_LSHIFT (Var (V_TEMP 0x357100)) (Word 0xd 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357000)) (Var (V_TEMP 0x357200))) $;
	Move (V_TEMP 0x357600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffbfff 32)) $;
	Move (V_TEMP 0x357300) (BinOp OP_RSHIFT (Var R_YMM4) (Word 119 256)) $;
	Move (V_TEMP 0x357400) (Extract 7 0 (Var (V_TEMP 0x357300))) $;
	Move (V_TEMP 0x357500) (BinOp OP_AND (Var (V_TEMP 0x357400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x357500))) $;
	Move (V_TEMP 0x357800) (BinOp OP_LSHIFT (Var (V_TEMP 0x357700)) (Word 0xe 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357600)) (Var (V_TEMP 0x357800))) $;
	Move (V_TEMP 0x357c00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffff7fff 32)) $;
	Move (V_TEMP 0x357900) (BinOp OP_RSHIFT (Var R_YMM4) (Word 127 256)) $;
	Move (V_TEMP 0x357a00) (Extract 7 0 (Var (V_TEMP 0x357900))) $;
	Move (V_TEMP 0x357b00) (BinOp OP_AND (Var (V_TEMP 0x357a00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357d00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x357b00))) $;
	Move (V_TEMP 0x357e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x357d00)) (Word 0xf 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357c00)) (Var (V_TEMP 0x357e00))) $;
	Move (V_TEMP 0x358200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffeffff 32)) $;
	Move (V_TEMP 0x357f00) (BinOp OP_RSHIFT (Var R_YMM4) (Word 135 256)) $;
	Move (V_TEMP 0x358000) (Extract 7 0 (Var (V_TEMP 0x357f00))) $;
	Move (V_TEMP 0x358100) (BinOp OP_AND (Var (V_TEMP 0x358000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358100))) $;
	Move (V_TEMP 0x358400) (BinOp OP_LSHIFT (Var (V_TEMP 0x358300)) (Word 0x10 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358200)) (Var (V_TEMP 0x358400))) $;
	Move (V_TEMP 0x358800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffdffff 32)) $;
	Move (V_TEMP 0x358500) (BinOp OP_RSHIFT (Var R_YMM4) (Word 143 256)) $;
	Move (V_TEMP 0x358600) (Extract 7 0 (Var (V_TEMP 0x358500))) $;
	Move (V_TEMP 0x358700) (BinOp OP_AND (Var (V_TEMP 0x358600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358700))) $;
	Move (V_TEMP 0x358a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x358900)) (Word 0x11 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358800)) (Var (V_TEMP 0x358a00))) $;
	Move (V_TEMP 0x358e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffbffff 32)) $;
	Move (V_TEMP 0x358b00) (BinOp OP_RSHIFT (Var R_YMM4) (Word 151 256)) $;
	Move (V_TEMP 0x358c00) (Extract 7 0 (Var (V_TEMP 0x358b00))) $;
	Move (V_TEMP 0x358d00) (BinOp OP_AND (Var (V_TEMP 0x358c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358d00))) $;
	Move (V_TEMP 0x359000) (BinOp OP_LSHIFT (Var (V_TEMP 0x358f00)) (Word 0x12 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358e00)) (Var (V_TEMP 0x359000))) $;
	Move (V_TEMP 0x359400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfff7ffff 32)) $;
	Move (V_TEMP 0x359100) (BinOp OP_RSHIFT (Var R_YMM4) (Word 159 256)) $;
	Move (V_TEMP 0x359200) (Extract 7 0 (Var (V_TEMP 0x359100))) $;
	Move (V_TEMP 0x359300) (BinOp OP_AND (Var (V_TEMP 0x359200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x359500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359300))) $;
	Move (V_TEMP 0x359600) (BinOp OP_LSHIFT (Var (V_TEMP 0x359500)) (Word 0x13 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x359400)) (Var (V_TEMP 0x359600))) $;
	Move (V_TEMP 0x359a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffefffff 32)) $;
	Move (V_TEMP 0x359700) (BinOp OP_RSHIFT (Var R_YMM4) (Word 167 256)) $;
	Move (V_TEMP 0x359800) (Extract 7 0 (Var (V_TEMP 0x359700))) $;
	Move (V_TEMP 0x359900) (BinOp OP_AND (Var (V_TEMP 0x359800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x359b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359900))) $;
	Move (V_TEMP 0x359c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x359b00)) (Word 0x14 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x359a00)) (Var (V_TEMP 0x359c00))) $;
	Move (V_TEMP 0x35a000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffdfffff 32)) $;
	Move (V_TEMP 0x359d00) (BinOp OP_RSHIFT (Var R_YMM4) (Word 175 256)) $;
	Move (V_TEMP 0x359e00) (Extract 7 0 (Var (V_TEMP 0x359d00))) $;
	Move (V_TEMP 0x359f00) (BinOp OP_AND (Var (V_TEMP 0x359e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35a100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359f00))) $;
	Move (V_TEMP 0x35a200) (BinOp OP_LSHIFT (Var (V_TEMP 0x35a100)) (Word 0x15 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35a000)) (Var (V_TEMP 0x35a200))) $;
	Move (V_TEMP 0x35a600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffbfffff 32)) $;
	Move (V_TEMP 0x35a300) (BinOp OP_RSHIFT (Var R_YMM4) (Word 183 256)) $;
	Move (V_TEMP 0x35a400) (Extract 7 0 (Var (V_TEMP 0x35a300))) $;
	Move (V_TEMP 0x35a500) (BinOp OP_AND (Var (V_TEMP 0x35a400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35a700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35a500))) $;
	Move (V_TEMP 0x35a800) (BinOp OP_LSHIFT (Var (V_TEMP 0x35a700)) (Word 0x16 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35a600)) (Var (V_TEMP 0x35a800))) $;
	Move (V_TEMP 0x35ac00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xff7fffff 32)) $;
	Move (V_TEMP 0x35a900) (BinOp OP_RSHIFT (Var R_YMM4) (Word 191 256)) $;
	Move (V_TEMP 0x35aa00) (Extract 7 0 (Var (V_TEMP 0x35a900))) $;
	Move (V_TEMP 0x35ab00) (BinOp OP_AND (Var (V_TEMP 0x35aa00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35ad00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35ab00))) $;
	Move (V_TEMP 0x35ae00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35ad00)) (Word 0x17 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35ac00)) (Var (V_TEMP 0x35ae00))) $;
	Move (V_TEMP 0x35b200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfeffffff 32)) $;
	Move (V_TEMP 0x35af00) (BinOp OP_RSHIFT (Var R_YMM4) (Word 199 256)) $;
	Move (V_TEMP 0x35b000) (Extract 7 0 (Var (V_TEMP 0x35af00))) $;
	Move (V_TEMP 0x35b100) (BinOp OP_AND (Var (V_TEMP 0x35b000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35b300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35b100))) $;
	Move (V_TEMP 0x35b400) (BinOp OP_LSHIFT (Var (V_TEMP 0x35b300)) (Word 0x18 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35b200)) (Var (V_TEMP 0x35b400))) $;
	Move (V_TEMP 0x35b800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfdffffff 32)) $;
	Move (V_TEMP 0x35b500) (BinOp OP_RSHIFT (Var R_YMM4) (Word 207 256)) $;
	Move (V_TEMP 0x35b600) (Extract 7 0 (Var (V_TEMP 0x35b500))) $;
	Move (V_TEMP 0x35b700) (BinOp OP_AND (Var (V_TEMP 0x35b600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35b900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35b700))) $;
	Move (V_TEMP 0x35ba00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35b900)) (Word 0x19 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35b800)) (Var (V_TEMP 0x35ba00))) $;
	Move (V_TEMP 0x35be00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfbffffff 32)) $;
	Move (V_TEMP 0x35bb00) (BinOp OP_RSHIFT (Var R_YMM4) (Word 215 256)) $;
	Move (V_TEMP 0x35bc00) (Extract 7 0 (Var (V_TEMP 0x35bb00))) $;
	Move (V_TEMP 0x35bd00) (BinOp OP_AND (Var (V_TEMP 0x35bc00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35bf00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35bd00))) $;
	Move (V_TEMP 0x35c000) (BinOp OP_LSHIFT (Var (V_TEMP 0x35bf00)) (Word 0x1a 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35be00)) (Var (V_TEMP 0x35c000))) $;
	Move (V_TEMP 0x35c400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xf7ffffff 32)) $;
	Move (V_TEMP 0x35c100) (BinOp OP_RSHIFT (Var R_YMM4) (Word 223 256)) $;
	Move (V_TEMP 0x35c200) (Extract 7 0 (Var (V_TEMP 0x35c100))) $;
	Move (V_TEMP 0x35c300) (BinOp OP_AND (Var (V_TEMP 0x35c200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35c500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35c300))) $;
	Move (V_TEMP 0x35c600) (BinOp OP_LSHIFT (Var (V_TEMP 0x35c500)) (Word 0x1b 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35c400)) (Var (V_TEMP 0x35c600))) $;
	Move (V_TEMP 0x35ca00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xefffffff 32)) $;
	Move (V_TEMP 0x35c700) (BinOp OP_RSHIFT (Var R_YMM4) (Word 231 256)) $;
	Move (V_TEMP 0x35c800) (Extract 7 0 (Var (V_TEMP 0x35c700))) $;
	Move (V_TEMP 0x35c900) (BinOp OP_AND (Var (V_TEMP 0x35c800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35cb00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35c900))) $;
	Move (V_TEMP 0x35cc00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35cb00)) (Word 0x1c 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35ca00)) (Var (V_TEMP 0x35cc00))) $;
	Move (V_TEMP 0x35d000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xdfffffff 32)) $;
	Move (V_TEMP 0x35cd00) (BinOp OP_RSHIFT (Var R_YMM4) (Word 239 256)) $;
	Move (V_TEMP 0x35ce00) (Extract 7 0 (Var (V_TEMP 0x35cd00))) $;
	Move (V_TEMP 0x35cf00) (BinOp OP_AND (Var (V_TEMP 0x35ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35d100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35cf00))) $;
	Move (V_TEMP 0x35d200) (BinOp OP_LSHIFT (Var (V_TEMP 0x35d100)) (Word 0x1d 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35d000)) (Var (V_TEMP 0x35d200))) $;
	Move (V_TEMP 0x35d600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xbfffffff 32)) $;
	Move (V_TEMP 0x35d300) (BinOp OP_RSHIFT (Var R_YMM4) (Word 247 256)) $;
	Move (V_TEMP 0x35d400) (Extract 7 0 (Var (V_TEMP 0x35d300))) $;
	Move (V_TEMP 0x35d500) (BinOp OP_AND (Var (V_TEMP 0x35d400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35d700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35d500))) $;
	Move (V_TEMP 0x35d800) (BinOp OP_LSHIFT (Var (V_TEMP 0x35d700)) (Word 0x1e 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35d600)) (Var (V_TEMP 0x35d800))) $;
	Move (V_TEMP 0x35dc00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0x7fffffff 32)) $;
	Move (V_TEMP 0x35d900) (BinOp OP_RSHIFT (Var R_YMM4) (Word 255 256)) $;
	Move (V_TEMP 0x35da00) (Extract 7 0 (Var (V_TEMP 0x35d900))) $;
	Move (V_TEMP 0x35db00) (BinOp OP_AND (Var (V_TEMP 0x35da00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35dd00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35db00))) $;
	Move (V_TEMP 0x35de00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35dd00)) (Word 0x1f 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35dc00)) (Var (V_TEMP 0x35de00))) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029bf93: INC ECX *)
(*    2736019: INC ECX *)
| 0x29bf93 => Some (2,
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RCX)) (Word 0x1 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RCX)) (Word 0x1 32))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029bf95: JNZ 0x0029c07b *)
(*    2736021: JNZ 0x0029c07b *)
| 0x29bf95 => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29c07b 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029bf9b: CMP RDX,0x100 *)
(*    2736027: CMP RDX,0x100 *)
| 0x29bf9b => Some (7,
	Move (V_TEMP 0x7cb00) (Var R_RDX) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7cb00)) (Word 0x100 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7cb00)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7cb00)) (Word 0x100 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7cb00)) (Word 0x100 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x100 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7cd00) (BinOp OP_MINUS (Var (V_TEMP 0x7cb00)) (Word 0x100 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7cd00)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7cd00)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7cd00)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029bfa2: JA 0x0029c090 *)
(*    2736034: JA 0x0029c090 *)
| 0x29bfa2 => Some (6,
	Move (V_TEMP 0x25200) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x25400) (BinOp OP_XOR (Var (V_TEMP 0x25200)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25400))) (
		Jmp (Word 0x29c090 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029bfa8: VMOVDQU YMM1,ymmword ptr [RSI + RDX*0x1 + -0x80] *)
(*    2736040: VMOVDQU YMM1,ymmword ptr [RSI + RDX*0x1 + -0x80] *)
| 0x29bfa8 => Some (6,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffff80 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 32) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd800))))
)

(* 0x0029bfae: VMOVDQU YMM2,ymmword ptr [RSI + RDX*0x1 + -0x60] *)
(*    2736046: VMOVDQU YMM2,ymmword ptr [RSI + RDX*0x1 + -0x60] *)
| 0x29bfae => Some (6,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffa0 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 32) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd800))))
)

(* 0x0029bfb4: LEA RDI,[RDI + RDX*0x1 + -0x80] *)
(*    2736052: LEA RDI,[RDI + RDX*0x1 + -0x80] *)
| 0x29bfb4 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffff80 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move R_RDI (Var (V_TEMP 0xa100))
)

(* 0x0029bfb9: LEA RSI,[RSI + RDX*0x1 + -0x80] *)
(*    2736057: LEA RSI,[RSI + RDX*0x1 + -0x80] *)
| 0x29bfb9 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffff80 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move R_RSI (Var (V_TEMP 0xa100))
)

(* 0x0029bfbe: VPCMPEQB YMM1,YMM1,ymmword ptr [RDI] *)
(*    2736062: VPCMPEQB YMM1,YMM1,ymmword ptr [RDI] *)
| 0x29bfbe => Some (4,
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var R_RDI) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM1)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM1)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM1)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM1)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM1)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM1)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM1)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM1)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM1)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM1)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM1)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM1)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM1)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM1)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM1)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM1)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM1)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM1)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM1)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM1)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM1)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM1)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM1)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM1)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM1)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM1)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM1)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM1)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM1)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM1)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM1)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM1)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029bfc2: VPCMPEQB YMM2,YMM2,ymmword ptr [RDI + 0x20] *)
(*    2736066: VPCMPEQB YMM2,YMM2,ymmword ptr [RDI + 0x20] *)
| 0x29bfc2 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM2)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM2)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM2)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM2)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM2)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM2)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM2)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM2)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM2)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM2)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM2)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM2)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM2)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM2)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM2)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM2)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM2)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM2)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM2)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM2)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM2)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM2)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM2)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM2)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM2)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM2)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM2)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM2)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM2)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM2)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM2)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM2)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029bfc7: VMOVDQU YMM3,ymmword ptr [RSI + 0x40] *)
(*    2736071: VMOVDQU YMM3,ymmword ptr [RSI + 0x40] *)
| 0x29bfc7 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x40 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move R_YMM3 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd800))))
)

(* 0x0029bfcc: VPCMPEQB YMM3,YMM3,ymmword ptr [RDI + 0x40] *)
(*    2736076: VPCMPEQB YMM3,YMM3,ymmword ptr [RDI + 0x40] *)
| 0x29bfcc => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x40 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM3)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM3)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM3)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM3)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM3)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM3)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM3)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM3)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM3)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM3)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM3)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM3)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM3)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM3)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM3)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM3)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM3)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM3)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM3)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM3)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM3)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM3)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM3)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM3)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM3)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM3)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM3)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM3)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM3)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM3)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM3)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM3)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM3 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029bfd1: VMOVDQU YMM4,ymmword ptr [RSI + 0x60] *)
(*    2736081: VMOVDQU YMM4,ymmword ptr [RSI + 0x60] *)
| 0x29bfd1 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x60 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move R_YMM4 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd800))))
)

(* 0x0029bfd6: VPCMPEQB YMM4,YMM4,ymmword ptr [RDI + 0x60] *)
(*    2736086: VPCMPEQB YMM4,YMM4,ymmword ptr [RDI + 0x60] *)
| 0x29bfd6 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x60 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM4)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM4)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM4)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM4)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM4)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM4)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM4)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM4)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM4)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM4)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM4)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM4)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM4)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM4)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM4)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM4)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM4)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM4)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM4)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM4)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM4)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM4)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM4)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM4)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM4)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM4)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM4)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM4)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM4)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM4)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM4)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM4)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM4 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029bfdb: VPAND YMM5,YMM2,YMM1 *)
(*    2736091: VPAND YMM5,YMM2,YMM1 *)
| 0x29bfdb => Some (4,
	Move (V_TEMP 0x288300) (BinOp OP_AND (Var R_YMM2) (Var R_YMM1)) $;
	Move R_YMM5 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x288300))))
)

(* 0x0029bfdf: VPAND YMM6,YMM4,YMM3 *)
(*    2736095: VPAND YMM6,YMM4,YMM3 *)
| 0x29bfdf => Some (4,
	Move (V_TEMP 0x288300) (BinOp OP_AND (Var R_YMM4) (Var R_YMM3)) $;
	Move R_YMM6 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x288300))))
)

(* 0x0029bfe3: VPAND YMM7,YMM6,YMM5 *)
(*    2736099: VPAND YMM7,YMM6,YMM5 *)
| 0x29bfe3 => Some (4,
	Move (V_TEMP 0x288300) (BinOp OP_AND (Var R_YMM6) (Var R_YMM5)) $;
	Move R_YMM7 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x288300))))
)

(* 0x0029bfe7: VPMOVMSKB ECX,YMM7 *)
(*    2736103: VPMOVMSKB ECX,YMM7 *)
| 0x29bfe7 => Some (4,
	Move (V_TEMP 0x351f00) (Word 0x0 32) $;
	Move (V_TEMP 0x352300) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffe 32)) $;
	Move (V_TEMP 0x352000) (BinOp OP_RSHIFT (Var R_YMM7) (Word 7 256)) $;
	Move (V_TEMP 0x352100) (Extract 7 0 (Var (V_TEMP 0x352000))) $;
	Move (V_TEMP 0x352200) (BinOp OP_AND (Var (V_TEMP 0x352100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352200))) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352300)) (Var (V_TEMP 0x352400))) $;
	Move (V_TEMP 0x352800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffd 32)) $;
	Move (V_TEMP 0x352500) (BinOp OP_RSHIFT (Var R_YMM7) (Word 15 256)) $;
	Move (V_TEMP 0x352600) (Extract 7 0 (Var (V_TEMP 0x352500))) $;
	Move (V_TEMP 0x352700) (BinOp OP_AND (Var (V_TEMP 0x352600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352700))) $;
	Move (V_TEMP 0x352a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x352900)) (Word 0x1 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352800)) (Var (V_TEMP 0x352a00))) $;
	Move (V_TEMP 0x352e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffb 32)) $;
	Move (V_TEMP 0x352b00) (BinOp OP_RSHIFT (Var R_YMM7) (Word 23 256)) $;
	Move (V_TEMP 0x352c00) (Extract 7 0 (Var (V_TEMP 0x352b00))) $;
	Move (V_TEMP 0x352d00) (BinOp OP_AND (Var (V_TEMP 0x352c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352d00))) $;
	Move (V_TEMP 0x353000) (BinOp OP_LSHIFT (Var (V_TEMP 0x352f00)) (Word 0x2 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352e00)) (Var (V_TEMP 0x353000))) $;
	Move (V_TEMP 0x353400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffff7 32)) $;
	Move (V_TEMP 0x353100) (BinOp OP_RSHIFT (Var R_YMM7) (Word 31 256)) $;
	Move (V_TEMP 0x353200) (Extract 7 0 (Var (V_TEMP 0x353100))) $;
	Move (V_TEMP 0x353300) (BinOp OP_AND (Var (V_TEMP 0x353200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x353500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353300))) $;
	Move (V_TEMP 0x353600) (BinOp OP_LSHIFT (Var (V_TEMP 0x353500)) (Word 0x3 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x353400)) (Var (V_TEMP 0x353600))) $;
	Move (V_TEMP 0x353a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffef 32)) $;
	Move (V_TEMP 0x353700) (BinOp OP_RSHIFT (Var R_YMM7) (Word 39 256)) $;
	Move (V_TEMP 0x353800) (Extract 7 0 (Var (V_TEMP 0x353700))) $;
	Move (V_TEMP 0x353900) (BinOp OP_AND (Var (V_TEMP 0x353800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x353b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353900))) $;
	Move (V_TEMP 0x353c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x353b00)) (Word 0x4 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x353a00)) (Var (V_TEMP 0x353c00))) $;
	Move (V_TEMP 0x354000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffdf 32)) $;
	Move (V_TEMP 0x353d00) (BinOp OP_RSHIFT (Var R_YMM7) (Word 47 256)) $;
	Move (V_TEMP 0x353e00) (Extract 7 0 (Var (V_TEMP 0x353d00))) $;
	Move (V_TEMP 0x353f00) (BinOp OP_AND (Var (V_TEMP 0x353e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353f00))) $;
	Move (V_TEMP 0x354200) (BinOp OP_LSHIFT (Var (V_TEMP 0x354100)) (Word 0x5 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354000)) (Var (V_TEMP 0x354200))) $;
	Move (V_TEMP 0x354600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffbf 32)) $;
	Move (V_TEMP 0x354300) (BinOp OP_RSHIFT (Var R_YMM7) (Word 55 256)) $;
	Move (V_TEMP 0x354400) (Extract 7 0 (Var (V_TEMP 0x354300))) $;
	Move (V_TEMP 0x354500) (BinOp OP_AND (Var (V_TEMP 0x354400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x354500))) $;
	Move (V_TEMP 0x354800) (BinOp OP_LSHIFT (Var (V_TEMP 0x354700)) (Word 0x6 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354600)) (Var (V_TEMP 0x354800))) $;
	Move (V_TEMP 0x354c00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffff7f 32)) $;
	Move (V_TEMP 0x354900) (BinOp OP_RSHIFT (Var R_YMM7) (Word 63 256)) $;
	Move (V_TEMP 0x354a00) (Extract 7 0 (Var (V_TEMP 0x354900))) $;
	Move (V_TEMP 0x354b00) (BinOp OP_AND (Var (V_TEMP 0x354a00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354d00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x354b00))) $;
	Move (V_TEMP 0x354e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x354d00)) (Word 0x7 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354c00)) (Var (V_TEMP 0x354e00))) $;
	Move (V_TEMP 0x355200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffeff 32)) $;
	Move (V_TEMP 0x354f00) (BinOp OP_RSHIFT (Var R_YMM7) (Word 71 256)) $;
	Move (V_TEMP 0x355000) (Extract 7 0 (Var (V_TEMP 0x354f00))) $;
	Move (V_TEMP 0x355100) (BinOp OP_AND (Var (V_TEMP 0x355000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355100))) $;
	Move (V_TEMP 0x355400) (BinOp OP_LSHIFT (Var (V_TEMP 0x355300)) (Word 0x8 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355200)) (Var (V_TEMP 0x355400))) $;
	Move (V_TEMP 0x355800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffdff 32)) $;
	Move (V_TEMP 0x355500) (BinOp OP_RSHIFT (Var R_YMM7) (Word 79 256)) $;
	Move (V_TEMP 0x355600) (Extract 7 0 (Var (V_TEMP 0x355500))) $;
	Move (V_TEMP 0x355700) (BinOp OP_AND (Var (V_TEMP 0x355600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355700))) $;
	Move (V_TEMP 0x355a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x355900)) (Word 0x9 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355800)) (Var (V_TEMP 0x355a00))) $;
	Move (V_TEMP 0x355e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffbff 32)) $;
	Move (V_TEMP 0x355b00) (BinOp OP_RSHIFT (Var R_YMM7) (Word 87 256)) $;
	Move (V_TEMP 0x355c00) (Extract 7 0 (Var (V_TEMP 0x355b00))) $;
	Move (V_TEMP 0x355d00) (BinOp OP_AND (Var (V_TEMP 0x355c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355d00))) $;
	Move (V_TEMP 0x356000) (BinOp OP_LSHIFT (Var (V_TEMP 0x355f00)) (Word 0xa 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355e00)) (Var (V_TEMP 0x356000))) $;
	Move (V_TEMP 0x356400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffff7ff 32)) $;
	Move (V_TEMP 0x356100) (BinOp OP_RSHIFT (Var R_YMM7) (Word 95 256)) $;
	Move (V_TEMP 0x356200) (Extract 7 0 (Var (V_TEMP 0x356100))) $;
	Move (V_TEMP 0x356300) (BinOp OP_AND (Var (V_TEMP 0x356200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x356500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356300))) $;
	Move (V_TEMP 0x356600) (BinOp OP_LSHIFT (Var (V_TEMP 0x356500)) (Word 0xb 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x356400)) (Var (V_TEMP 0x356600))) $;
	Move (V_TEMP 0x356a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffefff 32)) $;
	Move (V_TEMP 0x356700) (BinOp OP_RSHIFT (Var R_YMM7) (Word 103 256)) $;
	Move (V_TEMP 0x356800) (Extract 7 0 (Var (V_TEMP 0x356700))) $;
	Move (V_TEMP 0x356900) (BinOp OP_AND (Var (V_TEMP 0x356800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x356b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356900))) $;
	Move (V_TEMP 0x356c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x356b00)) (Word 0xc 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x356a00)) (Var (V_TEMP 0x356c00))) $;
	Move (V_TEMP 0x357000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffdfff 32)) $;
	Move (V_TEMP 0x356d00) (BinOp OP_RSHIFT (Var R_YMM7) (Word 111 256)) $;
	Move (V_TEMP 0x356e00) (Extract 7 0 (Var (V_TEMP 0x356d00))) $;
	Move (V_TEMP 0x356f00) (BinOp OP_AND (Var (V_TEMP 0x356e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356f00))) $;
	Move (V_TEMP 0x357200) (BinOp OP_LSHIFT (Var (V_TEMP 0x357100)) (Word 0xd 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357000)) (Var (V_TEMP 0x357200))) $;
	Move (V_TEMP 0x357600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffbfff 32)) $;
	Move (V_TEMP 0x357300) (BinOp OP_RSHIFT (Var R_YMM7) (Word 119 256)) $;
	Move (V_TEMP 0x357400) (Extract 7 0 (Var (V_TEMP 0x357300))) $;
	Move (V_TEMP 0x357500) (BinOp OP_AND (Var (V_TEMP 0x357400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x357500))) $;
	Move (V_TEMP 0x357800) (BinOp OP_LSHIFT (Var (V_TEMP 0x357700)) (Word 0xe 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357600)) (Var (V_TEMP 0x357800))) $;
	Move (V_TEMP 0x357c00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffff7fff 32)) $;
	Move (V_TEMP 0x357900) (BinOp OP_RSHIFT (Var R_YMM7) (Word 127 256)) $;
	Move (V_TEMP 0x357a00) (Extract 7 0 (Var (V_TEMP 0x357900))) $;
	Move (V_TEMP 0x357b00) (BinOp OP_AND (Var (V_TEMP 0x357a00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357d00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x357b00))) $;
	Move (V_TEMP 0x357e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x357d00)) (Word 0xf 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357c00)) (Var (V_TEMP 0x357e00))) $;
	Move (V_TEMP 0x358200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffeffff 32)) $;
	Move (V_TEMP 0x357f00) (BinOp OP_RSHIFT (Var R_YMM7) (Word 135 256)) $;
	Move (V_TEMP 0x358000) (Extract 7 0 (Var (V_TEMP 0x357f00))) $;
	Move (V_TEMP 0x358100) (BinOp OP_AND (Var (V_TEMP 0x358000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358100))) $;
	Move (V_TEMP 0x358400) (BinOp OP_LSHIFT (Var (V_TEMP 0x358300)) (Word 0x10 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358200)) (Var (V_TEMP 0x358400))) $;
	Move (V_TEMP 0x358800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffdffff 32)) $;
	Move (V_TEMP 0x358500) (BinOp OP_RSHIFT (Var R_YMM7) (Word 143 256)) $;
	Move (V_TEMP 0x358600) (Extract 7 0 (Var (V_TEMP 0x358500))) $;
	Move (V_TEMP 0x358700) (BinOp OP_AND (Var (V_TEMP 0x358600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358700))) $;
	Move (V_TEMP 0x358a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x358900)) (Word 0x11 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358800)) (Var (V_TEMP 0x358a00))) $;
	Move (V_TEMP 0x358e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffbffff 32)) $;
	Move (V_TEMP 0x358b00) (BinOp OP_RSHIFT (Var R_YMM7) (Word 151 256)) $;
	Move (V_TEMP 0x358c00) (Extract 7 0 (Var (V_TEMP 0x358b00))) $;
	Move (V_TEMP 0x358d00) (BinOp OP_AND (Var (V_TEMP 0x358c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358d00))) $;
	Move (V_TEMP 0x359000) (BinOp OP_LSHIFT (Var (V_TEMP 0x358f00)) (Word 0x12 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358e00)) (Var (V_TEMP 0x359000))) $;
	Move (V_TEMP 0x359400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfff7ffff 32)) $;
	Move (V_TEMP 0x359100) (BinOp OP_RSHIFT (Var R_YMM7) (Word 159 256)) $;
	Move (V_TEMP 0x359200) (Extract 7 0 (Var (V_TEMP 0x359100))) $;
	Move (V_TEMP 0x359300) (BinOp OP_AND (Var (V_TEMP 0x359200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x359500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359300))) $;
	Move (V_TEMP 0x359600) (BinOp OP_LSHIFT (Var (V_TEMP 0x359500)) (Word 0x13 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x359400)) (Var (V_TEMP 0x359600))) $;
	Move (V_TEMP 0x359a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffefffff 32)) $;
	Move (V_TEMP 0x359700) (BinOp OP_RSHIFT (Var R_YMM7) (Word 167 256)) $;
	Move (V_TEMP 0x359800) (Extract 7 0 (Var (V_TEMP 0x359700))) $;
	Move (V_TEMP 0x359900) (BinOp OP_AND (Var (V_TEMP 0x359800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x359b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359900))) $;
	Move (V_TEMP 0x359c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x359b00)) (Word 0x14 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x359a00)) (Var (V_TEMP 0x359c00))) $;
	Move (V_TEMP 0x35a000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffdfffff 32)) $;
	Move (V_TEMP 0x359d00) (BinOp OP_RSHIFT (Var R_YMM7) (Word 175 256)) $;
	Move (V_TEMP 0x359e00) (Extract 7 0 (Var (V_TEMP 0x359d00))) $;
	Move (V_TEMP 0x359f00) (BinOp OP_AND (Var (V_TEMP 0x359e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35a100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359f00))) $;
	Move (V_TEMP 0x35a200) (BinOp OP_LSHIFT (Var (V_TEMP 0x35a100)) (Word 0x15 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35a000)) (Var (V_TEMP 0x35a200))) $;
	Move (V_TEMP 0x35a600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffbfffff 32)) $;
	Move (V_TEMP 0x35a300) (BinOp OP_RSHIFT (Var R_YMM7) (Word 183 256)) $;
	Move (V_TEMP 0x35a400) (Extract 7 0 (Var (V_TEMP 0x35a300))) $;
	Move (V_TEMP 0x35a500) (BinOp OP_AND (Var (V_TEMP 0x35a400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35a700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35a500))) $;
	Move (V_TEMP 0x35a800) (BinOp OP_LSHIFT (Var (V_TEMP 0x35a700)) (Word 0x16 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35a600)) (Var (V_TEMP 0x35a800))) $;
	Move (V_TEMP 0x35ac00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xff7fffff 32)) $;
	Move (V_TEMP 0x35a900) (BinOp OP_RSHIFT (Var R_YMM7) (Word 191 256)) $;
	Move (V_TEMP 0x35aa00) (Extract 7 0 (Var (V_TEMP 0x35a900))) $;
	Move (V_TEMP 0x35ab00) (BinOp OP_AND (Var (V_TEMP 0x35aa00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35ad00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35ab00))) $;
	Move (V_TEMP 0x35ae00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35ad00)) (Word 0x17 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35ac00)) (Var (V_TEMP 0x35ae00))) $;
	Move (V_TEMP 0x35b200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfeffffff 32)) $;
	Move (V_TEMP 0x35af00) (BinOp OP_RSHIFT (Var R_YMM7) (Word 199 256)) $;
	Move (V_TEMP 0x35b000) (Extract 7 0 (Var (V_TEMP 0x35af00))) $;
	Move (V_TEMP 0x35b100) (BinOp OP_AND (Var (V_TEMP 0x35b000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35b300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35b100))) $;
	Move (V_TEMP 0x35b400) (BinOp OP_LSHIFT (Var (V_TEMP 0x35b300)) (Word 0x18 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35b200)) (Var (V_TEMP 0x35b400))) $;
	Move (V_TEMP 0x35b800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfdffffff 32)) $;
	Move (V_TEMP 0x35b500) (BinOp OP_RSHIFT (Var R_YMM7) (Word 207 256)) $;
	Move (V_TEMP 0x35b600) (Extract 7 0 (Var (V_TEMP 0x35b500))) $;
	Move (V_TEMP 0x35b700) (BinOp OP_AND (Var (V_TEMP 0x35b600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35b900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35b700))) $;
	Move (V_TEMP 0x35ba00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35b900)) (Word 0x19 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35b800)) (Var (V_TEMP 0x35ba00))) $;
	Move (V_TEMP 0x35be00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfbffffff 32)) $;
	Move (V_TEMP 0x35bb00) (BinOp OP_RSHIFT (Var R_YMM7) (Word 215 256)) $;
	Move (V_TEMP 0x35bc00) (Extract 7 0 (Var (V_TEMP 0x35bb00))) $;
	Move (V_TEMP 0x35bd00) (BinOp OP_AND (Var (V_TEMP 0x35bc00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35bf00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35bd00))) $;
	Move (V_TEMP 0x35c000) (BinOp OP_LSHIFT (Var (V_TEMP 0x35bf00)) (Word 0x1a 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35be00)) (Var (V_TEMP 0x35c000))) $;
	Move (V_TEMP 0x35c400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xf7ffffff 32)) $;
	Move (V_TEMP 0x35c100) (BinOp OP_RSHIFT (Var R_YMM7) (Word 223 256)) $;
	Move (V_TEMP 0x35c200) (Extract 7 0 (Var (V_TEMP 0x35c100))) $;
	Move (V_TEMP 0x35c300) (BinOp OP_AND (Var (V_TEMP 0x35c200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35c500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35c300))) $;
	Move (V_TEMP 0x35c600) (BinOp OP_LSHIFT (Var (V_TEMP 0x35c500)) (Word 0x1b 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35c400)) (Var (V_TEMP 0x35c600))) $;
	Move (V_TEMP 0x35ca00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xefffffff 32)) $;
	Move (V_TEMP 0x35c700) (BinOp OP_RSHIFT (Var R_YMM7) (Word 231 256)) $;
	Move (V_TEMP 0x35c800) (Extract 7 0 (Var (V_TEMP 0x35c700))) $;
	Move (V_TEMP 0x35c900) (BinOp OP_AND (Var (V_TEMP 0x35c800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35cb00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35c900))) $;
	Move (V_TEMP 0x35cc00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35cb00)) (Word 0x1c 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35ca00)) (Var (V_TEMP 0x35cc00))) $;
	Move (V_TEMP 0x35d000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xdfffffff 32)) $;
	Move (V_TEMP 0x35cd00) (BinOp OP_RSHIFT (Var R_YMM7) (Word 239 256)) $;
	Move (V_TEMP 0x35ce00) (Extract 7 0 (Var (V_TEMP 0x35cd00))) $;
	Move (V_TEMP 0x35cf00) (BinOp OP_AND (Var (V_TEMP 0x35ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35d100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35cf00))) $;
	Move (V_TEMP 0x35d200) (BinOp OP_LSHIFT (Var (V_TEMP 0x35d100)) (Word 0x1d 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35d000)) (Var (V_TEMP 0x35d200))) $;
	Move (V_TEMP 0x35d600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xbfffffff 32)) $;
	Move (V_TEMP 0x35d300) (BinOp OP_RSHIFT (Var R_YMM7) (Word 247 256)) $;
	Move (V_TEMP 0x35d400) (Extract 7 0 (Var (V_TEMP 0x35d300))) $;
	Move (V_TEMP 0x35d500) (BinOp OP_AND (Var (V_TEMP 0x35d400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35d700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35d500))) $;
	Move (V_TEMP 0x35d800) (BinOp OP_LSHIFT (Var (V_TEMP 0x35d700)) (Word 0x1e 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35d600)) (Var (V_TEMP 0x35d800))) $;
	Move (V_TEMP 0x35dc00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0x7fffffff 32)) $;
	Move (V_TEMP 0x35d900) (BinOp OP_RSHIFT (Var R_YMM7) (Word 255 256)) $;
	Move (V_TEMP 0x35da00) (Extract 7 0 (Var (V_TEMP 0x35d900))) $;
	Move (V_TEMP 0x35db00) (BinOp OP_AND (Var (V_TEMP 0x35da00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35dd00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35db00))) $;
	Move (V_TEMP 0x35de00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35dd00)) (Word 0x1f 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35dc00)) (Var (V_TEMP 0x35de00))) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029bfeb: INC ECX *)
(*    2736107: INC ECX *)
| 0x29bfeb => Some (2,
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RCX)) (Word 0x1 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RCX)) (Word 0x1 32))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029bfed: JNZ 0x0029c063 *)
(*    2736109: JNZ 0x0029c063 *)
| 0x29bfed => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29c063 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029bfef: VZEROUPPER *)
(*    2736111: VZEROUPPER *)
| 0x29bfef => Some (3,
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

(* 0x0029bff2: RET *)
(*    2736114: RET *)
| 0x29bff2 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029c000: TZCNT EAX,EAX *)
(*    2736128: TZCNT EAX,EAX *)
| 0x29c000 => Some (4,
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

(* 0x0029c004: MOVZX ECX,byte ptr [RSI + RAX*0x1] *)
(*    2736132: MOVZX ECX,byte ptr [RSI + RAX*0x1] *)
| 0x29c004 => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RSI) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 1) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029c008: MOVZX EAX,byte ptr [RDI + RAX*0x1] *)
(*    2736136: MOVZX EAX,byte ptr [RDI + RAX*0x1] *)
| 0x29c008 => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RDI) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 1) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029c00c: SUB EAX,ECX *)
(*    2736140: SUB EAX,ECX *)
| 0x29c00c => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c00e: VZEROUPPER *)
(*    2736142: VZEROUPPER *)
| 0x29c00e => Some (3,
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

(* 0x0029c011: RET *)
(*    2736145: RET *)
| 0x29c011 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029c020: TZCNT EAX,EAX *)
(*    2736160: TZCNT EAX,EAX *)
| 0x29c020 => Some (4,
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

(* 0x0029c024: MOVZX ECX,byte ptr [RSI + RAX*0x1 + 0x20] *)
(*    2736164: MOVZX ECX,byte ptr [RSI + RAX*0x1 + 0x20] *)
| 0x29c024 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x20 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029c029: MOVZX EAX,byte ptr [RDI + RAX*0x1 + 0x20] *)
(*    2736169: MOVZX EAX,byte ptr [RDI + RAX*0x1 + 0x20] *)
| 0x29c029 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x20 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029c02e: SUB EAX,ECX *)
(*    2736174: SUB EAX,ECX *)
| 0x29c02e => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c030: VZEROUPPER *)
(*    2736176: VZEROUPPER *)
| 0x29c030 => Some (3,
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

(* 0x0029c033: RET *)
(*    2736179: RET *)
| 0x29c033 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029c040: TZCNT EAX,EAX *)
(*    2736192: TZCNT EAX,EAX *)
| 0x29c040 => Some (4,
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

(* 0x0029c044: MOVZX ECX,byte ptr [RSI + RAX*0x1 + 0x40] *)
(*    2736196: MOVZX ECX,byte ptr [RSI + RAX*0x1 + 0x40] *)
| 0x29c044 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x40 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029c049: MOVZX EAX,byte ptr [RDI + RAX*0x1 + 0x40] *)
(*    2736201: MOVZX EAX,byte ptr [RDI + RAX*0x1 + 0x40] *)
| 0x29c049 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x40 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029c04e: SUB EAX,ECX *)
(*    2736206: SUB EAX,ECX *)
| 0x29c04e => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c050: VZEROUPPER *)
(*    2736208: VZEROUPPER *)
| 0x29c050 => Some (3,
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

(* 0x0029c053: RET *)
(*    2736211: RET *)
| 0x29c053 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029c060: ADD RSI,RDI *)
(*    2736224: ADD RSI,RDI *)
| 0x29c060 => Some (3,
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

(* 0x0029c063: VPMOVMSKB EAX,YMM1 *)
(*    2736227: VPMOVMSKB EAX,YMM1 *)
| 0x29c063 => Some (4,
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

(* 0x0029c067: INC EAX *)
(*    2736231: INC EAX *)
| 0x29c067 => Some (2,
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0x1 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0x1 32))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c069: JNZ 0x0029c000 *)
(*    2736233: JNZ 0x0029c000 *)
| 0x29c069 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29c000 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029c06b: VPMOVMSKB EAX,YMM2 *)
(*    2736235: VPMOVMSKB EAX,YMM2 *)
| 0x29c06b => Some (4,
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

(* 0x0029c06f: INC EAX *)
(*    2736239: INC EAX *)
| 0x29c06f => Some (2,
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0x1 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0x1 32))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c071: JNZ 0x0029c020 *)
(*    2736241: JNZ 0x0029c020 *)
| 0x29c071 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29c020 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029c073: VPMOVMSKB EAX,YMM3 *)
(*    2736243: VPMOVMSKB EAX,YMM3 *)
| 0x29c073 => Some (4,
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

(* 0x0029c077: INC EAX *)
(*    2736247: INC EAX *)
| 0x29c077 => Some (2,
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0x1 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0x1 32))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c079: JNZ 0x0029c040 *)
(*    2736249: JNZ 0x0029c040 *)
| 0x29c079 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29c040 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029c07b: TZCNT ECX,ECX *)
(*    2736251: TZCNT ECX,ECX *)
| 0x29c07b => Some (4,
	Move (V_TEMP 0x480200) (Word 0x0 32) $;
	Move (V_TEMP 0x480300) (Extract 31 0 (Var R_RCX)) $;
	Rep (Word 33 32) (
			Move (V_TEMP 0x480200) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND (Var (V_TEMP 0x480300)) (Word 0x1 32))) (Word 0x0 32))))) (Var (V_TEMP 0x480200)) (BinOp OP_PLUS (Var (V_TEMP 0x480200)) (Word 0x1 32))) $;
			Move (V_TEMP 0x480300) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND (Var (V_TEMP 0x480300)) (Word 0x1 32))) (Word 0x0 32))))) (Var (V_TEMP 0x480300)) (BinOp OP_OR ((BinOp OP_RSHIFT (Var (V_TEMP 0x480300)) (Word 0x1 32))) (Word 0x80000000 32)))
		) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x480200)) (Word 0x0 32)))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Var (V_TEMP 0x480200))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029c07f: MOVZX EAX,byte ptr [RDI + RCX*0x1 + 0x60] *)
(*    2736255: MOVZX EAX,byte ptr [RDI + RCX*0x1 + 0x60] *)
| 0x29c07f => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x60 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RCX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029c084: MOVZX ECX,byte ptr [RSI + RCX*0x1 + 0x60] *)
(*    2736260: MOVZX ECX,byte ptr [RSI + RCX*0x1 + 0x60] *)
| 0x29c084 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x60 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RCX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029c089: SUB EAX,ECX *)
(*    2736265: SUB EAX,ECX *)
| 0x29c089 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c08b: VZEROUPPER *)
(*    2736267: VZEROUPPER *)
| 0x29c08b => Some (3,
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

(* 0x0029c08e: RET *)
(*    2736270: RET *)
| 0x29c08e => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029c090: LEA RDX,[RDI + RDX*0x1 + -0x80] *)
(*    2736272: LEA RDX,[RDI + RDX*0x1 + -0x80] *)
| 0x29c090 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffff80 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move R_RDX (Var (V_TEMP 0xa100))
)

(* 0x0029c095: SUB RSI,RDI *)
(*    2736277: SUB RSI,RDI *)
| 0x29c095 => Some (3,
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

(* 0x0029c098: AND RDI,-0x20 *)
(*    2736280: AND RDI,-0x20 *)
| 0x29c098 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RDI (BinOp OP_AND (Var R_RDI) (Word 0xffffffffffffffe0 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c09c: SUB RDI,-0x80 *)
(*    2736284: SUB RDI,-0x80 *)
| 0x29c09c => Some (4,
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

(* 0x0029c0a0: VMOVDQU YMM1,ymmword ptr [RSI + RDI*0x1] *)
(*    2736288: VMOVDQU YMM1,ymmword ptr [RSI + RDI*0x1] *)
| 0x29c0a0 => Some (5,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RDI) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RSI) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 32) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd800))))
)

(* 0x0029c0a5: VPCMPEQB YMM1,YMM1,ymmword ptr [RDI] *)
(*    2736293: VPCMPEQB YMM1,YMM1,ymmword ptr [RDI] *)
| 0x29c0a5 => Some (4,
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var R_RDI) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM1)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM1)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM1)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM1)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM1)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM1)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM1)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM1)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM1)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM1)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM1)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM1)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM1)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM1)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM1)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM1)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM1)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM1)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM1)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM1)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM1)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM1)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM1)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM1)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM1)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM1)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM1)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM1)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM1)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM1)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM1)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM1)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029c0a9: VMOVDQU YMM2,ymmword ptr [RSI + RDI*0x1 + 0x20] *)
(*    2736297: VMOVDQU YMM2,ymmword ptr [RSI + RDI*0x1 + 0x20] *)
| 0x29c0a9 => Some (6,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x20 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDI) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 32) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd800))))
)

(* 0x0029c0af: VPCMPEQB YMM2,YMM2,ymmword ptr [RDI + 0x20] *)
(*    2736303: VPCMPEQB YMM2,YMM2,ymmword ptr [RDI + 0x20] *)
| 0x29c0af => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM2)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM2)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM2)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM2)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM2)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM2)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM2)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM2)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM2)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM2)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM2)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM2)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM2)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM2)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM2)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM2)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM2)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM2)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM2)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM2)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM2)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM2)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM2)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM2)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM2)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM2)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM2)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM2)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM2)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM2)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM2)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM2)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029c0b4: VMOVDQU YMM3,ymmword ptr [RSI + RDI*0x1 + 0x40] *)
(*    2736308: VMOVDQU YMM3,ymmword ptr [RSI + RDI*0x1 + 0x40] *)
| 0x29c0b4 => Some (6,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x40 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDI) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 32) $;
	Move R_YMM3 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd800))))
)

(* 0x0029c0ba: VPCMPEQB YMM3,YMM3,ymmword ptr [RDI + 0x40] *)
(*    2736314: VPCMPEQB YMM3,YMM3,ymmword ptr [RDI + 0x40] *)
| 0x29c0ba => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x40 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM3)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM3)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM3)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM3)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM3)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM3)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM3)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM3)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM3)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM3)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM3)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM3)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM3)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM3)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM3)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM3)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM3)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM3)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM3)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM3)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM3)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM3)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM3)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM3)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM3)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM3)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM3)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM3)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM3)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM3)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM3)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM3)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM3 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029c0bf: VMOVDQU YMM4,ymmword ptr [RSI + RDI*0x1 + 0x60] *)
(*    2736319: VMOVDQU YMM4,ymmword ptr [RSI + RDI*0x1 + 0x60] *)
| 0x29c0bf => Some (6,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x60 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDI) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 32) $;
	Move R_YMM4 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd800))))
)

(* 0x0029c0c5: VPCMPEQB YMM4,YMM4,ymmword ptr [RDI + 0x60] *)
(*    2736325: VPCMPEQB YMM4,YMM4,ymmword ptr [RDI + 0x60] *)
| 0x29c0c5 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x60 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM4)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM4)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM4)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM4)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM4)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM4)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM4)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM4)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM4)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM4)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM4)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM4)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM4)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM4)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM4)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM4)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM4)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM4)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM4)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM4)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM4)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM4)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM4)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM4)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM4)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM4)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM4)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM4)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM4)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM4)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM4)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM4)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM4 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029c0ca: VPAND YMM5,YMM2,YMM1 *)
(*    2736330: VPAND YMM5,YMM2,YMM1 *)
| 0x29c0ca => Some (4,
	Move (V_TEMP 0x288300) (BinOp OP_AND (Var R_YMM2) (Var R_YMM1)) $;
	Move R_YMM5 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x288300))))
)

(* 0x0029c0ce: VPAND YMM6,YMM4,YMM3 *)
(*    2736334: VPAND YMM6,YMM4,YMM3 *)
| 0x29c0ce => Some (4,
	Move (V_TEMP 0x288300) (BinOp OP_AND (Var R_YMM4) (Var R_YMM3)) $;
	Move R_YMM6 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x288300))))
)

(* 0x0029c0d2: VPAND YMM7,YMM6,YMM5 *)
(*    2736338: VPAND YMM7,YMM6,YMM5 *)
| 0x29c0d2 => Some (4,
	Move (V_TEMP 0x288300) (BinOp OP_AND (Var R_YMM6) (Var R_YMM5)) $;
	Move R_YMM7 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x288300))))
)

(* 0x0029c0d6: VPMOVMSKB ECX,YMM7 *)
(*    2736342: VPMOVMSKB ECX,YMM7 *)
| 0x29c0d6 => Some (4,
	Move (V_TEMP 0x351f00) (Word 0x0 32) $;
	Move (V_TEMP 0x352300) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffe 32)) $;
	Move (V_TEMP 0x352000) (BinOp OP_RSHIFT (Var R_YMM7) (Word 7 256)) $;
	Move (V_TEMP 0x352100) (Extract 7 0 (Var (V_TEMP 0x352000))) $;
	Move (V_TEMP 0x352200) (BinOp OP_AND (Var (V_TEMP 0x352100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352200))) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352300)) (Var (V_TEMP 0x352400))) $;
	Move (V_TEMP 0x352800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffd 32)) $;
	Move (V_TEMP 0x352500) (BinOp OP_RSHIFT (Var R_YMM7) (Word 15 256)) $;
	Move (V_TEMP 0x352600) (Extract 7 0 (Var (V_TEMP 0x352500))) $;
	Move (V_TEMP 0x352700) (BinOp OP_AND (Var (V_TEMP 0x352600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352700))) $;
	Move (V_TEMP 0x352a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x352900)) (Word 0x1 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352800)) (Var (V_TEMP 0x352a00))) $;
	Move (V_TEMP 0x352e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffb 32)) $;
	Move (V_TEMP 0x352b00) (BinOp OP_RSHIFT (Var R_YMM7) (Word 23 256)) $;
	Move (V_TEMP 0x352c00) (Extract 7 0 (Var (V_TEMP 0x352b00))) $;
	Move (V_TEMP 0x352d00) (BinOp OP_AND (Var (V_TEMP 0x352c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352d00))) $;
	Move (V_TEMP 0x353000) (BinOp OP_LSHIFT (Var (V_TEMP 0x352f00)) (Word 0x2 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352e00)) (Var (V_TEMP 0x353000))) $;
	Move (V_TEMP 0x353400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffff7 32)) $;
	Move (V_TEMP 0x353100) (BinOp OP_RSHIFT (Var R_YMM7) (Word 31 256)) $;
	Move (V_TEMP 0x353200) (Extract 7 0 (Var (V_TEMP 0x353100))) $;
	Move (V_TEMP 0x353300) (BinOp OP_AND (Var (V_TEMP 0x353200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x353500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353300))) $;
	Move (V_TEMP 0x353600) (BinOp OP_LSHIFT (Var (V_TEMP 0x353500)) (Word 0x3 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x353400)) (Var (V_TEMP 0x353600))) $;
	Move (V_TEMP 0x353a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffef 32)) $;
	Move (V_TEMP 0x353700) (BinOp OP_RSHIFT (Var R_YMM7) (Word 39 256)) $;
	Move (V_TEMP 0x353800) (Extract 7 0 (Var (V_TEMP 0x353700))) $;
	Move (V_TEMP 0x353900) (BinOp OP_AND (Var (V_TEMP 0x353800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x353b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353900))) $;
	Move (V_TEMP 0x353c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x353b00)) (Word 0x4 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x353a00)) (Var (V_TEMP 0x353c00))) $;
	Move (V_TEMP 0x354000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffdf 32)) $;
	Move (V_TEMP 0x353d00) (BinOp OP_RSHIFT (Var R_YMM7) (Word 47 256)) $;
	Move (V_TEMP 0x353e00) (Extract 7 0 (Var (V_TEMP 0x353d00))) $;
	Move (V_TEMP 0x353f00) (BinOp OP_AND (Var (V_TEMP 0x353e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353f00))) $;
	Move (V_TEMP 0x354200) (BinOp OP_LSHIFT (Var (V_TEMP 0x354100)) (Word 0x5 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354000)) (Var (V_TEMP 0x354200))) $;
	Move (V_TEMP 0x354600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffbf 32)) $;
	Move (V_TEMP 0x354300) (BinOp OP_RSHIFT (Var R_YMM7) (Word 55 256)) $;
	Move (V_TEMP 0x354400) (Extract 7 0 (Var (V_TEMP 0x354300))) $;
	Move (V_TEMP 0x354500) (BinOp OP_AND (Var (V_TEMP 0x354400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x354500))) $;
	Move (V_TEMP 0x354800) (BinOp OP_LSHIFT (Var (V_TEMP 0x354700)) (Word 0x6 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354600)) (Var (V_TEMP 0x354800))) $;
	Move (V_TEMP 0x354c00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffff7f 32)) $;
	Move (V_TEMP 0x354900) (BinOp OP_RSHIFT (Var R_YMM7) (Word 63 256)) $;
	Move (V_TEMP 0x354a00) (Extract 7 0 (Var (V_TEMP 0x354900))) $;
	Move (V_TEMP 0x354b00) (BinOp OP_AND (Var (V_TEMP 0x354a00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354d00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x354b00))) $;
	Move (V_TEMP 0x354e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x354d00)) (Word 0x7 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354c00)) (Var (V_TEMP 0x354e00))) $;
	Move (V_TEMP 0x355200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffeff 32)) $;
	Move (V_TEMP 0x354f00) (BinOp OP_RSHIFT (Var R_YMM7) (Word 71 256)) $;
	Move (V_TEMP 0x355000) (Extract 7 0 (Var (V_TEMP 0x354f00))) $;
	Move (V_TEMP 0x355100) (BinOp OP_AND (Var (V_TEMP 0x355000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355100))) $;
	Move (V_TEMP 0x355400) (BinOp OP_LSHIFT (Var (V_TEMP 0x355300)) (Word 0x8 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355200)) (Var (V_TEMP 0x355400))) $;
	Move (V_TEMP 0x355800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffdff 32)) $;
	Move (V_TEMP 0x355500) (BinOp OP_RSHIFT (Var R_YMM7) (Word 79 256)) $;
	Move (V_TEMP 0x355600) (Extract 7 0 (Var (V_TEMP 0x355500))) $;
	Move (V_TEMP 0x355700) (BinOp OP_AND (Var (V_TEMP 0x355600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355700))) $;
	Move (V_TEMP 0x355a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x355900)) (Word 0x9 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355800)) (Var (V_TEMP 0x355a00))) $;
	Move (V_TEMP 0x355e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffbff 32)) $;
	Move (V_TEMP 0x355b00) (BinOp OP_RSHIFT (Var R_YMM7) (Word 87 256)) $;
	Move (V_TEMP 0x355c00) (Extract 7 0 (Var (V_TEMP 0x355b00))) $;
	Move (V_TEMP 0x355d00) (BinOp OP_AND (Var (V_TEMP 0x355c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355d00))) $;
	Move (V_TEMP 0x356000) (BinOp OP_LSHIFT (Var (V_TEMP 0x355f00)) (Word 0xa 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355e00)) (Var (V_TEMP 0x356000))) $;
	Move (V_TEMP 0x356400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffff7ff 32)) $;
	Move (V_TEMP 0x356100) (BinOp OP_RSHIFT (Var R_YMM7) (Word 95 256)) $;
	Move (V_TEMP 0x356200) (Extract 7 0 (Var (V_TEMP 0x356100))) $;
	Move (V_TEMP 0x356300) (BinOp OP_AND (Var (V_TEMP 0x356200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x356500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356300))) $;
	Move (V_TEMP 0x356600) (BinOp OP_LSHIFT (Var (V_TEMP 0x356500)) (Word 0xb 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x356400)) (Var (V_TEMP 0x356600))) $;
	Move (V_TEMP 0x356a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffefff 32)) $;
	Move (V_TEMP 0x356700) (BinOp OP_RSHIFT (Var R_YMM7) (Word 103 256)) $;
	Move (V_TEMP 0x356800) (Extract 7 0 (Var (V_TEMP 0x356700))) $;
	Move (V_TEMP 0x356900) (BinOp OP_AND (Var (V_TEMP 0x356800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x356b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356900))) $;
	Move (V_TEMP 0x356c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x356b00)) (Word 0xc 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x356a00)) (Var (V_TEMP 0x356c00))) $;
	Move (V_TEMP 0x357000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffdfff 32)) $;
	Move (V_TEMP 0x356d00) (BinOp OP_RSHIFT (Var R_YMM7) (Word 111 256)) $;
	Move (V_TEMP 0x356e00) (Extract 7 0 (Var (V_TEMP 0x356d00))) $;
	Move (V_TEMP 0x356f00) (BinOp OP_AND (Var (V_TEMP 0x356e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356f00))) $;
	Move (V_TEMP 0x357200) (BinOp OP_LSHIFT (Var (V_TEMP 0x357100)) (Word 0xd 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357000)) (Var (V_TEMP 0x357200))) $;
	Move (V_TEMP 0x357600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffbfff 32)) $;
	Move (V_TEMP 0x357300) (BinOp OP_RSHIFT (Var R_YMM7) (Word 119 256)) $;
	Move (V_TEMP 0x357400) (Extract 7 0 (Var (V_TEMP 0x357300))) $;
	Move (V_TEMP 0x357500) (BinOp OP_AND (Var (V_TEMP 0x357400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x357500))) $;
	Move (V_TEMP 0x357800) (BinOp OP_LSHIFT (Var (V_TEMP 0x357700)) (Word 0xe 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357600)) (Var (V_TEMP 0x357800))) $;
	Move (V_TEMP 0x357c00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffff7fff 32)) $;
	Move (V_TEMP 0x357900) (BinOp OP_RSHIFT (Var R_YMM7) (Word 127 256)) $;
	Move (V_TEMP 0x357a00) (Extract 7 0 (Var (V_TEMP 0x357900))) $;
	Move (V_TEMP 0x357b00) (BinOp OP_AND (Var (V_TEMP 0x357a00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357d00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x357b00))) $;
	Move (V_TEMP 0x357e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x357d00)) (Word 0xf 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357c00)) (Var (V_TEMP 0x357e00))) $;
	Move (V_TEMP 0x358200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffeffff 32)) $;
	Move (V_TEMP 0x357f00) (BinOp OP_RSHIFT (Var R_YMM7) (Word 135 256)) $;
	Move (V_TEMP 0x358000) (Extract 7 0 (Var (V_TEMP 0x357f00))) $;
	Move (V_TEMP 0x358100) (BinOp OP_AND (Var (V_TEMP 0x358000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358100))) $;
	Move (V_TEMP 0x358400) (BinOp OP_LSHIFT (Var (V_TEMP 0x358300)) (Word 0x10 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358200)) (Var (V_TEMP 0x358400))) $;
	Move (V_TEMP 0x358800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffdffff 32)) $;
	Move (V_TEMP 0x358500) (BinOp OP_RSHIFT (Var R_YMM7) (Word 143 256)) $;
	Move (V_TEMP 0x358600) (Extract 7 0 (Var (V_TEMP 0x358500))) $;
	Move (V_TEMP 0x358700) (BinOp OP_AND (Var (V_TEMP 0x358600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358700))) $;
	Move (V_TEMP 0x358a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x358900)) (Word 0x11 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358800)) (Var (V_TEMP 0x358a00))) $;
	Move (V_TEMP 0x358e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffbffff 32)) $;
	Move (V_TEMP 0x358b00) (BinOp OP_RSHIFT (Var R_YMM7) (Word 151 256)) $;
	Move (V_TEMP 0x358c00) (Extract 7 0 (Var (V_TEMP 0x358b00))) $;
	Move (V_TEMP 0x358d00) (BinOp OP_AND (Var (V_TEMP 0x358c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358d00))) $;
	Move (V_TEMP 0x359000) (BinOp OP_LSHIFT (Var (V_TEMP 0x358f00)) (Word 0x12 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358e00)) (Var (V_TEMP 0x359000))) $;
	Move (V_TEMP 0x359400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfff7ffff 32)) $;
	Move (V_TEMP 0x359100) (BinOp OP_RSHIFT (Var R_YMM7) (Word 159 256)) $;
	Move (V_TEMP 0x359200) (Extract 7 0 (Var (V_TEMP 0x359100))) $;
	Move (V_TEMP 0x359300) (BinOp OP_AND (Var (V_TEMP 0x359200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x359500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359300))) $;
	Move (V_TEMP 0x359600) (BinOp OP_LSHIFT (Var (V_TEMP 0x359500)) (Word 0x13 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x359400)) (Var (V_TEMP 0x359600))) $;
	Move (V_TEMP 0x359a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffefffff 32)) $;
	Move (V_TEMP 0x359700) (BinOp OP_RSHIFT (Var R_YMM7) (Word 167 256)) $;
	Move (V_TEMP 0x359800) (Extract 7 0 (Var (V_TEMP 0x359700))) $;
	Move (V_TEMP 0x359900) (BinOp OP_AND (Var (V_TEMP 0x359800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x359b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359900))) $;
	Move (V_TEMP 0x359c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x359b00)) (Word 0x14 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x359a00)) (Var (V_TEMP 0x359c00))) $;
	Move (V_TEMP 0x35a000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffdfffff 32)) $;
	Move (V_TEMP 0x359d00) (BinOp OP_RSHIFT (Var R_YMM7) (Word 175 256)) $;
	Move (V_TEMP 0x359e00) (Extract 7 0 (Var (V_TEMP 0x359d00))) $;
	Move (V_TEMP 0x359f00) (BinOp OP_AND (Var (V_TEMP 0x359e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35a100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359f00))) $;
	Move (V_TEMP 0x35a200) (BinOp OP_LSHIFT (Var (V_TEMP 0x35a100)) (Word 0x15 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35a000)) (Var (V_TEMP 0x35a200))) $;
	Move (V_TEMP 0x35a600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffbfffff 32)) $;
	Move (V_TEMP 0x35a300) (BinOp OP_RSHIFT (Var R_YMM7) (Word 183 256)) $;
	Move (V_TEMP 0x35a400) (Extract 7 0 (Var (V_TEMP 0x35a300))) $;
	Move (V_TEMP 0x35a500) (BinOp OP_AND (Var (V_TEMP 0x35a400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35a700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35a500))) $;
	Move (V_TEMP 0x35a800) (BinOp OP_LSHIFT (Var (V_TEMP 0x35a700)) (Word 0x16 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35a600)) (Var (V_TEMP 0x35a800))) $;
	Move (V_TEMP 0x35ac00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xff7fffff 32)) $;
	Move (V_TEMP 0x35a900) (BinOp OP_RSHIFT (Var R_YMM7) (Word 191 256)) $;
	Move (V_TEMP 0x35aa00) (Extract 7 0 (Var (V_TEMP 0x35a900))) $;
	Move (V_TEMP 0x35ab00) (BinOp OP_AND (Var (V_TEMP 0x35aa00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35ad00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35ab00))) $;
	Move (V_TEMP 0x35ae00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35ad00)) (Word 0x17 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35ac00)) (Var (V_TEMP 0x35ae00))) $;
	Move (V_TEMP 0x35b200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfeffffff 32)) $;
	Move (V_TEMP 0x35af00) (BinOp OP_RSHIFT (Var R_YMM7) (Word 199 256)) $;
	Move (V_TEMP 0x35b000) (Extract 7 0 (Var (V_TEMP 0x35af00))) $;
	Move (V_TEMP 0x35b100) (BinOp OP_AND (Var (V_TEMP 0x35b000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35b300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35b100))) $;
	Move (V_TEMP 0x35b400) (BinOp OP_LSHIFT (Var (V_TEMP 0x35b300)) (Word 0x18 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35b200)) (Var (V_TEMP 0x35b400))) $;
	Move (V_TEMP 0x35b800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfdffffff 32)) $;
	Move (V_TEMP 0x35b500) (BinOp OP_RSHIFT (Var R_YMM7) (Word 207 256)) $;
	Move (V_TEMP 0x35b600) (Extract 7 0 (Var (V_TEMP 0x35b500))) $;
	Move (V_TEMP 0x35b700) (BinOp OP_AND (Var (V_TEMP 0x35b600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35b900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35b700))) $;
	Move (V_TEMP 0x35ba00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35b900)) (Word 0x19 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35b800)) (Var (V_TEMP 0x35ba00))) $;
	Move (V_TEMP 0x35be00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfbffffff 32)) $;
	Move (V_TEMP 0x35bb00) (BinOp OP_RSHIFT (Var R_YMM7) (Word 215 256)) $;
	Move (V_TEMP 0x35bc00) (Extract 7 0 (Var (V_TEMP 0x35bb00))) $;
	Move (V_TEMP 0x35bd00) (BinOp OP_AND (Var (V_TEMP 0x35bc00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35bf00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35bd00))) $;
	Move (V_TEMP 0x35c000) (BinOp OP_LSHIFT (Var (V_TEMP 0x35bf00)) (Word 0x1a 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35be00)) (Var (V_TEMP 0x35c000))) $;
	Move (V_TEMP 0x35c400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xf7ffffff 32)) $;
	Move (V_TEMP 0x35c100) (BinOp OP_RSHIFT (Var R_YMM7) (Word 223 256)) $;
	Move (V_TEMP 0x35c200) (Extract 7 0 (Var (V_TEMP 0x35c100))) $;
	Move (V_TEMP 0x35c300) (BinOp OP_AND (Var (V_TEMP 0x35c200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35c500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35c300))) $;
	Move (V_TEMP 0x35c600) (BinOp OP_LSHIFT (Var (V_TEMP 0x35c500)) (Word 0x1b 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35c400)) (Var (V_TEMP 0x35c600))) $;
	Move (V_TEMP 0x35ca00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xefffffff 32)) $;
	Move (V_TEMP 0x35c700) (BinOp OP_RSHIFT (Var R_YMM7) (Word 231 256)) $;
	Move (V_TEMP 0x35c800) (Extract 7 0 (Var (V_TEMP 0x35c700))) $;
	Move (V_TEMP 0x35c900) (BinOp OP_AND (Var (V_TEMP 0x35c800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35cb00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35c900))) $;
	Move (V_TEMP 0x35cc00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35cb00)) (Word 0x1c 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35ca00)) (Var (V_TEMP 0x35cc00))) $;
	Move (V_TEMP 0x35d000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xdfffffff 32)) $;
	Move (V_TEMP 0x35cd00) (BinOp OP_RSHIFT (Var R_YMM7) (Word 239 256)) $;
	Move (V_TEMP 0x35ce00) (Extract 7 0 (Var (V_TEMP 0x35cd00))) $;
	Move (V_TEMP 0x35cf00) (BinOp OP_AND (Var (V_TEMP 0x35ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35d100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35cf00))) $;
	Move (V_TEMP 0x35d200) (BinOp OP_LSHIFT (Var (V_TEMP 0x35d100)) (Word 0x1d 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35d000)) (Var (V_TEMP 0x35d200))) $;
	Move (V_TEMP 0x35d600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xbfffffff 32)) $;
	Move (V_TEMP 0x35d300) (BinOp OP_RSHIFT (Var R_YMM7) (Word 247 256)) $;
	Move (V_TEMP 0x35d400) (Extract 7 0 (Var (V_TEMP 0x35d300))) $;
	Move (V_TEMP 0x35d500) (BinOp OP_AND (Var (V_TEMP 0x35d400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35d700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35d500))) $;
	Move (V_TEMP 0x35d800) (BinOp OP_LSHIFT (Var (V_TEMP 0x35d700)) (Word 0x1e 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35d600)) (Var (V_TEMP 0x35d800))) $;
	Move (V_TEMP 0x35dc00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0x7fffffff 32)) $;
	Move (V_TEMP 0x35d900) (BinOp OP_RSHIFT (Var R_YMM7) (Word 255 256)) $;
	Move (V_TEMP 0x35da00) (Extract 7 0 (Var (V_TEMP 0x35d900))) $;
	Move (V_TEMP 0x35db00) (BinOp OP_AND (Var (V_TEMP 0x35da00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35dd00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35db00))) $;
	Move (V_TEMP 0x35de00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35dd00)) (Word 0x1f 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35dc00)) (Var (V_TEMP 0x35de00))) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029c0da: INC ECX *)
(*    2736346: INC ECX *)
| 0x29c0da => Some (2,
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RCX)) (Word 0x1 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RCX)) (Word 0x1 32))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c0dc: JNZ 0x0029c060 *)
(*    2736348: JNZ 0x0029c060 *)
| 0x29c0dc => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29c060 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029c0de: SUB RDI,-0x80 *)
(*    2736350: SUB RDI,-0x80 *)
| 0x29c0de => Some (4,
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

(* 0x0029c0e2: CMP RDI,RDX *)
(*    2736354: CMP RDI,RDX *)
| 0x29c0e2 => Some (3,
	Move (V_TEMP 0x7e000) (Var R_RDI) $;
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

(* 0x0029c0e5: JC 0x0029c0a0 *)
(*    2736357: JC 0x0029c0a0 *)
| 0x29c0e5 => Some (2,
	If (Var R_CF) (
		Jmp (Word 0x29c0a0 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029c0e7: SUB RDI,RDX *)
(*    2736359: SUB RDI,RDX *)
| 0x29c0e7 => Some (3,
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

(* 0x0029c0ea: CMP EDI,0x60 *)
(*    2736362: CMP EDI,0x60 *)
| 0x29c0ea => Some (3,
	Move (V_TEMP 0x7d100) (Extract 31 0 (Var R_RDI)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d100)) (Word 0x60 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d100)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x60 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x60 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x60 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x7d300) (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x60 32)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d300)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c0ed: JNC 0x0029c150 *)
(*    2736365: JNC 0x0029c150 *)
| 0x29c0ed => Some (2,
	Move (V_TEMP 0x24d00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24d00))) (
		Jmp (Word 0x29c150 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029c0ef: VMOVDQU YMM3,ymmword ptr [RSI + RDX*0x1 + 0x40] *)
(*    2736367: VMOVDQU YMM3,ymmword ptr [RSI + RDX*0x1 + 0x40] *)
| 0x29c0ef => Some (6,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x40 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 32) $;
	Move R_YMM3 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd800))))
)

(* 0x0029c0f5: CMP EDI,0x40 *)
(*    2736373: CMP EDI,0x40 *)
| 0x29c0f5 => Some (3,
	Move (V_TEMP 0x7d100) (Extract 31 0 (Var R_RDI)) $;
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

(* 0x0029c0f8: JNC 0x0029c140 *)
(*    2736376: JNC 0x0029c140 *)
| 0x29c0f8 => Some (2,
	Move (V_TEMP 0x24d00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24d00))) (
		Jmp (Word 0x29c140 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029c0fa: VMOVDQU YMM1,ymmword ptr [RSI + RDX*0x1] *)
(*    2736378: VMOVDQU YMM1,ymmword ptr [RSI + RDX*0x1] *)
| 0x29c0fa => Some (5,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RSI) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 32) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd800))))
)

(* 0x0029c0ff: VPCMPEQB YMM1,YMM1,ymmword ptr [RDX] *)
(*    2736383: VPCMPEQB YMM1,YMM1,ymmword ptr [RDX] *)
| 0x29c0ff => Some (4,
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var R_RDX) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM1)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM1)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM1)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM1)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM1)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM1)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM1)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM1)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM1)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM1)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM1)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM1)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM1)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM1)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM1)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM1)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM1)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM1)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM1)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM1)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM1)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM1)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM1)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM1)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM1)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM1)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM1)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM1)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM1)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM1)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM1)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM1)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029c103: VMOVDQU YMM2,ymmword ptr [RSI + RDX*0x1 + 0x20] *)
(*    2736387: VMOVDQU YMM2,ymmword ptr [RSI + RDX*0x1 + 0x20] *)
| 0x29c103 => Some (6,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x20 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 32) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd800))))
)

(* 0x0029c109: VPCMPEQB YMM2,YMM2,ymmword ptr [RDX + 0x20] *)
(*    2736393: VPCMPEQB YMM2,YMM2,ymmword ptr [RDX + 0x20] *)
| 0x29c109 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x20 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM2)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM2)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM2)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM2)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM2)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM2)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM2)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM2)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM2)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM2)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM2)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM2)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM2)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM2)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM2)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM2)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM2)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM2)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM2)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM2)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM2)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM2)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM2)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM2)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM2)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM2)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM2)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM2)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM2)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM2)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM2)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM2)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029c10e: VPCMPEQB YMM3,YMM3,ymmword ptr [RDX + 0x40] *)
(*    2736398: VPCMPEQB YMM3,YMM3,ymmword ptr [RDX + 0x40] *)
| 0x29c10e => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x40 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM3)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM3)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM3)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM3)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM3)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM3)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM3)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM3)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM3)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM3)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM3)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM3)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM3)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM3)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM3)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM3)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM3)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM3)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM3)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM3)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM3)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM3)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM3)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM3)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM3)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM3)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM3)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM3)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM3)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM3)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM3)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM3)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM3 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029c113: VMOVDQU YMM4,ymmword ptr [RSI + RDX*0x1 + 0x60] *)
(*    2736403: VMOVDQU YMM4,ymmword ptr [RSI + RDX*0x1 + 0x60] *)
| 0x29c113 => Some (6,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x60 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 32) $;
	Move R_YMM4 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd800))))
)

(* 0x0029c119: VPCMPEQB YMM4,YMM4,ymmword ptr [RDX + 0x60] *)
(*    2736409: VPCMPEQB YMM4,YMM4,ymmword ptr [RDX + 0x60] *)
| 0x29c119 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x60 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM4)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM4)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM4)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM4)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM4)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM4)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM4)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM4)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM4)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM4)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM4)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM4)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM4)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM4)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM4)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM4)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM4)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM4)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM4)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM4)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM4)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM4)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM4)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM4)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM4)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM4)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM4)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM4)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM4)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM4)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM4)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM4)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM4 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029c11e: VPAND YMM5,YMM2,YMM1 *)
(*    2736414: VPAND YMM5,YMM2,YMM1 *)
| 0x29c11e => Some (4,
	Move (V_TEMP 0x288300) (BinOp OP_AND (Var R_YMM2) (Var R_YMM1)) $;
	Move R_YMM5 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x288300))))
)

(* 0x0029c122: VPAND YMM6,YMM4,YMM3 *)
(*    2736418: VPAND YMM6,YMM4,YMM3 *)
| 0x29c122 => Some (4,
	Move (V_TEMP 0x288300) (BinOp OP_AND (Var R_YMM4) (Var R_YMM3)) $;
	Move R_YMM6 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x288300))))
)

(* 0x0029c126: VPAND YMM7,YMM6,YMM5 *)
(*    2736422: VPAND YMM7,YMM6,YMM5 *)
| 0x29c126 => Some (4,
	Move (V_TEMP 0x288300) (BinOp OP_AND (Var R_YMM6) (Var R_YMM5)) $;
	Move R_YMM7 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x288300))))
)

(* 0x0029c12a: VPMOVMSKB ECX,YMM7 *)
(*    2736426: VPMOVMSKB ECX,YMM7 *)
| 0x29c12a => Some (4,
	Move (V_TEMP 0x351f00) (Word 0x0 32) $;
	Move (V_TEMP 0x352300) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffe 32)) $;
	Move (V_TEMP 0x352000) (BinOp OP_RSHIFT (Var R_YMM7) (Word 7 256)) $;
	Move (V_TEMP 0x352100) (Extract 7 0 (Var (V_TEMP 0x352000))) $;
	Move (V_TEMP 0x352200) (BinOp OP_AND (Var (V_TEMP 0x352100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352200))) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352300)) (Var (V_TEMP 0x352400))) $;
	Move (V_TEMP 0x352800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffd 32)) $;
	Move (V_TEMP 0x352500) (BinOp OP_RSHIFT (Var R_YMM7) (Word 15 256)) $;
	Move (V_TEMP 0x352600) (Extract 7 0 (Var (V_TEMP 0x352500))) $;
	Move (V_TEMP 0x352700) (BinOp OP_AND (Var (V_TEMP 0x352600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352700))) $;
	Move (V_TEMP 0x352a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x352900)) (Word 0x1 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352800)) (Var (V_TEMP 0x352a00))) $;
	Move (V_TEMP 0x352e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffb 32)) $;
	Move (V_TEMP 0x352b00) (BinOp OP_RSHIFT (Var R_YMM7) (Word 23 256)) $;
	Move (V_TEMP 0x352c00) (Extract 7 0 (Var (V_TEMP 0x352b00))) $;
	Move (V_TEMP 0x352d00) (BinOp OP_AND (Var (V_TEMP 0x352c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352d00))) $;
	Move (V_TEMP 0x353000) (BinOp OP_LSHIFT (Var (V_TEMP 0x352f00)) (Word 0x2 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352e00)) (Var (V_TEMP 0x353000))) $;
	Move (V_TEMP 0x353400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffff7 32)) $;
	Move (V_TEMP 0x353100) (BinOp OP_RSHIFT (Var R_YMM7) (Word 31 256)) $;
	Move (V_TEMP 0x353200) (Extract 7 0 (Var (V_TEMP 0x353100))) $;
	Move (V_TEMP 0x353300) (BinOp OP_AND (Var (V_TEMP 0x353200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x353500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353300))) $;
	Move (V_TEMP 0x353600) (BinOp OP_LSHIFT (Var (V_TEMP 0x353500)) (Word 0x3 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x353400)) (Var (V_TEMP 0x353600))) $;
	Move (V_TEMP 0x353a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffef 32)) $;
	Move (V_TEMP 0x353700) (BinOp OP_RSHIFT (Var R_YMM7) (Word 39 256)) $;
	Move (V_TEMP 0x353800) (Extract 7 0 (Var (V_TEMP 0x353700))) $;
	Move (V_TEMP 0x353900) (BinOp OP_AND (Var (V_TEMP 0x353800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x353b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353900))) $;
	Move (V_TEMP 0x353c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x353b00)) (Word 0x4 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x353a00)) (Var (V_TEMP 0x353c00))) $;
	Move (V_TEMP 0x354000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffdf 32)) $;
	Move (V_TEMP 0x353d00) (BinOp OP_RSHIFT (Var R_YMM7) (Word 47 256)) $;
	Move (V_TEMP 0x353e00) (Extract 7 0 (Var (V_TEMP 0x353d00))) $;
	Move (V_TEMP 0x353f00) (BinOp OP_AND (Var (V_TEMP 0x353e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353f00))) $;
	Move (V_TEMP 0x354200) (BinOp OP_LSHIFT (Var (V_TEMP 0x354100)) (Word 0x5 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354000)) (Var (V_TEMP 0x354200))) $;
	Move (V_TEMP 0x354600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffbf 32)) $;
	Move (V_TEMP 0x354300) (BinOp OP_RSHIFT (Var R_YMM7) (Word 55 256)) $;
	Move (V_TEMP 0x354400) (Extract 7 0 (Var (V_TEMP 0x354300))) $;
	Move (V_TEMP 0x354500) (BinOp OP_AND (Var (V_TEMP 0x354400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x354500))) $;
	Move (V_TEMP 0x354800) (BinOp OP_LSHIFT (Var (V_TEMP 0x354700)) (Word 0x6 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354600)) (Var (V_TEMP 0x354800))) $;
	Move (V_TEMP 0x354c00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffff7f 32)) $;
	Move (V_TEMP 0x354900) (BinOp OP_RSHIFT (Var R_YMM7) (Word 63 256)) $;
	Move (V_TEMP 0x354a00) (Extract 7 0 (Var (V_TEMP 0x354900))) $;
	Move (V_TEMP 0x354b00) (BinOp OP_AND (Var (V_TEMP 0x354a00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354d00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x354b00))) $;
	Move (V_TEMP 0x354e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x354d00)) (Word 0x7 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354c00)) (Var (V_TEMP 0x354e00))) $;
	Move (V_TEMP 0x355200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffeff 32)) $;
	Move (V_TEMP 0x354f00) (BinOp OP_RSHIFT (Var R_YMM7) (Word 71 256)) $;
	Move (V_TEMP 0x355000) (Extract 7 0 (Var (V_TEMP 0x354f00))) $;
	Move (V_TEMP 0x355100) (BinOp OP_AND (Var (V_TEMP 0x355000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355100))) $;
	Move (V_TEMP 0x355400) (BinOp OP_LSHIFT (Var (V_TEMP 0x355300)) (Word 0x8 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355200)) (Var (V_TEMP 0x355400))) $;
	Move (V_TEMP 0x355800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffdff 32)) $;
	Move (V_TEMP 0x355500) (BinOp OP_RSHIFT (Var R_YMM7) (Word 79 256)) $;
	Move (V_TEMP 0x355600) (Extract 7 0 (Var (V_TEMP 0x355500))) $;
	Move (V_TEMP 0x355700) (BinOp OP_AND (Var (V_TEMP 0x355600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355700))) $;
	Move (V_TEMP 0x355a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x355900)) (Word 0x9 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355800)) (Var (V_TEMP 0x355a00))) $;
	Move (V_TEMP 0x355e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffbff 32)) $;
	Move (V_TEMP 0x355b00) (BinOp OP_RSHIFT (Var R_YMM7) (Word 87 256)) $;
	Move (V_TEMP 0x355c00) (Extract 7 0 (Var (V_TEMP 0x355b00))) $;
	Move (V_TEMP 0x355d00) (BinOp OP_AND (Var (V_TEMP 0x355c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355d00))) $;
	Move (V_TEMP 0x356000) (BinOp OP_LSHIFT (Var (V_TEMP 0x355f00)) (Word 0xa 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355e00)) (Var (V_TEMP 0x356000))) $;
	Move (V_TEMP 0x356400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffff7ff 32)) $;
	Move (V_TEMP 0x356100) (BinOp OP_RSHIFT (Var R_YMM7) (Word 95 256)) $;
	Move (V_TEMP 0x356200) (Extract 7 0 (Var (V_TEMP 0x356100))) $;
	Move (V_TEMP 0x356300) (BinOp OP_AND (Var (V_TEMP 0x356200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x356500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356300))) $;
	Move (V_TEMP 0x356600) (BinOp OP_LSHIFT (Var (V_TEMP 0x356500)) (Word 0xb 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x356400)) (Var (V_TEMP 0x356600))) $;
	Move (V_TEMP 0x356a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffefff 32)) $;
	Move (V_TEMP 0x356700) (BinOp OP_RSHIFT (Var R_YMM7) (Word 103 256)) $;
	Move (V_TEMP 0x356800) (Extract 7 0 (Var (V_TEMP 0x356700))) $;
	Move (V_TEMP 0x356900) (BinOp OP_AND (Var (V_TEMP 0x356800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x356b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356900))) $;
	Move (V_TEMP 0x356c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x356b00)) (Word 0xc 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x356a00)) (Var (V_TEMP 0x356c00))) $;
	Move (V_TEMP 0x357000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffdfff 32)) $;
	Move (V_TEMP 0x356d00) (BinOp OP_RSHIFT (Var R_YMM7) (Word 111 256)) $;
	Move (V_TEMP 0x356e00) (Extract 7 0 (Var (V_TEMP 0x356d00))) $;
	Move (V_TEMP 0x356f00) (BinOp OP_AND (Var (V_TEMP 0x356e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356f00))) $;
	Move (V_TEMP 0x357200) (BinOp OP_LSHIFT (Var (V_TEMP 0x357100)) (Word 0xd 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357000)) (Var (V_TEMP 0x357200))) $;
	Move (V_TEMP 0x357600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffbfff 32)) $;
	Move (V_TEMP 0x357300) (BinOp OP_RSHIFT (Var R_YMM7) (Word 119 256)) $;
	Move (V_TEMP 0x357400) (Extract 7 0 (Var (V_TEMP 0x357300))) $;
	Move (V_TEMP 0x357500) (BinOp OP_AND (Var (V_TEMP 0x357400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x357500))) $;
	Move (V_TEMP 0x357800) (BinOp OP_LSHIFT (Var (V_TEMP 0x357700)) (Word 0xe 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357600)) (Var (V_TEMP 0x357800))) $;
	Move (V_TEMP 0x357c00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffff7fff 32)) $;
	Move (V_TEMP 0x357900) (BinOp OP_RSHIFT (Var R_YMM7) (Word 127 256)) $;
	Move (V_TEMP 0x357a00) (Extract 7 0 (Var (V_TEMP 0x357900))) $;
	Move (V_TEMP 0x357b00) (BinOp OP_AND (Var (V_TEMP 0x357a00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357d00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x357b00))) $;
	Move (V_TEMP 0x357e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x357d00)) (Word 0xf 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357c00)) (Var (V_TEMP 0x357e00))) $;
	Move (V_TEMP 0x358200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffeffff 32)) $;
	Move (V_TEMP 0x357f00) (BinOp OP_RSHIFT (Var R_YMM7) (Word 135 256)) $;
	Move (V_TEMP 0x358000) (Extract 7 0 (Var (V_TEMP 0x357f00))) $;
	Move (V_TEMP 0x358100) (BinOp OP_AND (Var (V_TEMP 0x358000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358100))) $;
	Move (V_TEMP 0x358400) (BinOp OP_LSHIFT (Var (V_TEMP 0x358300)) (Word 0x10 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358200)) (Var (V_TEMP 0x358400))) $;
	Move (V_TEMP 0x358800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffdffff 32)) $;
	Move (V_TEMP 0x358500) (BinOp OP_RSHIFT (Var R_YMM7) (Word 143 256)) $;
	Move (V_TEMP 0x358600) (Extract 7 0 (Var (V_TEMP 0x358500))) $;
	Move (V_TEMP 0x358700) (BinOp OP_AND (Var (V_TEMP 0x358600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358700))) $;
	Move (V_TEMP 0x358a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x358900)) (Word 0x11 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358800)) (Var (V_TEMP 0x358a00))) $;
	Move (V_TEMP 0x358e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffbffff 32)) $;
	Move (V_TEMP 0x358b00) (BinOp OP_RSHIFT (Var R_YMM7) (Word 151 256)) $;
	Move (V_TEMP 0x358c00) (Extract 7 0 (Var (V_TEMP 0x358b00))) $;
	Move (V_TEMP 0x358d00) (BinOp OP_AND (Var (V_TEMP 0x358c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358d00))) $;
	Move (V_TEMP 0x359000) (BinOp OP_LSHIFT (Var (V_TEMP 0x358f00)) (Word 0x12 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358e00)) (Var (V_TEMP 0x359000))) $;
	Move (V_TEMP 0x359400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfff7ffff 32)) $;
	Move (V_TEMP 0x359100) (BinOp OP_RSHIFT (Var R_YMM7) (Word 159 256)) $;
	Move (V_TEMP 0x359200) (Extract 7 0 (Var (V_TEMP 0x359100))) $;
	Move (V_TEMP 0x359300) (BinOp OP_AND (Var (V_TEMP 0x359200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x359500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359300))) $;
	Move (V_TEMP 0x359600) (BinOp OP_LSHIFT (Var (V_TEMP 0x359500)) (Word 0x13 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x359400)) (Var (V_TEMP 0x359600))) $;
	Move (V_TEMP 0x359a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffefffff 32)) $;
	Move (V_TEMP 0x359700) (BinOp OP_RSHIFT (Var R_YMM7) (Word 167 256)) $;
	Move (V_TEMP 0x359800) (Extract 7 0 (Var (V_TEMP 0x359700))) $;
	Move (V_TEMP 0x359900) (BinOp OP_AND (Var (V_TEMP 0x359800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x359b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359900))) $;
	Move (V_TEMP 0x359c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x359b00)) (Word 0x14 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x359a00)) (Var (V_TEMP 0x359c00))) $;
	Move (V_TEMP 0x35a000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffdfffff 32)) $;
	Move (V_TEMP 0x359d00) (BinOp OP_RSHIFT (Var R_YMM7) (Word 175 256)) $;
	Move (V_TEMP 0x359e00) (Extract 7 0 (Var (V_TEMP 0x359d00))) $;
	Move (V_TEMP 0x359f00) (BinOp OP_AND (Var (V_TEMP 0x359e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35a100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359f00))) $;
	Move (V_TEMP 0x35a200) (BinOp OP_LSHIFT (Var (V_TEMP 0x35a100)) (Word 0x15 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35a000)) (Var (V_TEMP 0x35a200))) $;
	Move (V_TEMP 0x35a600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffbfffff 32)) $;
	Move (V_TEMP 0x35a300) (BinOp OP_RSHIFT (Var R_YMM7) (Word 183 256)) $;
	Move (V_TEMP 0x35a400) (Extract 7 0 (Var (V_TEMP 0x35a300))) $;
	Move (V_TEMP 0x35a500) (BinOp OP_AND (Var (V_TEMP 0x35a400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35a700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35a500))) $;
	Move (V_TEMP 0x35a800) (BinOp OP_LSHIFT (Var (V_TEMP 0x35a700)) (Word 0x16 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35a600)) (Var (V_TEMP 0x35a800))) $;
	Move (V_TEMP 0x35ac00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xff7fffff 32)) $;
	Move (V_TEMP 0x35a900) (BinOp OP_RSHIFT (Var R_YMM7) (Word 191 256)) $;
	Move (V_TEMP 0x35aa00) (Extract 7 0 (Var (V_TEMP 0x35a900))) $;
	Move (V_TEMP 0x35ab00) (BinOp OP_AND (Var (V_TEMP 0x35aa00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35ad00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35ab00))) $;
	Move (V_TEMP 0x35ae00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35ad00)) (Word 0x17 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35ac00)) (Var (V_TEMP 0x35ae00))) $;
	Move (V_TEMP 0x35b200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfeffffff 32)) $;
	Move (V_TEMP 0x35af00) (BinOp OP_RSHIFT (Var R_YMM7) (Word 199 256)) $;
	Move (V_TEMP 0x35b000) (Extract 7 0 (Var (V_TEMP 0x35af00))) $;
	Move (V_TEMP 0x35b100) (BinOp OP_AND (Var (V_TEMP 0x35b000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35b300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35b100))) $;
	Move (V_TEMP 0x35b400) (BinOp OP_LSHIFT (Var (V_TEMP 0x35b300)) (Word 0x18 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35b200)) (Var (V_TEMP 0x35b400))) $;
	Move (V_TEMP 0x35b800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfdffffff 32)) $;
	Move (V_TEMP 0x35b500) (BinOp OP_RSHIFT (Var R_YMM7) (Word 207 256)) $;
	Move (V_TEMP 0x35b600) (Extract 7 0 (Var (V_TEMP 0x35b500))) $;
	Move (V_TEMP 0x35b700) (BinOp OP_AND (Var (V_TEMP 0x35b600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35b900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35b700))) $;
	Move (V_TEMP 0x35ba00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35b900)) (Word 0x19 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35b800)) (Var (V_TEMP 0x35ba00))) $;
	Move (V_TEMP 0x35be00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfbffffff 32)) $;
	Move (V_TEMP 0x35bb00) (BinOp OP_RSHIFT (Var R_YMM7) (Word 215 256)) $;
	Move (V_TEMP 0x35bc00) (Extract 7 0 (Var (V_TEMP 0x35bb00))) $;
	Move (V_TEMP 0x35bd00) (BinOp OP_AND (Var (V_TEMP 0x35bc00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35bf00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35bd00))) $;
	Move (V_TEMP 0x35c000) (BinOp OP_LSHIFT (Var (V_TEMP 0x35bf00)) (Word 0x1a 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35be00)) (Var (V_TEMP 0x35c000))) $;
	Move (V_TEMP 0x35c400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xf7ffffff 32)) $;
	Move (V_TEMP 0x35c100) (BinOp OP_RSHIFT (Var R_YMM7) (Word 223 256)) $;
	Move (V_TEMP 0x35c200) (Extract 7 0 (Var (V_TEMP 0x35c100))) $;
	Move (V_TEMP 0x35c300) (BinOp OP_AND (Var (V_TEMP 0x35c200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35c500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35c300))) $;
	Move (V_TEMP 0x35c600) (BinOp OP_LSHIFT (Var (V_TEMP 0x35c500)) (Word 0x1b 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35c400)) (Var (V_TEMP 0x35c600))) $;
	Move (V_TEMP 0x35ca00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xefffffff 32)) $;
	Move (V_TEMP 0x35c700) (BinOp OP_RSHIFT (Var R_YMM7) (Word 231 256)) $;
	Move (V_TEMP 0x35c800) (Extract 7 0 (Var (V_TEMP 0x35c700))) $;
	Move (V_TEMP 0x35c900) (BinOp OP_AND (Var (V_TEMP 0x35c800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35cb00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35c900))) $;
	Move (V_TEMP 0x35cc00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35cb00)) (Word 0x1c 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35ca00)) (Var (V_TEMP 0x35cc00))) $;
	Move (V_TEMP 0x35d000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xdfffffff 32)) $;
	Move (V_TEMP 0x35cd00) (BinOp OP_RSHIFT (Var R_YMM7) (Word 239 256)) $;
	Move (V_TEMP 0x35ce00) (Extract 7 0 (Var (V_TEMP 0x35cd00))) $;
	Move (V_TEMP 0x35cf00) (BinOp OP_AND (Var (V_TEMP 0x35ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35d100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35cf00))) $;
	Move (V_TEMP 0x35d200) (BinOp OP_LSHIFT (Var (V_TEMP 0x35d100)) (Word 0x1d 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35d000)) (Var (V_TEMP 0x35d200))) $;
	Move (V_TEMP 0x35d600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xbfffffff 32)) $;
	Move (V_TEMP 0x35d300) (BinOp OP_RSHIFT (Var R_YMM7) (Word 247 256)) $;
	Move (V_TEMP 0x35d400) (Extract 7 0 (Var (V_TEMP 0x35d300))) $;
	Move (V_TEMP 0x35d500) (BinOp OP_AND (Var (V_TEMP 0x35d400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35d700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35d500))) $;
	Move (V_TEMP 0x35d800) (BinOp OP_LSHIFT (Var (V_TEMP 0x35d700)) (Word 0x1e 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35d600)) (Var (V_TEMP 0x35d800))) $;
	Move (V_TEMP 0x35dc00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0x7fffffff 32)) $;
	Move (V_TEMP 0x35d900) (BinOp OP_RSHIFT (Var R_YMM7) (Word 255 256)) $;
	Move (V_TEMP 0x35da00) (Extract 7 0 (Var (V_TEMP 0x35d900))) $;
	Move (V_TEMP 0x35db00) (BinOp OP_AND (Var (V_TEMP 0x35da00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35dd00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35db00))) $;
	Move (V_TEMP 0x35de00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35dd00)) (Word 0x1f 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35dc00)) (Var (V_TEMP 0x35de00))) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029c12e: MOV RDI,RDX *)
(*    2736430: MOV RDI,RDX *)
| 0x29c12e => Some (3,
	Move R_RDI (Var R_RDX)
)

(* 0x0029c131: INC ECX *)
(*    2736433: INC ECX *)
| 0x29c131 => Some (2,
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RCX)) (Word 0x1 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RCX)) (Word 0x1 32))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c133: JNZ 0x0029c060 *)
(*    2736435: JNZ 0x0029c060 *)
| 0x29c133 => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29c060 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029c139: VZEROUPPER *)
(*    2736441: VZEROUPPER *)
| 0x29c139 => Some (3,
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

(* 0x0029c13c: RET *)
(*    2736444: RET *)
| 0x29c13c => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029c140: VPCMPEQB YMM3,YMM3,ymmword ptr [RDX + 0x40] *)
(*    2736448: VPCMPEQB YMM3,YMM3,ymmword ptr [RDX + 0x40] *)
| 0x29c140 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x40 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM3)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM3)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM3)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM3)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM3)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM3)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM3)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM3)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM3)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM3)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM3)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM3)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM3)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM3)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM3)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM3)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM3)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM3)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM3)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM3)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM3)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM3)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM3)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM3)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM3)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM3)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM3)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM3)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM3)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM3)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM3)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM3)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM3 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029c145: VPMOVMSKB EAX,YMM3 *)
(*    2736453: VPMOVMSKB EAX,YMM3 *)
| 0x29c145 => Some (4,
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

(* 0x0029c149: INC EAX *)
(*    2736457: INC EAX *)
| 0x29c149 => Some (2,
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0x1 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0x1 32))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c14b: JNZ 0x0029c1a0 *)
(*    2736459: JNZ 0x0029c1a0 *)
| 0x29c14b => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29c1a0 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029c14d: NOP dword ptr [RAX] *)
(*    2736461: NOP dword ptr [RAX] *)
| 0x29c14d => Some (3,
	Nop
)

(* 0x0029c150: VMOVDQU YMM4,ymmword ptr [RSI + RDX*0x1 + 0x60] *)
(*    2736464: VMOVDQU YMM4,ymmword ptr [RSI + RDX*0x1 + 0x60] *)
| 0x29c150 => Some (6,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x60 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 32) $;
	Move R_YMM4 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd800))))
)

(* 0x0029c156: VPCMPEQB YMM4,YMM4,ymmword ptr [RDX + 0x60] *)
(*    2736470: VPCMPEQB YMM4,YMM4,ymmword ptr [RDX + 0x60] *)
| 0x29c156 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x60 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM4)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM4)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM4)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM4)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM4)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM4)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM4)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM4)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM4)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM4)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM4)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM4)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM4)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM4)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM4)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM4)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM4)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM4)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM4)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM4)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM4)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM4)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM4)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM4)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM4)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM4)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM4)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM4)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM4)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM4)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM4)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM4)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM4 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029c15b: VPMOVMSKB EAX,YMM4 *)
(*    2736475: VPMOVMSKB EAX,YMM4 *)
| 0x29c15b => Some (4,
	Move (V_TEMP 0x351f00) (Word 0x0 32) $;
	Move (V_TEMP 0x352300) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffe 32)) $;
	Move (V_TEMP 0x352000) (BinOp OP_RSHIFT (Var R_YMM4) (Word 7 256)) $;
	Move (V_TEMP 0x352100) (Extract 7 0 (Var (V_TEMP 0x352000))) $;
	Move (V_TEMP 0x352200) (BinOp OP_AND (Var (V_TEMP 0x352100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352400) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352200))) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352300)) (Var (V_TEMP 0x352400))) $;
	Move (V_TEMP 0x352800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffd 32)) $;
	Move (V_TEMP 0x352500) (BinOp OP_RSHIFT (Var R_YMM4) (Word 15 256)) $;
	Move (V_TEMP 0x352600) (Extract 7 0 (Var (V_TEMP 0x352500))) $;
	Move (V_TEMP 0x352700) (BinOp OP_AND (Var (V_TEMP 0x352600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352700))) $;
	Move (V_TEMP 0x352a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x352900)) (Word 0x1 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352800)) (Var (V_TEMP 0x352a00))) $;
	Move (V_TEMP 0x352e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffffb 32)) $;
	Move (V_TEMP 0x352b00) (BinOp OP_RSHIFT (Var R_YMM4) (Word 23 256)) $;
	Move (V_TEMP 0x352c00) (Extract 7 0 (Var (V_TEMP 0x352b00))) $;
	Move (V_TEMP 0x352d00) (BinOp OP_AND (Var (V_TEMP 0x352c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x352f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x352d00))) $;
	Move (V_TEMP 0x353000) (BinOp OP_LSHIFT (Var (V_TEMP 0x352f00)) (Word 0x2 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x352e00)) (Var (V_TEMP 0x353000))) $;
	Move (V_TEMP 0x353400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffff7 32)) $;
	Move (V_TEMP 0x353100) (BinOp OP_RSHIFT (Var R_YMM4) (Word 31 256)) $;
	Move (V_TEMP 0x353200) (Extract 7 0 (Var (V_TEMP 0x353100))) $;
	Move (V_TEMP 0x353300) (BinOp OP_AND (Var (V_TEMP 0x353200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x353500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353300))) $;
	Move (V_TEMP 0x353600) (BinOp OP_LSHIFT (Var (V_TEMP 0x353500)) (Word 0x3 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x353400)) (Var (V_TEMP 0x353600))) $;
	Move (V_TEMP 0x353a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffef 32)) $;
	Move (V_TEMP 0x353700) (BinOp OP_RSHIFT (Var R_YMM4) (Word 39 256)) $;
	Move (V_TEMP 0x353800) (Extract 7 0 (Var (V_TEMP 0x353700))) $;
	Move (V_TEMP 0x353900) (BinOp OP_AND (Var (V_TEMP 0x353800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x353b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353900))) $;
	Move (V_TEMP 0x353c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x353b00)) (Word 0x4 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x353a00)) (Var (V_TEMP 0x353c00))) $;
	Move (V_TEMP 0x354000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffdf 32)) $;
	Move (V_TEMP 0x353d00) (BinOp OP_RSHIFT (Var R_YMM4) (Word 47 256)) $;
	Move (V_TEMP 0x353e00) (Extract 7 0 (Var (V_TEMP 0x353d00))) $;
	Move (V_TEMP 0x353f00) (BinOp OP_AND (Var (V_TEMP 0x353e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x353f00))) $;
	Move (V_TEMP 0x354200) (BinOp OP_LSHIFT (Var (V_TEMP 0x354100)) (Word 0x5 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354000)) (Var (V_TEMP 0x354200))) $;
	Move (V_TEMP 0x354600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffffbf 32)) $;
	Move (V_TEMP 0x354300) (BinOp OP_RSHIFT (Var R_YMM4) (Word 55 256)) $;
	Move (V_TEMP 0x354400) (Extract 7 0 (Var (V_TEMP 0x354300))) $;
	Move (V_TEMP 0x354500) (BinOp OP_AND (Var (V_TEMP 0x354400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x354500))) $;
	Move (V_TEMP 0x354800) (BinOp OP_LSHIFT (Var (V_TEMP 0x354700)) (Word 0x6 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354600)) (Var (V_TEMP 0x354800))) $;
	Move (V_TEMP 0x354c00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffff7f 32)) $;
	Move (V_TEMP 0x354900) (BinOp OP_RSHIFT (Var R_YMM4) (Word 63 256)) $;
	Move (V_TEMP 0x354a00) (Extract 7 0 (Var (V_TEMP 0x354900))) $;
	Move (V_TEMP 0x354b00) (BinOp OP_AND (Var (V_TEMP 0x354a00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x354d00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x354b00))) $;
	Move (V_TEMP 0x354e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x354d00)) (Word 0x7 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x354c00)) (Var (V_TEMP 0x354e00))) $;
	Move (V_TEMP 0x355200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffeff 32)) $;
	Move (V_TEMP 0x354f00) (BinOp OP_RSHIFT (Var R_YMM4) (Word 71 256)) $;
	Move (V_TEMP 0x355000) (Extract 7 0 (Var (V_TEMP 0x354f00))) $;
	Move (V_TEMP 0x355100) (BinOp OP_AND (Var (V_TEMP 0x355000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355100))) $;
	Move (V_TEMP 0x355400) (BinOp OP_LSHIFT (Var (V_TEMP 0x355300)) (Word 0x8 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355200)) (Var (V_TEMP 0x355400))) $;
	Move (V_TEMP 0x355800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffdff 32)) $;
	Move (V_TEMP 0x355500) (BinOp OP_RSHIFT (Var R_YMM4) (Word 79 256)) $;
	Move (V_TEMP 0x355600) (Extract 7 0 (Var (V_TEMP 0x355500))) $;
	Move (V_TEMP 0x355700) (BinOp OP_AND (Var (V_TEMP 0x355600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355700))) $;
	Move (V_TEMP 0x355a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x355900)) (Word 0x9 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355800)) (Var (V_TEMP 0x355a00))) $;
	Move (V_TEMP 0x355e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffffbff 32)) $;
	Move (V_TEMP 0x355b00) (BinOp OP_RSHIFT (Var R_YMM4) (Word 87 256)) $;
	Move (V_TEMP 0x355c00) (Extract 7 0 (Var (V_TEMP 0x355b00))) $;
	Move (V_TEMP 0x355d00) (BinOp OP_AND (Var (V_TEMP 0x355c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x355f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x355d00))) $;
	Move (V_TEMP 0x356000) (BinOp OP_LSHIFT (Var (V_TEMP 0x355f00)) (Word 0xa 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x355e00)) (Var (V_TEMP 0x356000))) $;
	Move (V_TEMP 0x356400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffff7ff 32)) $;
	Move (V_TEMP 0x356100) (BinOp OP_RSHIFT (Var R_YMM4) (Word 95 256)) $;
	Move (V_TEMP 0x356200) (Extract 7 0 (Var (V_TEMP 0x356100))) $;
	Move (V_TEMP 0x356300) (BinOp OP_AND (Var (V_TEMP 0x356200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x356500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356300))) $;
	Move (V_TEMP 0x356600) (BinOp OP_LSHIFT (Var (V_TEMP 0x356500)) (Word 0xb 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x356400)) (Var (V_TEMP 0x356600))) $;
	Move (V_TEMP 0x356a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffefff 32)) $;
	Move (V_TEMP 0x356700) (BinOp OP_RSHIFT (Var R_YMM4) (Word 103 256)) $;
	Move (V_TEMP 0x356800) (Extract 7 0 (Var (V_TEMP 0x356700))) $;
	Move (V_TEMP 0x356900) (BinOp OP_AND (Var (V_TEMP 0x356800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x356b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356900))) $;
	Move (V_TEMP 0x356c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x356b00)) (Word 0xc 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x356a00)) (Var (V_TEMP 0x356c00))) $;
	Move (V_TEMP 0x357000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffdfff 32)) $;
	Move (V_TEMP 0x356d00) (BinOp OP_RSHIFT (Var R_YMM4) (Word 111 256)) $;
	Move (V_TEMP 0x356e00) (Extract 7 0 (Var (V_TEMP 0x356d00))) $;
	Move (V_TEMP 0x356f00) (BinOp OP_AND (Var (V_TEMP 0x356e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x356f00))) $;
	Move (V_TEMP 0x357200) (BinOp OP_LSHIFT (Var (V_TEMP 0x357100)) (Word 0xd 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357000)) (Var (V_TEMP 0x357200))) $;
	Move (V_TEMP 0x357600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffffbfff 32)) $;
	Move (V_TEMP 0x357300) (BinOp OP_RSHIFT (Var R_YMM4) (Word 119 256)) $;
	Move (V_TEMP 0x357400) (Extract 7 0 (Var (V_TEMP 0x357300))) $;
	Move (V_TEMP 0x357500) (BinOp OP_AND (Var (V_TEMP 0x357400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x357500))) $;
	Move (V_TEMP 0x357800) (BinOp OP_LSHIFT (Var (V_TEMP 0x357700)) (Word 0xe 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357600)) (Var (V_TEMP 0x357800))) $;
	Move (V_TEMP 0x357c00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffff7fff 32)) $;
	Move (V_TEMP 0x357900) (BinOp OP_RSHIFT (Var R_YMM4) (Word 127 256)) $;
	Move (V_TEMP 0x357a00) (Extract 7 0 (Var (V_TEMP 0x357900))) $;
	Move (V_TEMP 0x357b00) (BinOp OP_AND (Var (V_TEMP 0x357a00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x357d00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x357b00))) $;
	Move (V_TEMP 0x357e00) (BinOp OP_LSHIFT (Var (V_TEMP 0x357d00)) (Word 0xf 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x357c00)) (Var (V_TEMP 0x357e00))) $;
	Move (V_TEMP 0x358200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffeffff 32)) $;
	Move (V_TEMP 0x357f00) (BinOp OP_RSHIFT (Var R_YMM4) (Word 135 256)) $;
	Move (V_TEMP 0x358000) (Extract 7 0 (Var (V_TEMP 0x357f00))) $;
	Move (V_TEMP 0x358100) (BinOp OP_AND (Var (V_TEMP 0x358000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358100))) $;
	Move (V_TEMP 0x358400) (BinOp OP_LSHIFT (Var (V_TEMP 0x358300)) (Word 0x10 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358200)) (Var (V_TEMP 0x358400))) $;
	Move (V_TEMP 0x358800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffdffff 32)) $;
	Move (V_TEMP 0x358500) (BinOp OP_RSHIFT (Var R_YMM4) (Word 143 256)) $;
	Move (V_TEMP 0x358600) (Extract 7 0 (Var (V_TEMP 0x358500))) $;
	Move (V_TEMP 0x358700) (BinOp OP_AND (Var (V_TEMP 0x358600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358700))) $;
	Move (V_TEMP 0x358a00) (BinOp OP_LSHIFT (Var (V_TEMP 0x358900)) (Word 0x11 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358800)) (Var (V_TEMP 0x358a00))) $;
	Move (V_TEMP 0x358e00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfffbffff 32)) $;
	Move (V_TEMP 0x358b00) (BinOp OP_RSHIFT (Var R_YMM4) (Word 151 256)) $;
	Move (V_TEMP 0x358c00) (Extract 7 0 (Var (V_TEMP 0x358b00))) $;
	Move (V_TEMP 0x358d00) (BinOp OP_AND (Var (V_TEMP 0x358c00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x358f00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x358d00))) $;
	Move (V_TEMP 0x359000) (BinOp OP_LSHIFT (Var (V_TEMP 0x358f00)) (Word 0x12 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x358e00)) (Var (V_TEMP 0x359000))) $;
	Move (V_TEMP 0x359400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfff7ffff 32)) $;
	Move (V_TEMP 0x359100) (BinOp OP_RSHIFT (Var R_YMM4) (Word 159 256)) $;
	Move (V_TEMP 0x359200) (Extract 7 0 (Var (V_TEMP 0x359100))) $;
	Move (V_TEMP 0x359300) (BinOp OP_AND (Var (V_TEMP 0x359200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x359500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359300))) $;
	Move (V_TEMP 0x359600) (BinOp OP_LSHIFT (Var (V_TEMP 0x359500)) (Word 0x13 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x359400)) (Var (V_TEMP 0x359600))) $;
	Move (V_TEMP 0x359a00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffefffff 32)) $;
	Move (V_TEMP 0x359700) (BinOp OP_RSHIFT (Var R_YMM4) (Word 167 256)) $;
	Move (V_TEMP 0x359800) (Extract 7 0 (Var (V_TEMP 0x359700))) $;
	Move (V_TEMP 0x359900) (BinOp OP_AND (Var (V_TEMP 0x359800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x359b00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359900))) $;
	Move (V_TEMP 0x359c00) (BinOp OP_LSHIFT (Var (V_TEMP 0x359b00)) (Word 0x14 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x359a00)) (Var (V_TEMP 0x359c00))) $;
	Move (V_TEMP 0x35a000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffdfffff 32)) $;
	Move (V_TEMP 0x359d00) (BinOp OP_RSHIFT (Var R_YMM4) (Word 175 256)) $;
	Move (V_TEMP 0x359e00) (Extract 7 0 (Var (V_TEMP 0x359d00))) $;
	Move (V_TEMP 0x359f00) (BinOp OP_AND (Var (V_TEMP 0x359e00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35a100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x359f00))) $;
	Move (V_TEMP 0x35a200) (BinOp OP_LSHIFT (Var (V_TEMP 0x35a100)) (Word 0x15 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35a000)) (Var (V_TEMP 0x35a200))) $;
	Move (V_TEMP 0x35a600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xffbfffff 32)) $;
	Move (V_TEMP 0x35a300) (BinOp OP_RSHIFT (Var R_YMM4) (Word 183 256)) $;
	Move (V_TEMP 0x35a400) (Extract 7 0 (Var (V_TEMP 0x35a300))) $;
	Move (V_TEMP 0x35a500) (BinOp OP_AND (Var (V_TEMP 0x35a400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35a700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35a500))) $;
	Move (V_TEMP 0x35a800) (BinOp OP_LSHIFT (Var (V_TEMP 0x35a700)) (Word 0x16 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35a600)) (Var (V_TEMP 0x35a800))) $;
	Move (V_TEMP 0x35ac00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xff7fffff 32)) $;
	Move (V_TEMP 0x35a900) (BinOp OP_RSHIFT (Var R_YMM4) (Word 191 256)) $;
	Move (V_TEMP 0x35aa00) (Extract 7 0 (Var (V_TEMP 0x35a900))) $;
	Move (V_TEMP 0x35ab00) (BinOp OP_AND (Var (V_TEMP 0x35aa00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35ad00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35ab00))) $;
	Move (V_TEMP 0x35ae00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35ad00)) (Word 0x17 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35ac00)) (Var (V_TEMP 0x35ae00))) $;
	Move (V_TEMP 0x35b200) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfeffffff 32)) $;
	Move (V_TEMP 0x35af00) (BinOp OP_RSHIFT (Var R_YMM4) (Word 199 256)) $;
	Move (V_TEMP 0x35b000) (Extract 7 0 (Var (V_TEMP 0x35af00))) $;
	Move (V_TEMP 0x35b100) (BinOp OP_AND (Var (V_TEMP 0x35b000)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35b300) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35b100))) $;
	Move (V_TEMP 0x35b400) (BinOp OP_LSHIFT (Var (V_TEMP 0x35b300)) (Word 0x18 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35b200)) (Var (V_TEMP 0x35b400))) $;
	Move (V_TEMP 0x35b800) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfdffffff 32)) $;
	Move (V_TEMP 0x35b500) (BinOp OP_RSHIFT (Var R_YMM4) (Word 207 256)) $;
	Move (V_TEMP 0x35b600) (Extract 7 0 (Var (V_TEMP 0x35b500))) $;
	Move (V_TEMP 0x35b700) (BinOp OP_AND (Var (V_TEMP 0x35b600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35b900) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35b700))) $;
	Move (V_TEMP 0x35ba00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35b900)) (Word 0x19 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35b800)) (Var (V_TEMP 0x35ba00))) $;
	Move (V_TEMP 0x35be00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xfbffffff 32)) $;
	Move (V_TEMP 0x35bb00) (BinOp OP_RSHIFT (Var R_YMM4) (Word 215 256)) $;
	Move (V_TEMP 0x35bc00) (Extract 7 0 (Var (V_TEMP 0x35bb00))) $;
	Move (V_TEMP 0x35bd00) (BinOp OP_AND (Var (V_TEMP 0x35bc00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35bf00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35bd00))) $;
	Move (V_TEMP 0x35c000) (BinOp OP_LSHIFT (Var (V_TEMP 0x35bf00)) (Word 0x1a 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35be00)) (Var (V_TEMP 0x35c000))) $;
	Move (V_TEMP 0x35c400) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xf7ffffff 32)) $;
	Move (V_TEMP 0x35c100) (BinOp OP_RSHIFT (Var R_YMM4) (Word 223 256)) $;
	Move (V_TEMP 0x35c200) (Extract 7 0 (Var (V_TEMP 0x35c100))) $;
	Move (V_TEMP 0x35c300) (BinOp OP_AND (Var (V_TEMP 0x35c200)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35c500) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35c300))) $;
	Move (V_TEMP 0x35c600) (BinOp OP_LSHIFT (Var (V_TEMP 0x35c500)) (Word 0x1b 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35c400)) (Var (V_TEMP 0x35c600))) $;
	Move (V_TEMP 0x35ca00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xefffffff 32)) $;
	Move (V_TEMP 0x35c700) (BinOp OP_RSHIFT (Var R_YMM4) (Word 231 256)) $;
	Move (V_TEMP 0x35c800) (Extract 7 0 (Var (V_TEMP 0x35c700))) $;
	Move (V_TEMP 0x35c900) (BinOp OP_AND (Var (V_TEMP 0x35c800)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35cb00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35c900))) $;
	Move (V_TEMP 0x35cc00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35cb00)) (Word 0x1c 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35ca00)) (Var (V_TEMP 0x35cc00))) $;
	Move (V_TEMP 0x35d000) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xdfffffff 32)) $;
	Move (V_TEMP 0x35cd00) (BinOp OP_RSHIFT (Var R_YMM4) (Word 239 256)) $;
	Move (V_TEMP 0x35ce00) (Extract 7 0 (Var (V_TEMP 0x35cd00))) $;
	Move (V_TEMP 0x35cf00) (BinOp OP_AND (Var (V_TEMP 0x35ce00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35d100) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35cf00))) $;
	Move (V_TEMP 0x35d200) (BinOp OP_LSHIFT (Var (V_TEMP 0x35d100)) (Word 0x1d 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35d000)) (Var (V_TEMP 0x35d200))) $;
	Move (V_TEMP 0x35d600) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0xbfffffff 32)) $;
	Move (V_TEMP 0x35d300) (BinOp OP_RSHIFT (Var R_YMM4) (Word 247 256)) $;
	Move (V_TEMP 0x35d400) (Extract 7 0 (Var (V_TEMP 0x35d300))) $;
	Move (V_TEMP 0x35d500) (BinOp OP_AND (Var (V_TEMP 0x35d400)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35d700) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35d500))) $;
	Move (V_TEMP 0x35d800) (BinOp OP_LSHIFT (Var (V_TEMP 0x35d700)) (Word 0x1e 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35d600)) (Var (V_TEMP 0x35d800))) $;
	Move (V_TEMP 0x35dc00) (BinOp OP_AND (Var (V_TEMP 0x351f00)) (Word 0x7fffffff 32)) $;
	Move (V_TEMP 0x35d900) (BinOp OP_RSHIFT (Var R_YMM4) (Word 255 256)) $;
	Move (V_TEMP 0x35da00) (Extract 7 0 (Var (V_TEMP 0x35d900))) $;
	Move (V_TEMP 0x35db00) (BinOp OP_AND (Var (V_TEMP 0x35da00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x35dd00) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x35db00))) $;
	Move (V_TEMP 0x35de00) (BinOp OP_LSHIFT (Var (V_TEMP 0x35dd00)) (Word 0x1f 32)) $;
	Move (V_TEMP 0x351f00) (BinOp OP_OR (Var (V_TEMP 0x35dc00)) (Var (V_TEMP 0x35de00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029c15f: INC EAX *)
(*    2736479: INC EAX *)
| 0x29c15f => Some (2,
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0x1 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0x1 32))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c161: JNZ 0x0029c1a4 *)
(*    2736481: JNZ 0x0029c1a4 *)
| 0x29c161 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29c1a4 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029c163: VZEROUPPER *)
(*    2736483: VZEROUPPER *)
| 0x29c163 => Some (3,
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

(* 0x0029c166: RET *)
(*    2736486: RET *)
| 0x29c166 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029c170: VMOVDQU YMM1,ymmword ptr [RSI + RDX*0x1 + -0x40] *)
(*    2736496: VMOVDQU YMM1,ymmword ptr [RSI + RDX*0x1 + -0x40] *)
| 0x29c170 => Some (6,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffc0 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 32) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd800))))
)

(* 0x0029c176: VPCMPEQB YMM1,YMM1,ymmword ptr [RDI + RDX*0x1 + -0x40] *)
(*    2736502: VPCMPEQB YMM1,YMM1,ymmword ptr [RDI + RDX*0x1 + -0x40] *)
| 0x29c176 => Some (6,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffc0 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM1)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM1)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM1)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM1)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM1)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM1)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM1)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM1)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM1)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM1)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM1)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM1)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM1)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM1)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM1)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM1)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM1)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM1)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM1)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM1)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM1)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM1)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM1)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM1)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM1)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM1)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM1)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM1)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM1)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM1)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM1)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM1)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029c17c: VPMOVMSKB EAX,YMM1 *)
(*    2736508: VPMOVMSKB EAX,YMM1 *)
| 0x29c17c => Some (4,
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

(* 0x0029c180: INC EAX *)
(*    2736512: INC EAX *)
| 0x29c180 => Some (2,
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0x1 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0x1 32))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c182: JNZ 0x0029c1c0 *)
(*    2736514: JNZ 0x0029c1c0 *)
| 0x29c182 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29c1c0 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029c184: VMOVDQU YMM1,ymmword ptr [RSI + RDX*0x1 + -0x20] *)
(*    2736516: VMOVDQU YMM1,ymmword ptr [RSI + RDX*0x1 + -0x20] *)
| 0x29c184 => Some (6,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffe0 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 32) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd800))))
)

(* 0x0029c18a: VPCMPEQB YMM1,YMM1,ymmword ptr [RDI + RDX*0x1 + -0x20] *)
(*    2736522: VPCMPEQB YMM1,YMM1,ymmword ptr [RDI + RDX*0x1 + -0x20] *)
| 0x29c18a => Some (6,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffe0 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM1)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM1)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM1)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM1)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM1)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM1)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM1)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM1)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM1)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM1)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM1)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM1)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM1)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM1)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM1)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM1)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM1)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM1)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM1)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM1)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM1)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM1)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM1)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM1)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM1)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM1)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM1)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM1)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM1)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM1)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM1)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM1)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029c190: VPMOVMSKB EAX,YMM1 *)
(*    2736528: VPMOVMSKB EAX,YMM1 *)
| 0x29c190 => Some (4,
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

(* 0x0029c194: INC EAX *)
(*    2736532: INC EAX *)
| 0x29c194 => Some (2,
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0x1 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0x1 32))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c196: JNZ 0x0029c1e0 *)
(*    2736534: JNZ 0x0029c1e0 *)
| 0x29c196 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29c1e0 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029c198: VZEROUPPER *)
(*    2736536: VZEROUPPER *)
| 0x29c198 => Some (3,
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

(* 0x0029c19b: RET *)
(*    2736539: RET *)
| 0x29c19b => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029c1a0: SUB RDX,0x20 *)
(*    2736544: SUB RDX,0x20 *)
| 0x29c1a0 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDX) (Word 0x20 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Word 0x20 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Word 0x20 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x20 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDX (BinOp OP_MINUS (Var R_RDX) (Word 0x20 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c1a4: TZCNT EAX,EAX *)
(*    2736548: TZCNT EAX,EAX *)
| 0x29c1a4 => Some (4,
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

(* 0x0029c1a8: ADD RAX,RDX *)
(*    2736552: ADD RAX,RDX *)
| 0x29c1a8 => Some (3,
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

(* 0x0029c1ab: MOVZX ECX,byte ptr [RSI + RAX*0x1 + 0x60] *)
(*    2736555: MOVZX ECX,byte ptr [RSI + RAX*0x1 + 0x60] *)
| 0x29c1ab => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x60 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029c1b0: MOVZX EAX,byte ptr [RAX + 0x60] *)
(*    2736560: MOVZX EAX,byte ptr [RAX + 0x60] *)
| 0x29c1b0 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x60 64)) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 1) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029c1b4: SUB EAX,ECX *)
(*    2736564: SUB EAX,ECX *)
| 0x29c1b4 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c1b6: VZEROUPPER *)
(*    2736566: VZEROUPPER *)
| 0x29c1b6 => Some (3,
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

(* 0x0029c1b9: RET *)
(*    2736569: RET *)
| 0x29c1b9 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029c1c0: TZCNT EAX,EAX *)
(*    2736576: TZCNT EAX,EAX *)
| 0x29c1c0 => Some (4,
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

(* 0x0029c1c4: ADD EAX,EDX *)
(*    2736580: ADD EAX,EDX *)
| 0x29c1c4 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RDX))) (Extract 31 0 (Var R_RAX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RDX))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RDX)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c1c6: MOVZX ECX,byte ptr [RSI + RAX*0x1 + -0x40] *)
(*    2736582: MOVZX ECX,byte ptr [RSI + RAX*0x1 + -0x40] *)
| 0x29c1c6 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffc0 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029c1cb: MOVZX EAX,byte ptr [RDI + RAX*0x1 + -0x40] *)
(*    2736587: MOVZX EAX,byte ptr [RDI + RAX*0x1 + -0x40] *)
| 0x29c1cb => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffc0 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029c1d0: SUB EAX,ECX *)
(*    2736592: SUB EAX,ECX *)
| 0x29c1d0 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c1d2: VZEROUPPER *)
(*    2736594: VZEROUPPER *)
| 0x29c1d2 => Some (3,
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

(* 0x0029c1d5: RET *)
(*    2736597: RET *)
| 0x29c1d5 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029c1e0: TZCNT EAX,EAX *)
(*    2736608: TZCNT EAX,EAX *)
| 0x29c1e0 => Some (4,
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

(* 0x0029c1e4: ADD EAX,EDX *)
(*    2736612: ADD EAX,EDX *)
| 0x29c1e4 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RDX))) (Extract 31 0 (Var R_RAX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RDX))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RDX)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c1e6: MOVZX ECX,byte ptr [RSI + RAX*0x1 + -0x20] *)
(*    2736614: MOVZX ECX,byte ptr [RSI + RAX*0x1 + -0x20] *)
| 0x29c1e6 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffe0 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029c1eb: MOVZX EAX,byte ptr [RDI + RAX*0x1 + -0x20] *)
(*    2736619: MOVZX EAX,byte ptr [RDI + RAX*0x1 + -0x20] *)
| 0x29c1eb => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffe0 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029c1f0: SUB EAX,ECX *)
(*    2736624: SUB EAX,ECX *)
| 0x29c1f0 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c1f2: VZEROUPPER *)
(*    2736626: VZEROUPPER *)
| 0x29c1f2 => Some (3,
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

(* 0x0029c1f5: RET *)
(*    2736629: RET *)
| 0x29c1f5 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029c200: CMP EDX,0x1 *)
(*    2736640: CMP EDX,0x1 *)
| 0x29c200 => Some (3,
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

(* 0x0029c203: JBE 0x0029c280 *)
(*    2736643: JBE 0x0029c280 *)
| 0x29c203 => Some (2,
	Move (V_TEMP 0x25100) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25100))) (
		Jmp (Word 0x29c280 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029c205: MOV EAX,EDI *)
(*    2736645: MOV EAX,EDI *)
| 0x29c205 => Some (2,
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Extract 31 0 (Var R_RDI))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029c207: OR EAX,ESI *)
(*    2736647: OR EAX,ESI *)
| 0x29c207 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_OR (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RSI)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c209: AND EAX,0xfff *)
(*    2736649: AND EAX,0xfff *)
| 0x29c209 => Some (5,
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

(* 0x0029c20e: CMP EAX,0xfe0 *)
(*    2736654: CMP EAX,0xfe0 *)
| 0x29c20e => Some (5,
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

(* 0x0029c213: JG 0x0029c240 *)
(*    2736659: JG 0x0029c240 *)
| 0x29c213 => Some (2,
	Move (V_TEMP 0x26000) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	Move (V_TEMP 0x26100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Cast CAST_UNSIGNED 8 (Var R_OF)) (Cast CAST_UNSIGNED 8 (Var R_SF)))) $;
	Move (V_TEMP 0x26300) (BinOp OP_AND (Var (V_TEMP 0x26000)) (Var (V_TEMP 0x26100))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x26300))) (
		Jmp (Word 0x29c240 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029c215: VMOVDQU YMM2,ymmword ptr [RSI] *)
(*    2736661: VMOVDQU YMM2,ymmword ptr [RSI] *)
| 0x29c215 => Some (4,
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var R_RSI) LittleE 32) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd800))))
)

(* 0x0029c219: VPCMPEQB YMM2,YMM2,ymmword ptr [RDI] *)
(*    2736665: VPCMPEQB YMM2,YMM2,ymmword ptr [RDI] *)
| 0x29c219 => Some (4,
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var R_RDI) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM2)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM2)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM2)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM2)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM2)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM2)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM2)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM2)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM2)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM2)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM2)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM2)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM2)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM2)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM2)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM2)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM2)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM2)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM2)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM2)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM2)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM2)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM2)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM2)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM2)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM2)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM2)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM2)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM2)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM2)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM2)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM2)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029c21d: VPMOVMSKB EAX,YMM2 *)
(*    2736669: VPMOVMSKB EAX,YMM2 *)
| 0x29c21d => Some (4,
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

(* 0x0029c221: INC EAX *)
(*    2736673: INC EAX *)
| 0x29c221 => Some (2,
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0x1 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0x1 32))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c223: BZHI EDX,EAX,EDX *)
(*    2736675: BZHI EDX,EAX,EDX *)
| 0x29c223 => Some (5,
	Move (V_TEMP 0x481000) (Extract 7 0 (Var R_RDX)) $;
	Move (V_TEMP 0x481100) (Cast CAST_UNSIGNED 8 (BinOp OP_LE (Var (V_TEMP 0x481000)) (Word 0x20 8))) $;
	Move (V_TEMP 0x481200) (BinOp OP_MINUS (Word 0x20 8) (Var (V_TEMP 0x481000))) $;
	Move (V_TEMP 0x481400) (BinOp OP_TIMES (Var (V_TEMP 0x481100)) (Var (V_TEMP 0x481200))) $;
	Move (V_TEMP 0x481500) (BinOp OP_LSHIFT (Extract 31 0 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x481400)))) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (BinOp OP_RSHIFT (Var (V_TEMP 0x481500)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x481400))))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Word 0x1f 8) (Var (V_TEMP 0x481000))))) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8))
)

(* 0x0029c228: JNZ 0x0029c000 *)
(*    2736680: JNZ 0x0029c000 *)
| 0x29c228 => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29c000 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029c22e: XOR EAX,EAX *)
(*    2736686: XOR EAX,EAX *)
| 0x29c22e => Some (2,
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

(* 0x0029c230: VZEROUPPER *)
(*    2736688: VZEROUPPER *)
| 0x29c230 => Some (3,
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

(* 0x0029c233: RET *)
(*    2736691: RET *)
| 0x29c233 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029c240: CMP EDX,0x10 *)
(*    2736704: CMP EDX,0x10 *)
| 0x29c240 => Some (3,
	Move (V_TEMP 0x7d100) (Extract 31 0 (Var R_RDX)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d100)) (Word 0x10 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d100)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x10 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x10 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x10 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x7d300) (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x10 32)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d300)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c243: JNC 0x0029c2c3 *)
(*    2736707: JNC 0x0029c2c3 *)
| 0x29c243 => Some (2,
	Move (V_TEMP 0x24d00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24d00))) (
		Jmp (Word 0x29c2c3 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029c245: CMP EDX,0x8 *)
(*    2736709: CMP EDX,0x8 *)
| 0x29c245 => Some (3,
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

(* 0x0029c248: JNC 0x0029c2a0 *)
(*    2736712: JNC 0x0029c2a0 *)
| 0x29c248 => Some (2,
	Move (V_TEMP 0x24d00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24d00))) (
		Jmp (Word 0x29c2a0 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029c24a: CMP EDX,0x4 *)
(*    2736714: CMP EDX,0x4 *)
| 0x29c24a => Some (3,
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

(* 0x0029c24d: JC 0x0029c300 *)
(*    2736717: JC 0x0029c300 *)
| 0x29c24d => Some (6,
	If (Var R_CF) (
		Jmp (Word 0x29c300 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029c253: MOVBE EAX,dword ptr [RDI] *)
(*    2736723: MOVBE EAX,dword ptr [RDI] *)
| 0x29c253 => Some (4,
	Move (V_TEMP 0xd400) (Load (Var V_MEM64) (Var R_RDI) LittleE 4) $;
	Move (V_TEMP 0xa5900) (Var (V_TEMP 0xd400)) $;
	Move (V_TEMP 0xa5a00) (BinOp OP_AND (Var (V_TEMP 0xa5900)) (Word 0xff 32)) $;
	Move (V_TEMP 0xa5b00) (BinOp OP_LSHIFT (Var (V_TEMP 0xa5a00)) (Word 0x18 32)) $;
	Move (V_TEMP 0xa5c00) (BinOp OP_RSHIFT (Var (V_TEMP 0xa5900)) (Word 0x8 32)) $;
	Move (V_TEMP 0xa5d00) (BinOp OP_AND (Var (V_TEMP 0xa5c00)) (Word 0xff 32)) $;
	Move (V_TEMP 0xa5e00) (BinOp OP_LSHIFT (Var (V_TEMP 0xa5d00)) (Word 0x10 32)) $;
	Move (V_TEMP 0xa5f00) (BinOp OP_OR (Var (V_TEMP 0xa5b00)) (Var (V_TEMP 0xa5e00))) $;
	Move (V_TEMP 0xa6000) (BinOp OP_RSHIFT (Var (V_TEMP 0xa5900)) (Word 0x10 32)) $;
	Move (V_TEMP 0xa6100) (BinOp OP_AND (Var (V_TEMP 0xa6000)) (Word 0xff 32)) $;
	Move (V_TEMP 0xa6200) (BinOp OP_LSHIFT (Var (V_TEMP 0xa6100)) (Word 0x8 32)) $;
	Move (V_TEMP 0xa6300) (BinOp OP_OR (Var (V_TEMP 0xa5f00)) (Var (V_TEMP 0xa6200))) $;
	Move (V_TEMP 0xa6400) (BinOp OP_RSHIFT (Var (V_TEMP 0xa5900)) (Word 0x18 32)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_OR (Var (V_TEMP 0xa6300)) (Var (V_TEMP 0xa6400)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029c257: MOVBE ECX,dword ptr [RSI] *)
(*    2736727: MOVBE ECX,dword ptr [RSI] *)
| 0x29c257 => Some (4,
	Move (V_TEMP 0xd400) (Load (Var V_MEM64) (Var R_RSI) LittleE 4) $;
	Move (V_TEMP 0xa5900) (Var (V_TEMP 0xd400)) $;
	Move (V_TEMP 0xa5a00) (BinOp OP_AND (Var (V_TEMP 0xa5900)) (Word 0xff 32)) $;
	Move (V_TEMP 0xa5b00) (BinOp OP_LSHIFT (Var (V_TEMP 0xa5a00)) (Word 0x18 32)) $;
	Move (V_TEMP 0xa5c00) (BinOp OP_RSHIFT (Var (V_TEMP 0xa5900)) (Word 0x8 32)) $;
	Move (V_TEMP 0xa5d00) (BinOp OP_AND (Var (V_TEMP 0xa5c00)) (Word 0xff 32)) $;
	Move (V_TEMP 0xa5e00) (BinOp OP_LSHIFT (Var (V_TEMP 0xa5d00)) (Word 0x10 32)) $;
	Move (V_TEMP 0xa5f00) (BinOp OP_OR (Var (V_TEMP 0xa5b00)) (Var (V_TEMP 0xa5e00))) $;
	Move (V_TEMP 0xa6000) (BinOp OP_RSHIFT (Var (V_TEMP 0xa5900)) (Word 0x10 32)) $;
	Move (V_TEMP 0xa6100) (BinOp OP_AND (Var (V_TEMP 0xa6000)) (Word 0xff 32)) $;
	Move (V_TEMP 0xa6200) (BinOp OP_LSHIFT (Var (V_TEMP 0xa6100)) (Word 0x8 32)) $;
	Move (V_TEMP 0xa6300) (BinOp OP_OR (Var (V_TEMP 0xa5f00)) (Var (V_TEMP 0xa6200))) $;
	Move (V_TEMP 0xa6400) (BinOp OP_RSHIFT (Var (V_TEMP 0xa5900)) (Word 0x18 32)) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_OR (Var (V_TEMP 0xa6300)) (Var (V_TEMP 0xa6400)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029c25b: SHL RAX,0x20 *)
(*    2736731: SHL RAX,0x20 *)
| 0x29c25b => Some (4,
	Move (V_TEMP 0xda300) (BinOp OP_AND (Word 0x20 32) (Word 0x3f 32)) $;
	Move (V_TEMP 0xda400) (Var R_RAX) $;
	Move R_RAX (BinOp OP_LSHIFT (Var R_RAX) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xda300)))) $;
	Move (V_TEMP 0x5cb00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xda300)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5cc00) (BinOp OP_MINUS (Var (V_TEMP 0xda300)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5cd00) (BinOp OP_LSHIFT (Var (V_TEMP 0xda400)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x5cc00)))) $;
	Move (V_TEMP 0x5cf00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x5cd00)) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d000) (BinOp OP_XOR (Var (V_TEMP 0x5cb00)) (Word 1 8)) $;
	Move (V_TEMP 0x5d100) (BinOp OP_AND (Var (V_TEMP 0x5d000)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5d200) (BinOp OP_AND (Var (V_TEMP 0x5cb00)) (Var (V_TEMP 0x5cf00))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5d100)) (Var (V_TEMP 0x5d200)))) $;
	Move (V_TEMP 0x5d500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xda300)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5d600) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d800) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Var (V_TEMP 0x5d600))) $;
	Move (V_TEMP 0x5d900) (BinOp OP_XOR (Var (V_TEMP 0x5d500)) (Word 1 8)) $;
	Move (V_TEMP 0x5da00) (BinOp OP_AND (Var (V_TEMP 0x5d900)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5db00) (BinOp OP_AND (Var (V_TEMP 0x5d500)) (Var (V_TEMP 0x5d800))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5da00)) (Var (V_TEMP 0x5db00)))) $;
	Move (V_TEMP 0x58800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xda300)) (Word 0x0 32))) $;
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0x0029c25f: SHL RCX,0x20 *)
(*    2736735: SHL RCX,0x20 *)
| 0x29c25f => Some (4,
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

(* 0x0029c263: MOVBE EDI,dword ptr [RDI + RDX*0x1 + -0x4] *)
(*    2736739: MOVBE EDI,dword ptr [RDI + RDX*0x1 + -0x4] *)
| 0x29c263 => Some (6,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffffc 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd400) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 4) $;
	Move (V_TEMP 0xa5900) (Var (V_TEMP 0xd400)) $;
	Move (V_TEMP 0xa5a00) (BinOp OP_AND (Var (V_TEMP 0xa5900)) (Word 0xff 32)) $;
	Move (V_TEMP 0xa5b00) (BinOp OP_LSHIFT (Var (V_TEMP 0xa5a00)) (Word 0x18 32)) $;
	Move (V_TEMP 0xa5c00) (BinOp OP_RSHIFT (Var (V_TEMP 0xa5900)) (Word 0x8 32)) $;
	Move (V_TEMP 0xa5d00) (BinOp OP_AND (Var (V_TEMP 0xa5c00)) (Word 0xff 32)) $;
	Move (V_TEMP 0xa5e00) (BinOp OP_LSHIFT (Var (V_TEMP 0xa5d00)) (Word 0x10 32)) $;
	Move (V_TEMP 0xa5f00) (BinOp OP_OR (Var (V_TEMP 0xa5b00)) (Var (V_TEMP 0xa5e00))) $;
	Move (V_TEMP 0xa6000) (BinOp OP_RSHIFT (Var (V_TEMP 0xa5900)) (Word 0x10 32)) $;
	Move (V_TEMP 0xa6100) (BinOp OP_AND (Var (V_TEMP 0xa6000)) (Word 0xff 32)) $;
	Move (V_TEMP 0xa6200) (BinOp OP_LSHIFT (Var (V_TEMP 0xa6100)) (Word 0x8 32)) $;
	Move (V_TEMP 0xa6300) (BinOp OP_OR (Var (V_TEMP 0xa5f00)) (Var (V_TEMP 0xa6200))) $;
	Move (V_TEMP 0xa6400) (BinOp OP_RSHIFT (Var (V_TEMP 0xa5900)) (Word 0x18 32)) $;
	Move R_RDI (Concat (Extract 63 32 (Var R_RDI)) (BinOp OP_OR (Var (V_TEMP 0xa6300)) (Var (V_TEMP 0xa6400)))) $;
	Move R_RDI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDI)))
)

(* 0x0029c269: MOVBE ESI,dword ptr [RSI + RDX*0x1 + -0x4] *)
(*    2736745: MOVBE ESI,dword ptr [RSI + RDX*0x1 + -0x4] *)
| 0x29c269 => Some (6,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffffc 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd400) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 4) $;
	Move (V_TEMP 0xa5900) (Var (V_TEMP 0xd400)) $;
	Move (V_TEMP 0xa5a00) (BinOp OP_AND (Var (V_TEMP 0xa5900)) (Word 0xff 32)) $;
	Move (V_TEMP 0xa5b00) (BinOp OP_LSHIFT (Var (V_TEMP 0xa5a00)) (Word 0x18 32)) $;
	Move (V_TEMP 0xa5c00) (BinOp OP_RSHIFT (Var (V_TEMP 0xa5900)) (Word 0x8 32)) $;
	Move (V_TEMP 0xa5d00) (BinOp OP_AND (Var (V_TEMP 0xa5c00)) (Word 0xff 32)) $;
	Move (V_TEMP 0xa5e00) (BinOp OP_LSHIFT (Var (V_TEMP 0xa5d00)) (Word 0x10 32)) $;
	Move (V_TEMP 0xa5f00) (BinOp OP_OR (Var (V_TEMP 0xa5b00)) (Var (V_TEMP 0xa5e00))) $;
	Move (V_TEMP 0xa6000) (BinOp OP_RSHIFT (Var (V_TEMP 0xa5900)) (Word 0x10 32)) $;
	Move (V_TEMP 0xa6100) (BinOp OP_AND (Var (V_TEMP 0xa6000)) (Word 0xff 32)) $;
	Move (V_TEMP 0xa6200) (BinOp OP_LSHIFT (Var (V_TEMP 0xa6100)) (Word 0x8 32)) $;
	Move (V_TEMP 0xa6300) (BinOp OP_OR (Var (V_TEMP 0xa5f00)) (Var (V_TEMP 0xa6200))) $;
	Move (V_TEMP 0xa6400) (BinOp OP_RSHIFT (Var (V_TEMP 0xa5900)) (Word 0x18 32)) $;
	Move R_RSI (Concat (Extract 63 32 (Var R_RSI)) (BinOp OP_OR (Var (V_TEMP 0xa6300)) (Var (V_TEMP 0xa6400)))) $;
	Move R_RSI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RSI)))
)

(* 0x0029c26f: OR RAX,RDI *)
(*    2736751: OR RAX,RDI *)
| 0x29c26f => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (BinOp OP_OR (Var R_RAX) (Var R_RDI)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c272: OR RCX,RSI *)
(*    2736754: OR RCX,RSI *)
| 0x29c272 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RCX (BinOp OP_OR (Var R_RCX) (Var R_RSI)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c275: SUB RAX,RCX *)
(*    2736757: SUB RAX,RCX *)
| 0x29c275 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RAX) (Var R_RCX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Var R_RCX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Var R_RCX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_MINUS (Var R_RAX) (Var R_RCX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c278: JNZ 0x0029c290 *)
(*    2736760: JNZ 0x0029c290 *)
| 0x29c278 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29c290 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029c27a: RET *)
(*    2736762: RET *)
| 0x29c27a => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029c280: JC 0x0029c296 *)
(*    2736768: JC 0x0029c296 *)
| 0x29c280 => Some (2,
	If (Var R_CF) (
		Jmp (Word 0x29c296 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029c282: MOVZX ECX,byte ptr [RSI] *)
(*    2736770: MOVZX ECX,byte ptr [RSI] *)
| 0x29c282 => Some (3,
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var R_RSI) LittleE 1) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029c285: MOVZX EAX,byte ptr [RDI] *)
(*    2736773: MOVZX EAX,byte ptr [RDI] *)
| 0x29c285 => Some (3,
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var R_RDI) LittleE 1) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029c288: SUB EAX,ECX *)
(*    2736776: SUB EAX,ECX *)
| 0x29c288 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c28a: RET *)
(*    2736778: RET *)
| 0x29c28a => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029c290: SBB EAX,EAX *)
(*    2736784: SBB EAX,EAX *)
| 0x29c290 => Some (2,
	Move (V_TEMP 0x57700) (Cast CAST_UNSIGNED 32 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RAX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RAX))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RAX))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x57b00) (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RAX))) $;
	Move (V_TEMP 0x57c00) (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x57b00)) (Var (V_TEMP 0x57700)))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Var (V_TEMP 0x57c00)))) $;
	Move (V_TEMP 0x57e00) (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x57b00)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x57b00)) (Var (V_TEMP 0x57700))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x57b00)) (Var (V_TEMP 0x57700))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x57700)) (Word 31 32)) (Word 1 32))) (Word 1 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_OF)) (Var (V_TEMP 0x57e00)))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_MINUS (Var (V_TEMP 0x57b00)) (Var (V_TEMP 0x57700)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c292: OR EAX,0x1 *)
(*    2736786: OR EAX,0x1 *)
| 0x29c292 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_OR (Extract 31 0 (Var R_RAX)) (Word 0x1 32))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c295: RET *)
(*    2736789: RET *)
| 0x29c295 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029c296: XOR EAX,EAX *)
(*    2736790: XOR EAX,EAX *)
| 0x29c296 => Some (2,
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

(* 0x0029c298: RET *)
(*    2736792: RET *)
| 0x29c298 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029c2a0: MOVBE RAX,qword ptr [RDI] *)
(*    2736800: MOVBE RAX,qword ptr [RDI] *)
| 0x29c2a0 => Some (5,
	Move (V_TEMP 0xd500) (Load (Var V_MEM64) (Var R_RDI) LittleE 8) $;
	Move (V_TEMP 0xa7800) (Var (V_TEMP 0xd500)) $;
	Move (V_TEMP 0xa7900) (BinOp OP_AND (Var (V_TEMP 0xa7800)) (Word 0xff 64)) $;
	Move (V_TEMP 0xa7a00) (BinOp OP_LSHIFT (Var (V_TEMP 0xa7900)) (Word 56 64)) $;
	Move (V_TEMP 0xa7b00) (BinOp OP_RSHIFT (Var (V_TEMP 0xa7800)) (Word 8 64)) $;
	Move (V_TEMP 0xa7c00) (BinOp OP_AND (Var (V_TEMP 0xa7b00)) (Word 0xff 64)) $;
	Move (V_TEMP 0xa7d00) (BinOp OP_LSHIFT (Var (V_TEMP 0xa7c00)) (Word 48 64)) $;
	Move (V_TEMP 0xa7e00) (BinOp OP_OR (Var (V_TEMP 0xa7a00)) (Var (V_TEMP 0xa7d00))) $;
	Move (V_TEMP 0xa7f00) (BinOp OP_RSHIFT (Var (V_TEMP 0xa7800)) (Word 16 64)) $;
	Move (V_TEMP 0xa8000) (BinOp OP_AND (Var (V_TEMP 0xa7f00)) (Word 0xff 64)) $;
	Move (V_TEMP 0xa8100) (BinOp OP_LSHIFT (Var (V_TEMP 0xa8000)) (Word 40 64)) $;
	Move (V_TEMP 0xa8200) (BinOp OP_OR (Var (V_TEMP 0xa7e00)) (Var (V_TEMP 0xa8100))) $;
	Move (V_TEMP 0xa8300) (BinOp OP_RSHIFT (Var (V_TEMP 0xa7800)) (Word 24 64)) $;
	Move (V_TEMP 0xa8400) (BinOp OP_AND (Var (V_TEMP 0xa8300)) (Word 0xff 64)) $;
	Move (V_TEMP 0xa8500) (BinOp OP_LSHIFT (Var (V_TEMP 0xa8400)) (Word 32 64)) $;
	Move (V_TEMP 0xa8600) (BinOp OP_OR (Var (V_TEMP 0xa8200)) (Var (V_TEMP 0xa8500))) $;
	Move (V_TEMP 0xa8700) (BinOp OP_RSHIFT (Var (V_TEMP 0xa7800)) (Word 32 64)) $;
	Move (V_TEMP 0xa8800) (BinOp OP_AND (Var (V_TEMP 0xa8700)) (Word 0xff 64)) $;
	Move (V_TEMP 0xa8900) (BinOp OP_LSHIFT (Var (V_TEMP 0xa8800)) (Word 24 64)) $;
	Move (V_TEMP 0xa8a00) (BinOp OP_OR (Var (V_TEMP 0xa8600)) (Var (V_TEMP 0xa8900))) $;
	Move (V_TEMP 0xa8b00) (BinOp OP_RSHIFT (Var (V_TEMP 0xa7800)) (Word 40 64)) $;
	Move (V_TEMP 0xa8c00) (BinOp OP_AND (Var (V_TEMP 0xa8b00)) (Word 0xff 64)) $;
	Move (V_TEMP 0xa8d00) (BinOp OP_LSHIFT (Var (V_TEMP 0xa8c00)) (Word 16 64)) $;
	Move (V_TEMP 0xa8e00) (BinOp OP_OR (Var (V_TEMP 0xa8a00)) (Var (V_TEMP 0xa8d00))) $;
	Move (V_TEMP 0xa8f00) (BinOp OP_RSHIFT (Var (V_TEMP 0xa7800)) (Word 48 64)) $;
	Move (V_TEMP 0xa9000) (BinOp OP_AND (Var (V_TEMP 0xa8f00)) (Word 0xff 64)) $;
	Move (V_TEMP 0xa9100) (BinOp OP_LSHIFT (Var (V_TEMP 0xa9000)) (Word 8 64)) $;
	Move (V_TEMP 0xa9200) (BinOp OP_OR (Var (V_TEMP 0xa8e00)) (Var (V_TEMP 0xa9100))) $;
	Move (V_TEMP 0xa9300) (BinOp OP_RSHIFT (Var (V_TEMP 0xa7800)) (Word 56 64)) $;
	Move R_RAX (BinOp OP_OR (Var (V_TEMP 0xa9200)) (Var (V_TEMP 0xa9300)))
)

(* 0x0029c2a5: MOVBE RCX,qword ptr [RSI] *)
(*    2736805: MOVBE RCX,qword ptr [RSI] *)
| 0x29c2a5 => Some (5,
	Move (V_TEMP 0xd500) (Load (Var V_MEM64) (Var R_RSI) LittleE 8) $;
	Move (V_TEMP 0xa7800) (Var (V_TEMP 0xd500)) $;
	Move (V_TEMP 0xa7900) (BinOp OP_AND (Var (V_TEMP 0xa7800)) (Word 0xff 64)) $;
	Move (V_TEMP 0xa7a00) (BinOp OP_LSHIFT (Var (V_TEMP 0xa7900)) (Word 56 64)) $;
	Move (V_TEMP 0xa7b00) (BinOp OP_RSHIFT (Var (V_TEMP 0xa7800)) (Word 8 64)) $;
	Move (V_TEMP 0xa7c00) (BinOp OP_AND (Var (V_TEMP 0xa7b00)) (Word 0xff 64)) $;
	Move (V_TEMP 0xa7d00) (BinOp OP_LSHIFT (Var (V_TEMP 0xa7c00)) (Word 48 64)) $;
	Move (V_TEMP 0xa7e00) (BinOp OP_OR (Var (V_TEMP 0xa7a00)) (Var (V_TEMP 0xa7d00))) $;
	Move (V_TEMP 0xa7f00) (BinOp OP_RSHIFT (Var (V_TEMP 0xa7800)) (Word 16 64)) $;
	Move (V_TEMP 0xa8000) (BinOp OP_AND (Var (V_TEMP 0xa7f00)) (Word 0xff 64)) $;
	Move (V_TEMP 0xa8100) (BinOp OP_LSHIFT (Var (V_TEMP 0xa8000)) (Word 40 64)) $;
	Move (V_TEMP 0xa8200) (BinOp OP_OR (Var (V_TEMP 0xa7e00)) (Var (V_TEMP 0xa8100))) $;
	Move (V_TEMP 0xa8300) (BinOp OP_RSHIFT (Var (V_TEMP 0xa7800)) (Word 24 64)) $;
	Move (V_TEMP 0xa8400) (BinOp OP_AND (Var (V_TEMP 0xa8300)) (Word 0xff 64)) $;
	Move (V_TEMP 0xa8500) (BinOp OP_LSHIFT (Var (V_TEMP 0xa8400)) (Word 32 64)) $;
	Move (V_TEMP 0xa8600) (BinOp OP_OR (Var (V_TEMP 0xa8200)) (Var (V_TEMP 0xa8500))) $;
	Move (V_TEMP 0xa8700) (BinOp OP_RSHIFT (Var (V_TEMP 0xa7800)) (Word 32 64)) $;
	Move (V_TEMP 0xa8800) (BinOp OP_AND (Var (V_TEMP 0xa8700)) (Word 0xff 64)) $;
	Move (V_TEMP 0xa8900) (BinOp OP_LSHIFT (Var (V_TEMP 0xa8800)) (Word 24 64)) $;
	Move (V_TEMP 0xa8a00) (BinOp OP_OR (Var (V_TEMP 0xa8600)) (Var (V_TEMP 0xa8900))) $;
	Move (V_TEMP 0xa8b00) (BinOp OP_RSHIFT (Var (V_TEMP 0xa7800)) (Word 40 64)) $;
	Move (V_TEMP 0xa8c00) (BinOp OP_AND (Var (V_TEMP 0xa8b00)) (Word 0xff 64)) $;
	Move (V_TEMP 0xa8d00) (BinOp OP_LSHIFT (Var (V_TEMP 0xa8c00)) (Word 16 64)) $;
	Move (V_TEMP 0xa8e00) (BinOp OP_OR (Var (V_TEMP 0xa8a00)) (Var (V_TEMP 0xa8d00))) $;
	Move (V_TEMP 0xa8f00) (BinOp OP_RSHIFT (Var (V_TEMP 0xa7800)) (Word 48 64)) $;
	Move (V_TEMP 0xa9000) (BinOp OP_AND (Var (V_TEMP 0xa8f00)) (Word 0xff 64)) $;
	Move (V_TEMP 0xa9100) (BinOp OP_LSHIFT (Var (V_TEMP 0xa9000)) (Word 8 64)) $;
	Move (V_TEMP 0xa9200) (BinOp OP_OR (Var (V_TEMP 0xa8e00)) (Var (V_TEMP 0xa9100))) $;
	Move (V_TEMP 0xa9300) (BinOp OP_RSHIFT (Var (V_TEMP 0xa7800)) (Word 56 64)) $;
	Move R_RCX (BinOp OP_OR (Var (V_TEMP 0xa9200)) (Var (V_TEMP 0xa9300)))
)

(* 0x0029c2aa: SUB RAX,RCX *)
(*    2736810: SUB RAX,RCX *)
| 0x29c2aa => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RAX) (Var R_RCX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Var R_RCX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Var R_RCX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_MINUS (Var R_RAX) (Var R_RCX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c2ad: JNZ 0x0029c290 *)
(*    2736813: JNZ 0x0029c290 *)
| 0x29c2ad => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29c290 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029c2af: MOVBE RAX,qword ptr [RDI + RDX*0x1 + -0x8] *)
(*    2736815: MOVBE RAX,qword ptr [RDI + RDX*0x1 + -0x8] *)
| 0x29c2af => Some (7,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffff8 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd500) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 8) $;
	Move (V_TEMP 0xa7800) (Var (V_TEMP 0xd500)) $;
	Move (V_TEMP 0xa7900) (BinOp OP_AND (Var (V_TEMP 0xa7800)) (Word 0xff 64)) $;
	Move (V_TEMP 0xa7a00) (BinOp OP_LSHIFT (Var (V_TEMP 0xa7900)) (Word 56 64)) $;
	Move (V_TEMP 0xa7b00) (BinOp OP_RSHIFT (Var (V_TEMP 0xa7800)) (Word 8 64)) $;
	Move (V_TEMP 0xa7c00) (BinOp OP_AND (Var (V_TEMP 0xa7b00)) (Word 0xff 64)) $;
	Move (V_TEMP 0xa7d00) (BinOp OP_LSHIFT (Var (V_TEMP 0xa7c00)) (Word 48 64)) $;
	Move (V_TEMP 0xa7e00) (BinOp OP_OR (Var (V_TEMP 0xa7a00)) (Var (V_TEMP 0xa7d00))) $;
	Move (V_TEMP 0xa7f00) (BinOp OP_RSHIFT (Var (V_TEMP 0xa7800)) (Word 16 64)) $;
	Move (V_TEMP 0xa8000) (BinOp OP_AND (Var (V_TEMP 0xa7f00)) (Word 0xff 64)) $;
	Move (V_TEMP 0xa8100) (BinOp OP_LSHIFT (Var (V_TEMP 0xa8000)) (Word 40 64)) $;
	Move (V_TEMP 0xa8200) (BinOp OP_OR (Var (V_TEMP 0xa7e00)) (Var (V_TEMP 0xa8100))) $;
	Move (V_TEMP 0xa8300) (BinOp OP_RSHIFT (Var (V_TEMP 0xa7800)) (Word 24 64)) $;
	Move (V_TEMP 0xa8400) (BinOp OP_AND (Var (V_TEMP 0xa8300)) (Word 0xff 64)) $;
	Move (V_TEMP 0xa8500) (BinOp OP_LSHIFT (Var (V_TEMP 0xa8400)) (Word 32 64)) $;
	Move (V_TEMP 0xa8600) (BinOp OP_OR (Var (V_TEMP 0xa8200)) (Var (V_TEMP 0xa8500))) $;
	Move (V_TEMP 0xa8700) (BinOp OP_RSHIFT (Var (V_TEMP 0xa7800)) (Word 32 64)) $;
	Move (V_TEMP 0xa8800) (BinOp OP_AND (Var (V_TEMP 0xa8700)) (Word 0xff 64)) $;
	Move (V_TEMP 0xa8900) (BinOp OP_LSHIFT (Var (V_TEMP 0xa8800)) (Word 24 64)) $;
	Move (V_TEMP 0xa8a00) (BinOp OP_OR (Var (V_TEMP 0xa8600)) (Var (V_TEMP 0xa8900))) $;
	Move (V_TEMP 0xa8b00) (BinOp OP_RSHIFT (Var (V_TEMP 0xa7800)) (Word 40 64)) $;
	Move (V_TEMP 0xa8c00) (BinOp OP_AND (Var (V_TEMP 0xa8b00)) (Word 0xff 64)) $;
	Move (V_TEMP 0xa8d00) (BinOp OP_LSHIFT (Var (V_TEMP 0xa8c00)) (Word 16 64)) $;
	Move (V_TEMP 0xa8e00) (BinOp OP_OR (Var (V_TEMP 0xa8a00)) (Var (V_TEMP 0xa8d00))) $;
	Move (V_TEMP 0xa8f00) (BinOp OP_RSHIFT (Var (V_TEMP 0xa7800)) (Word 48 64)) $;
	Move (V_TEMP 0xa9000) (BinOp OP_AND (Var (V_TEMP 0xa8f00)) (Word 0xff 64)) $;
	Move (V_TEMP 0xa9100) (BinOp OP_LSHIFT (Var (V_TEMP 0xa9000)) (Word 8 64)) $;
	Move (V_TEMP 0xa9200) (BinOp OP_OR (Var (V_TEMP 0xa8e00)) (Var (V_TEMP 0xa9100))) $;
	Move (V_TEMP 0xa9300) (BinOp OP_RSHIFT (Var (V_TEMP 0xa7800)) (Word 56 64)) $;
	Move R_RAX (BinOp OP_OR (Var (V_TEMP 0xa9200)) (Var (V_TEMP 0xa9300)))
)

(* 0x0029c2b6: MOVBE RCX,qword ptr [RSI + RDX*0x1 + -0x8] *)
(*    2736822: MOVBE RCX,qword ptr [RSI + RDX*0x1 + -0x8] *)
| 0x29c2b6 => Some (7,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffff8 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd500) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 8) $;
	Move (V_TEMP 0xa7800) (Var (V_TEMP 0xd500)) $;
	Move (V_TEMP 0xa7900) (BinOp OP_AND (Var (V_TEMP 0xa7800)) (Word 0xff 64)) $;
	Move (V_TEMP 0xa7a00) (BinOp OP_LSHIFT (Var (V_TEMP 0xa7900)) (Word 56 64)) $;
	Move (V_TEMP 0xa7b00) (BinOp OP_RSHIFT (Var (V_TEMP 0xa7800)) (Word 8 64)) $;
	Move (V_TEMP 0xa7c00) (BinOp OP_AND (Var (V_TEMP 0xa7b00)) (Word 0xff 64)) $;
	Move (V_TEMP 0xa7d00) (BinOp OP_LSHIFT (Var (V_TEMP 0xa7c00)) (Word 48 64)) $;
	Move (V_TEMP 0xa7e00) (BinOp OP_OR (Var (V_TEMP 0xa7a00)) (Var (V_TEMP 0xa7d00))) $;
	Move (V_TEMP 0xa7f00) (BinOp OP_RSHIFT (Var (V_TEMP 0xa7800)) (Word 16 64)) $;
	Move (V_TEMP 0xa8000) (BinOp OP_AND (Var (V_TEMP 0xa7f00)) (Word 0xff 64)) $;
	Move (V_TEMP 0xa8100) (BinOp OP_LSHIFT (Var (V_TEMP 0xa8000)) (Word 40 64)) $;
	Move (V_TEMP 0xa8200) (BinOp OP_OR (Var (V_TEMP 0xa7e00)) (Var (V_TEMP 0xa8100))) $;
	Move (V_TEMP 0xa8300) (BinOp OP_RSHIFT (Var (V_TEMP 0xa7800)) (Word 24 64)) $;
	Move (V_TEMP 0xa8400) (BinOp OP_AND (Var (V_TEMP 0xa8300)) (Word 0xff 64)) $;
	Move (V_TEMP 0xa8500) (BinOp OP_LSHIFT (Var (V_TEMP 0xa8400)) (Word 32 64)) $;
	Move (V_TEMP 0xa8600) (BinOp OP_OR (Var (V_TEMP 0xa8200)) (Var (V_TEMP 0xa8500))) $;
	Move (V_TEMP 0xa8700) (BinOp OP_RSHIFT (Var (V_TEMP 0xa7800)) (Word 32 64)) $;
	Move (V_TEMP 0xa8800) (BinOp OP_AND (Var (V_TEMP 0xa8700)) (Word 0xff 64)) $;
	Move (V_TEMP 0xa8900) (BinOp OP_LSHIFT (Var (V_TEMP 0xa8800)) (Word 24 64)) $;
	Move (V_TEMP 0xa8a00) (BinOp OP_OR (Var (V_TEMP 0xa8600)) (Var (V_TEMP 0xa8900))) $;
	Move (V_TEMP 0xa8b00) (BinOp OP_RSHIFT (Var (V_TEMP 0xa7800)) (Word 40 64)) $;
	Move (V_TEMP 0xa8c00) (BinOp OP_AND (Var (V_TEMP 0xa8b00)) (Word 0xff 64)) $;
	Move (V_TEMP 0xa8d00) (BinOp OP_LSHIFT (Var (V_TEMP 0xa8c00)) (Word 16 64)) $;
	Move (V_TEMP 0xa8e00) (BinOp OP_OR (Var (V_TEMP 0xa8a00)) (Var (V_TEMP 0xa8d00))) $;
	Move (V_TEMP 0xa8f00) (BinOp OP_RSHIFT (Var (V_TEMP 0xa7800)) (Word 48 64)) $;
	Move (V_TEMP 0xa9000) (BinOp OP_AND (Var (V_TEMP 0xa8f00)) (Word 0xff 64)) $;
	Move (V_TEMP 0xa9100) (BinOp OP_LSHIFT (Var (V_TEMP 0xa9000)) (Word 8 64)) $;
	Move (V_TEMP 0xa9200) (BinOp OP_OR (Var (V_TEMP 0xa8e00)) (Var (V_TEMP 0xa9100))) $;
	Move (V_TEMP 0xa9300) (BinOp OP_RSHIFT (Var (V_TEMP 0xa7800)) (Word 56 64)) $;
	Move R_RCX (BinOp OP_OR (Var (V_TEMP 0xa9200)) (Var (V_TEMP 0xa9300)))
)

(* 0x0029c2bd: SUB RAX,RCX *)
(*    2736829: SUB RAX,RCX *)
| 0x29c2bd => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RAX) (Var R_RCX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Var R_RCX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Var R_RCX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_MINUS (Var R_RAX) (Var R_RCX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c2c0: JNZ 0x0029c290 *)
(*    2736832: JNZ 0x0029c290 *)
| 0x29c2c0 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29c290 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029c2c2: RET *)
(*    2736834: RET *)
| 0x29c2c2 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029c2c3: VMOVDQU XMM2,xmmword ptr [RSI] *)
(*    2736835: VMOVDQU XMM2,xmmword ptr [RSI] *)
| 0x29c2c3 => Some (4,
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var R_RSI) LittleE 16) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd700))))
)

(* 0x0029c2c7: VPCMPEQB XMM2,XMM2,xmmword ptr [RDI] *)
(*    2736839: VPCMPEQB XMM2,XMM2,xmmword ptr [RDI] *)
| 0x29c2c7 => Some (4,
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var R_RDI) LittleE 16) $;
	Move (V_TEMP 0x1f6600) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Extract 127 0 (Var R_YMM2))) (Extract 127 120 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Extract 127 0 (Var R_YMM2))) (Extract 119 112 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Extract 127 0 (Var R_YMM2))) (Extract 111 104 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Extract 127 0 (Var R_YMM2))) (Extract 103 96 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Extract 127 0 (Var R_YMM2))) (Extract 95 88 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Extract 127 0 (Var R_YMM2))) (Extract 87 80 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Extract 127 0 (Var R_YMM2))) (Extract 79 72 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Extract 127 0 (Var R_YMM2))) (Extract 71 64 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Extract 127 0 (Var R_YMM2))) (Extract 63 56 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Extract 127 0 (Var R_YMM2))) (Extract 55 48 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Extract 127 0 (Var R_YMM2))) (Extract 47 40 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Extract 127 0 (Var R_YMM2))) (Extract 39 32 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Extract 127 0 (Var R_YMM2))) (Extract 31 24 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Extract 127 0 (Var R_YMM2))) (Extract 23 16 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Extract 127 0 (Var R_YMM2))) (Extract 15 8 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Extract 127 0 (Var R_YMM2))) (Extract 7 0 (Var (V_TEMP 0xd700))))) (Word 0xff 8))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x1f6600))))
)

(* 0x0029c2cb: VPMOVMSKB EAX,XMM2 *)
(*    2736843: VPMOVMSKB EAX,XMM2 *)
| 0x29c2cb => Some (4,
	Move (V_TEMP 0x27ec00) (Word 0x0 16) $;
	Move (V_TEMP 0x27f000) (BinOp OP_AND (Var (V_TEMP 0x27ec00)) (Word 0xfffe 16)) $;
	Move (V_TEMP 0x27ed00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 7 128)) $;
	Move (V_TEMP 0x27ee00) (Extract 7 0 (Var (V_TEMP 0x27ed00))) $;
	Move (V_TEMP 0x27ef00) (BinOp OP_AND (Var (V_TEMP 0x27ee00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x27f100) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x27ef00))) $;
	Move (V_TEMP 0x27ec00) (BinOp OP_OR (Var (V_TEMP 0x27f000)) (Var (V_TEMP 0x27f100))) $;
	Move (V_TEMP 0x27f500) (BinOp OP_AND (Var (V_TEMP 0x27ec00)) (Word 0xfffd 16)) $;
	Move (V_TEMP 0x27f200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 15 128)) $;
	Move (V_TEMP 0x27f300) (Extract 7 0 (Var (V_TEMP 0x27f200))) $;
	Move (V_TEMP 0x27f400) (BinOp OP_AND (Var (V_TEMP 0x27f300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x27f600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x27f400))) $;
	Move (V_TEMP 0x27f700) (BinOp OP_LSHIFT (Var (V_TEMP 0x27f600)) (Word 1 16)) $;
	Move (V_TEMP 0x27ec00) (BinOp OP_OR (Var (V_TEMP 0x27f500)) (Var (V_TEMP 0x27f700))) $;
	Move (V_TEMP 0x27fb00) (BinOp OP_AND (Var (V_TEMP 0x27ec00)) (Word 0xfffb 16)) $;
	Move (V_TEMP 0x27f800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 23 128)) $;
	Move (V_TEMP 0x27f900) (Extract 7 0 (Var (V_TEMP 0x27f800))) $;
	Move (V_TEMP 0x27fa00) (BinOp OP_AND (Var (V_TEMP 0x27f900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x27fc00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x27fa00))) $;
	Move (V_TEMP 0x27fd00) (BinOp OP_LSHIFT (Var (V_TEMP 0x27fc00)) (Word 2 16)) $;
	Move (V_TEMP 0x27ec00) (BinOp OP_OR (Var (V_TEMP 0x27fb00)) (Var (V_TEMP 0x27fd00))) $;
	Move (V_TEMP 0x280100) (BinOp OP_AND (Var (V_TEMP 0x27ec00)) (Word 0xfff7 16)) $;
	Move (V_TEMP 0x27fe00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 31 128)) $;
	Move (V_TEMP 0x27ff00) (Extract 7 0 (Var (V_TEMP 0x27fe00))) $;
	Move (V_TEMP 0x280000) (BinOp OP_AND (Var (V_TEMP 0x27ff00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x280200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x280000))) $;
	Move (V_TEMP 0x280300) (BinOp OP_LSHIFT (Var (V_TEMP 0x280200)) (Word 3 16)) $;
	Move (V_TEMP 0x27ec00) (BinOp OP_OR (Var (V_TEMP 0x280100)) (Var (V_TEMP 0x280300))) $;
	Move (V_TEMP 0x280700) (BinOp OP_AND (Var (V_TEMP 0x27ec00)) (Word 0xffef 16)) $;
	Move (V_TEMP 0x280400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 39 128)) $;
	Move (V_TEMP 0x280500) (Extract 7 0 (Var (V_TEMP 0x280400))) $;
	Move (V_TEMP 0x280600) (BinOp OP_AND (Var (V_TEMP 0x280500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x280800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x280600))) $;
	Move (V_TEMP 0x280900) (BinOp OP_LSHIFT (Var (V_TEMP 0x280800)) (Word 4 16)) $;
	Move (V_TEMP 0x27ec00) (BinOp OP_OR (Var (V_TEMP 0x280700)) (Var (V_TEMP 0x280900))) $;
	Move (V_TEMP 0x280d00) (BinOp OP_AND (Var (V_TEMP 0x27ec00)) (Word 0xffdf 16)) $;
	Move (V_TEMP 0x280a00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 47 128)) $;
	Move (V_TEMP 0x280b00) (Extract 7 0 (Var (V_TEMP 0x280a00))) $;
	Move (V_TEMP 0x280c00) (BinOp OP_AND (Var (V_TEMP 0x280b00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x280e00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x280c00))) $;
	Move (V_TEMP 0x280f00) (BinOp OP_LSHIFT (Var (V_TEMP 0x280e00)) (Word 5 16)) $;
	Move (V_TEMP 0x27ec00) (BinOp OP_OR (Var (V_TEMP 0x280d00)) (Var (V_TEMP 0x280f00))) $;
	Move (V_TEMP 0x281300) (BinOp OP_AND (Var (V_TEMP 0x27ec00)) (Word 0xffbf 16)) $;
	Move (V_TEMP 0x281000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 55 128)) $;
	Move (V_TEMP 0x281100) (Extract 7 0 (Var (V_TEMP 0x281000))) $;
	Move (V_TEMP 0x281200) (BinOp OP_AND (Var (V_TEMP 0x281100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x281400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x281200))) $;
	Move (V_TEMP 0x281500) (BinOp OP_LSHIFT (Var (V_TEMP 0x281400)) (Word 6 16)) $;
	Move (V_TEMP 0x27ec00) (BinOp OP_OR (Var (V_TEMP 0x281300)) (Var (V_TEMP 0x281500))) $;
	Move (V_TEMP 0x281900) (BinOp OP_AND (Var (V_TEMP 0x27ec00)) (Word 0xff7f 16)) $;
	Move (V_TEMP 0x281600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 63 128)) $;
	Move (V_TEMP 0x281700) (Extract 7 0 (Var (V_TEMP 0x281600))) $;
	Move (V_TEMP 0x281800) (BinOp OP_AND (Var (V_TEMP 0x281700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x281a00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x281800))) $;
	Move (V_TEMP 0x281b00) (BinOp OP_LSHIFT (Var (V_TEMP 0x281a00)) (Word 7 16)) $;
	Move (V_TEMP 0x27ec00) (BinOp OP_OR (Var (V_TEMP 0x281900)) (Var (V_TEMP 0x281b00))) $;
	Move (V_TEMP 0x281f00) (BinOp OP_AND (Var (V_TEMP 0x27ec00)) (Word 0xfeff 16)) $;
	Move (V_TEMP 0x281c00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 71 128)) $;
	Move (V_TEMP 0x281d00) (Extract 7 0 (Var (V_TEMP 0x281c00))) $;
	Move (V_TEMP 0x281e00) (BinOp OP_AND (Var (V_TEMP 0x281d00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x282000) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x281e00))) $;
	Move (V_TEMP 0x282100) (BinOp OP_LSHIFT (Var (V_TEMP 0x282000)) (Word 8 16)) $;
	Move (V_TEMP 0x27ec00) (BinOp OP_OR (Var (V_TEMP 0x281f00)) (Var (V_TEMP 0x282100))) $;
	Move (V_TEMP 0x282500) (BinOp OP_AND (Var (V_TEMP 0x27ec00)) (Word 0xfdff 16)) $;
	Move (V_TEMP 0x282200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 79 128)) $;
	Move (V_TEMP 0x282300) (Extract 7 0 (Var (V_TEMP 0x282200))) $;
	Move (V_TEMP 0x282400) (BinOp OP_AND (Var (V_TEMP 0x282300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x282600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x282400))) $;
	Move (V_TEMP 0x282700) (BinOp OP_LSHIFT (Var (V_TEMP 0x282600)) (Word 9 16)) $;
	Move (V_TEMP 0x27ec00) (BinOp OP_OR (Var (V_TEMP 0x282500)) (Var (V_TEMP 0x282700))) $;
	Move (V_TEMP 0x282b00) (BinOp OP_AND (Var (V_TEMP 0x27ec00)) (Word 0xfbff 16)) $;
	Move (V_TEMP 0x282800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 87 128)) $;
	Move (V_TEMP 0x282900) (Extract 7 0 (Var (V_TEMP 0x282800))) $;
	Move (V_TEMP 0x282a00) (BinOp OP_AND (Var (V_TEMP 0x282900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x282c00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x282a00))) $;
	Move (V_TEMP 0x282d00) (BinOp OP_LSHIFT (Var (V_TEMP 0x282c00)) (Word 10 16)) $;
	Move (V_TEMP 0x27ec00) (BinOp OP_OR (Var (V_TEMP 0x282b00)) (Var (V_TEMP 0x282d00))) $;
	Move (V_TEMP 0x283100) (BinOp OP_AND (Var (V_TEMP 0x27ec00)) (Word 0xf7ff 16)) $;
	Move (V_TEMP 0x282e00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 95 128)) $;
	Move (V_TEMP 0x282f00) (Extract 7 0 (Var (V_TEMP 0x282e00))) $;
	Move (V_TEMP 0x283000) (BinOp OP_AND (Var (V_TEMP 0x282f00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x283200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x283000))) $;
	Move (V_TEMP 0x283300) (BinOp OP_LSHIFT (Var (V_TEMP 0x283200)) (Word 11 16)) $;
	Move (V_TEMP 0x27ec00) (BinOp OP_OR (Var (V_TEMP 0x283100)) (Var (V_TEMP 0x283300))) $;
	Move (V_TEMP 0x283700) (BinOp OP_AND (Var (V_TEMP 0x27ec00)) (Word 0xefff 16)) $;
	Move (V_TEMP 0x283400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 103 128)) $;
	Move (V_TEMP 0x283500) (Extract 7 0 (Var (V_TEMP 0x283400))) $;
	Move (V_TEMP 0x283600) (BinOp OP_AND (Var (V_TEMP 0x283500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x283800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x283600))) $;
	Move (V_TEMP 0x283900) (BinOp OP_LSHIFT (Var (V_TEMP 0x283800)) (Word 12 16)) $;
	Move (V_TEMP 0x27ec00) (BinOp OP_OR (Var (V_TEMP 0x283700)) (Var (V_TEMP 0x283900))) $;
	Move (V_TEMP 0x283d00) (BinOp OP_AND (Var (V_TEMP 0x27ec00)) (Word 0xdfff 16)) $;
	Move (V_TEMP 0x283a00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 111 128)) $;
	Move (V_TEMP 0x283b00) (Extract 7 0 (Var (V_TEMP 0x283a00))) $;
	Move (V_TEMP 0x283c00) (BinOp OP_AND (Var (V_TEMP 0x283b00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x283e00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x283c00))) $;
	Move (V_TEMP 0x283f00) (BinOp OP_LSHIFT (Var (V_TEMP 0x283e00)) (Word 13 16)) $;
	Move (V_TEMP 0x27ec00) (BinOp OP_OR (Var (V_TEMP 0x283d00)) (Var (V_TEMP 0x283f00))) $;
	Move (V_TEMP 0x284300) (BinOp OP_AND (Var (V_TEMP 0x27ec00)) (Word 0xbfff 16)) $;
	Move (V_TEMP 0x284000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 119 128)) $;
	Move (V_TEMP 0x284100) (Extract 7 0 (Var (V_TEMP 0x284000))) $;
	Move (V_TEMP 0x284200) (BinOp OP_AND (Var (V_TEMP 0x284100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x284400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x284200))) $;
	Move (V_TEMP 0x284500) (BinOp OP_LSHIFT (Var (V_TEMP 0x284400)) (Word 14 16)) $;
	Move (V_TEMP 0x27ec00) (BinOp OP_OR (Var (V_TEMP 0x284300)) (Var (V_TEMP 0x284500))) $;
	Move (V_TEMP 0x284900) (BinOp OP_AND (Var (V_TEMP 0x27ec00)) (Word 0x7fff 16)) $;
	Move (V_TEMP 0x284600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 127 128)) $;
	Move (V_TEMP 0x284700) (Extract 7 0 (Var (V_TEMP 0x284600))) $;
	Move (V_TEMP 0x284800) (BinOp OP_AND (Var (V_TEMP 0x284700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x284a00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x284800))) $;
	Move (V_TEMP 0x284b00) (BinOp OP_LSHIFT (Var (V_TEMP 0x284a00)) (Word 15 16)) $;
	Move (V_TEMP 0x27ec00) (BinOp OP_OR (Var (V_TEMP 0x284900)) (Var (V_TEMP 0x284b00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x27ec00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029c2cf: SUB EAX,0xffff *)
(*    2736847: SUB EAX,0xffff *)
| 0x29c2cf => Some (5,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RAX)) (Word 0xffff 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Word 0xffff 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Word 0xffff 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xffff 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Word 0xffff 32))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c2d4: JNZ 0x0029c000 *)
(*    2736852: JNZ 0x0029c000 *)
| 0x29c2d4 => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29c000 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029c2da: VMOVDQU XMM2,xmmword ptr [RSI + RDX*0x1 + -0x10] *)
(*    2736858: VMOVDQU XMM2,xmmword ptr [RSI + RDX*0x1 + -0x10] *)
| 0x29c2da => Some (6,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffff0 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 16) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd700))))
)

(* 0x0029c2e0: LEA RDI,[RDI + RDX*0x1 + -0x10] *)
(*    2736864: LEA RDI,[RDI + RDX*0x1 + -0x10] *)
| 0x29c2e0 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffff0 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move R_RDI (Var (V_TEMP 0xa100))
)

(* 0x0029c2e5: LEA RSI,[RSI + RDX*0x1 + -0x10] *)
(*    2736869: LEA RSI,[RSI + RDX*0x1 + -0x10] *)
| 0x29c2e5 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xfffffffffffffff0 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move R_RSI (Var (V_TEMP 0xa100))
)

(* 0x0029c2ea: VPCMPEQB XMM2,XMM2,xmmword ptr [RDI] *)
(*    2736874: VPCMPEQB XMM2,XMM2,xmmword ptr [RDI] *)
| 0x29c2ea => Some (4,
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var R_RDI) LittleE 16) $;
	Move (V_TEMP 0x1f6600) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Extract 127 0 (Var R_YMM2))) (Extract 127 120 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Extract 127 0 (Var R_YMM2))) (Extract 119 112 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Extract 127 0 (Var R_YMM2))) (Extract 111 104 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Extract 127 0 (Var R_YMM2))) (Extract 103 96 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Extract 127 0 (Var R_YMM2))) (Extract 95 88 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Extract 127 0 (Var R_YMM2))) (Extract 87 80 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Extract 127 0 (Var R_YMM2))) (Extract 79 72 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Extract 127 0 (Var R_YMM2))) (Extract 71 64 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Extract 127 0 (Var R_YMM2))) (Extract 63 56 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Extract 127 0 (Var R_YMM2))) (Extract 55 48 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Extract 127 0 (Var R_YMM2))) (Extract 47 40 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Extract 127 0 (Var R_YMM2))) (Extract 39 32 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Extract 127 0 (Var R_YMM2))) (Extract 31 24 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Extract 127 0 (Var R_YMM2))) (Extract 23 16 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Extract 127 0 (Var R_YMM2))) (Extract 15 8 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Extract 127 0 (Var R_YMM2))) (Extract 7 0 (Var (V_TEMP 0xd700))))) (Word 0xff 8))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x1f6600))))
)

(* 0x0029c2ee: VPMOVMSKB EAX,XMM2 *)
(*    2736878: VPMOVMSKB EAX,XMM2 *)
| 0x29c2ee => Some (4,
	Move (V_TEMP 0x27ec00) (Word 0x0 16) $;
	Move (V_TEMP 0x27f000) (BinOp OP_AND (Var (V_TEMP 0x27ec00)) (Word 0xfffe 16)) $;
	Move (V_TEMP 0x27ed00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 7 128)) $;
	Move (V_TEMP 0x27ee00) (Extract 7 0 (Var (V_TEMP 0x27ed00))) $;
	Move (V_TEMP 0x27ef00) (BinOp OP_AND (Var (V_TEMP 0x27ee00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x27f100) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x27ef00))) $;
	Move (V_TEMP 0x27ec00) (BinOp OP_OR (Var (V_TEMP 0x27f000)) (Var (V_TEMP 0x27f100))) $;
	Move (V_TEMP 0x27f500) (BinOp OP_AND (Var (V_TEMP 0x27ec00)) (Word 0xfffd 16)) $;
	Move (V_TEMP 0x27f200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 15 128)) $;
	Move (V_TEMP 0x27f300) (Extract 7 0 (Var (V_TEMP 0x27f200))) $;
	Move (V_TEMP 0x27f400) (BinOp OP_AND (Var (V_TEMP 0x27f300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x27f600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x27f400))) $;
	Move (V_TEMP 0x27f700) (BinOp OP_LSHIFT (Var (V_TEMP 0x27f600)) (Word 1 16)) $;
	Move (V_TEMP 0x27ec00) (BinOp OP_OR (Var (V_TEMP 0x27f500)) (Var (V_TEMP 0x27f700))) $;
	Move (V_TEMP 0x27fb00) (BinOp OP_AND (Var (V_TEMP 0x27ec00)) (Word 0xfffb 16)) $;
	Move (V_TEMP 0x27f800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 23 128)) $;
	Move (V_TEMP 0x27f900) (Extract 7 0 (Var (V_TEMP 0x27f800))) $;
	Move (V_TEMP 0x27fa00) (BinOp OP_AND (Var (V_TEMP 0x27f900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x27fc00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x27fa00))) $;
	Move (V_TEMP 0x27fd00) (BinOp OP_LSHIFT (Var (V_TEMP 0x27fc00)) (Word 2 16)) $;
	Move (V_TEMP 0x27ec00) (BinOp OP_OR (Var (V_TEMP 0x27fb00)) (Var (V_TEMP 0x27fd00))) $;
	Move (V_TEMP 0x280100) (BinOp OP_AND (Var (V_TEMP 0x27ec00)) (Word 0xfff7 16)) $;
	Move (V_TEMP 0x27fe00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 31 128)) $;
	Move (V_TEMP 0x27ff00) (Extract 7 0 (Var (V_TEMP 0x27fe00))) $;
	Move (V_TEMP 0x280000) (BinOp OP_AND (Var (V_TEMP 0x27ff00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x280200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x280000))) $;
	Move (V_TEMP 0x280300) (BinOp OP_LSHIFT (Var (V_TEMP 0x280200)) (Word 3 16)) $;
	Move (V_TEMP 0x27ec00) (BinOp OP_OR (Var (V_TEMP 0x280100)) (Var (V_TEMP 0x280300))) $;
	Move (V_TEMP 0x280700) (BinOp OP_AND (Var (V_TEMP 0x27ec00)) (Word 0xffef 16)) $;
	Move (V_TEMP 0x280400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 39 128)) $;
	Move (V_TEMP 0x280500) (Extract 7 0 (Var (V_TEMP 0x280400))) $;
	Move (V_TEMP 0x280600) (BinOp OP_AND (Var (V_TEMP 0x280500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x280800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x280600))) $;
	Move (V_TEMP 0x280900) (BinOp OP_LSHIFT (Var (V_TEMP 0x280800)) (Word 4 16)) $;
	Move (V_TEMP 0x27ec00) (BinOp OP_OR (Var (V_TEMP 0x280700)) (Var (V_TEMP 0x280900))) $;
	Move (V_TEMP 0x280d00) (BinOp OP_AND (Var (V_TEMP 0x27ec00)) (Word 0xffdf 16)) $;
	Move (V_TEMP 0x280a00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 47 128)) $;
	Move (V_TEMP 0x280b00) (Extract 7 0 (Var (V_TEMP 0x280a00))) $;
	Move (V_TEMP 0x280c00) (BinOp OP_AND (Var (V_TEMP 0x280b00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x280e00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x280c00))) $;
	Move (V_TEMP 0x280f00) (BinOp OP_LSHIFT (Var (V_TEMP 0x280e00)) (Word 5 16)) $;
	Move (V_TEMP 0x27ec00) (BinOp OP_OR (Var (V_TEMP 0x280d00)) (Var (V_TEMP 0x280f00))) $;
	Move (V_TEMP 0x281300) (BinOp OP_AND (Var (V_TEMP 0x27ec00)) (Word 0xffbf 16)) $;
	Move (V_TEMP 0x281000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 55 128)) $;
	Move (V_TEMP 0x281100) (Extract 7 0 (Var (V_TEMP 0x281000))) $;
	Move (V_TEMP 0x281200) (BinOp OP_AND (Var (V_TEMP 0x281100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x281400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x281200))) $;
	Move (V_TEMP 0x281500) (BinOp OP_LSHIFT (Var (V_TEMP 0x281400)) (Word 6 16)) $;
	Move (V_TEMP 0x27ec00) (BinOp OP_OR (Var (V_TEMP 0x281300)) (Var (V_TEMP 0x281500))) $;
	Move (V_TEMP 0x281900) (BinOp OP_AND (Var (V_TEMP 0x27ec00)) (Word 0xff7f 16)) $;
	Move (V_TEMP 0x281600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 63 128)) $;
	Move (V_TEMP 0x281700) (Extract 7 0 (Var (V_TEMP 0x281600))) $;
	Move (V_TEMP 0x281800) (BinOp OP_AND (Var (V_TEMP 0x281700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x281a00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x281800))) $;
	Move (V_TEMP 0x281b00) (BinOp OP_LSHIFT (Var (V_TEMP 0x281a00)) (Word 7 16)) $;
	Move (V_TEMP 0x27ec00) (BinOp OP_OR (Var (V_TEMP 0x281900)) (Var (V_TEMP 0x281b00))) $;
	Move (V_TEMP 0x281f00) (BinOp OP_AND (Var (V_TEMP 0x27ec00)) (Word 0xfeff 16)) $;
	Move (V_TEMP 0x281c00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 71 128)) $;
	Move (V_TEMP 0x281d00) (Extract 7 0 (Var (V_TEMP 0x281c00))) $;
	Move (V_TEMP 0x281e00) (BinOp OP_AND (Var (V_TEMP 0x281d00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x282000) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x281e00))) $;
	Move (V_TEMP 0x282100) (BinOp OP_LSHIFT (Var (V_TEMP 0x282000)) (Word 8 16)) $;
	Move (V_TEMP 0x27ec00) (BinOp OP_OR (Var (V_TEMP 0x281f00)) (Var (V_TEMP 0x282100))) $;
	Move (V_TEMP 0x282500) (BinOp OP_AND (Var (V_TEMP 0x27ec00)) (Word 0xfdff 16)) $;
	Move (V_TEMP 0x282200) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 79 128)) $;
	Move (V_TEMP 0x282300) (Extract 7 0 (Var (V_TEMP 0x282200))) $;
	Move (V_TEMP 0x282400) (BinOp OP_AND (Var (V_TEMP 0x282300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x282600) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x282400))) $;
	Move (V_TEMP 0x282700) (BinOp OP_LSHIFT (Var (V_TEMP 0x282600)) (Word 9 16)) $;
	Move (V_TEMP 0x27ec00) (BinOp OP_OR (Var (V_TEMP 0x282500)) (Var (V_TEMP 0x282700))) $;
	Move (V_TEMP 0x282b00) (BinOp OP_AND (Var (V_TEMP 0x27ec00)) (Word 0xfbff 16)) $;
	Move (V_TEMP 0x282800) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 87 128)) $;
	Move (V_TEMP 0x282900) (Extract 7 0 (Var (V_TEMP 0x282800))) $;
	Move (V_TEMP 0x282a00) (BinOp OP_AND (Var (V_TEMP 0x282900)) (Word 0x1 8)) $;
	Move (V_TEMP 0x282c00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x282a00))) $;
	Move (V_TEMP 0x282d00) (BinOp OP_LSHIFT (Var (V_TEMP 0x282c00)) (Word 10 16)) $;
	Move (V_TEMP 0x27ec00) (BinOp OP_OR (Var (V_TEMP 0x282b00)) (Var (V_TEMP 0x282d00))) $;
	Move (V_TEMP 0x283100) (BinOp OP_AND (Var (V_TEMP 0x27ec00)) (Word 0xf7ff 16)) $;
	Move (V_TEMP 0x282e00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 95 128)) $;
	Move (V_TEMP 0x282f00) (Extract 7 0 (Var (V_TEMP 0x282e00))) $;
	Move (V_TEMP 0x283000) (BinOp OP_AND (Var (V_TEMP 0x282f00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x283200) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x283000))) $;
	Move (V_TEMP 0x283300) (BinOp OP_LSHIFT (Var (V_TEMP 0x283200)) (Word 11 16)) $;
	Move (V_TEMP 0x27ec00) (BinOp OP_OR (Var (V_TEMP 0x283100)) (Var (V_TEMP 0x283300))) $;
	Move (V_TEMP 0x283700) (BinOp OP_AND (Var (V_TEMP 0x27ec00)) (Word 0xefff 16)) $;
	Move (V_TEMP 0x283400) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 103 128)) $;
	Move (V_TEMP 0x283500) (Extract 7 0 (Var (V_TEMP 0x283400))) $;
	Move (V_TEMP 0x283600) (BinOp OP_AND (Var (V_TEMP 0x283500)) (Word 0x1 8)) $;
	Move (V_TEMP 0x283800) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x283600))) $;
	Move (V_TEMP 0x283900) (BinOp OP_LSHIFT (Var (V_TEMP 0x283800)) (Word 12 16)) $;
	Move (V_TEMP 0x27ec00) (BinOp OP_OR (Var (V_TEMP 0x283700)) (Var (V_TEMP 0x283900))) $;
	Move (V_TEMP 0x283d00) (BinOp OP_AND (Var (V_TEMP 0x27ec00)) (Word 0xdfff 16)) $;
	Move (V_TEMP 0x283a00) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 111 128)) $;
	Move (V_TEMP 0x283b00) (Extract 7 0 (Var (V_TEMP 0x283a00))) $;
	Move (V_TEMP 0x283c00) (BinOp OP_AND (Var (V_TEMP 0x283b00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x283e00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x283c00))) $;
	Move (V_TEMP 0x283f00) (BinOp OP_LSHIFT (Var (V_TEMP 0x283e00)) (Word 13 16)) $;
	Move (V_TEMP 0x27ec00) (BinOp OP_OR (Var (V_TEMP 0x283d00)) (Var (V_TEMP 0x283f00))) $;
	Move (V_TEMP 0x284300) (BinOp OP_AND (Var (V_TEMP 0x27ec00)) (Word 0xbfff 16)) $;
	Move (V_TEMP 0x284000) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 119 128)) $;
	Move (V_TEMP 0x284100) (Extract 7 0 (Var (V_TEMP 0x284000))) $;
	Move (V_TEMP 0x284200) (BinOp OP_AND (Var (V_TEMP 0x284100)) (Word 0x1 8)) $;
	Move (V_TEMP 0x284400) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x284200))) $;
	Move (V_TEMP 0x284500) (BinOp OP_LSHIFT (Var (V_TEMP 0x284400)) (Word 14 16)) $;
	Move (V_TEMP 0x27ec00) (BinOp OP_OR (Var (V_TEMP 0x284300)) (Var (V_TEMP 0x284500))) $;
	Move (V_TEMP 0x284900) (BinOp OP_AND (Var (V_TEMP 0x27ec00)) (Word 0x7fff 16)) $;
	Move (V_TEMP 0x284600) (BinOp OP_RSHIFT (Extract 127 0 (Var R_YMM2)) (Word 127 128)) $;
	Move (V_TEMP 0x284700) (Extract 7 0 (Var (V_TEMP 0x284600))) $;
	Move (V_TEMP 0x284800) (BinOp OP_AND (Var (V_TEMP 0x284700)) (Word 0x1 8)) $;
	Move (V_TEMP 0x284a00) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0x284800))) $;
	Move (V_TEMP 0x284b00) (BinOp OP_LSHIFT (Var (V_TEMP 0x284a00)) (Word 15 16)) $;
	Move (V_TEMP 0x27ec00) (BinOp OP_OR (Var (V_TEMP 0x284900)) (Var (V_TEMP 0x284b00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x27ec00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029c2f2: SUB EAX,0xffff *)
(*    2736882: SUB EAX,0xffff *)
| 0x29c2f2 => Some (5,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RAX)) (Word 0xffff 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Word 0xffff 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Word 0xffff 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xffff 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Word 0xffff 32))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c2f7: JNZ 0x0029c000 *)
(*    2736887: JNZ 0x0029c000 *)
| 0x29c2f7 => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29c000 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029c2fd: RET *)
(*    2736893: RET *)
| 0x29c2fd => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029c300: MOVZX EAX,word ptr [RDI] *)
(*    2736896: MOVZX EAX,word ptr [RDI] *)
| 0x29c300 => Some (3,
	Move (V_TEMP 0x23c00) (Load (Var V_MEM64) (Var R_RDI) LittleE 2) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23c00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029c303: MOVZX ECX,word ptr [RSI] *)
(*    2736899: MOVZX ECX,word ptr [RSI] *)
| 0x29c303 => Some (3,
	Move (V_TEMP 0x23c00) (Load (Var V_MEM64) (Var R_RSI) LittleE 2) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23c00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029c306: BSWAP EAX *)
(*    2736902: BSWAP EAX *)
| 0x29c306 => Some (2,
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

(* 0x0029c308: BSWAP ECX *)
(*    2736904: BSWAP ECX *)
| 0x29c308 => Some (2,
	Move (V_TEMP 0x6a200) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff000000 32)) $;
	Move (V_TEMP 0x6a400) (BinOp OP_RSHIFT (Var (V_TEMP 0x6a200)) (Word 0x18 32)) $;
	Move (V_TEMP 0x6a500) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff0000 32)) $;
	Move (V_TEMP 0x6a600) (BinOp OP_RSHIFT (Var (V_TEMP 0x6a500)) (Word 0x8 32)) $;
	Move (V_TEMP 0x6a400) (BinOp OP_OR (Var (V_TEMP 0x6a400)) (Var (V_TEMP 0x6a600))) $;
	Move (V_TEMP 0x6a800) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff00 32)) $;
	Move (V_TEMP 0x6a900) (BinOp OP_LSHIFT (Var (V_TEMP 0x6a800)) (Word 0x8 32)) $;
	Move (V_TEMP 0x6a400) (BinOp OP_OR (Var (V_TEMP 0x6a400)) (Var (V_TEMP 0x6a900))) $;
	Move (V_TEMP 0x6ab00) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x6ac00) (BinOp OP_LSHIFT (Var (V_TEMP 0x6ab00)) (Word 0x18 32)) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_OR (Var (V_TEMP 0x6a400)) (Var (V_TEMP 0x6ac00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029c30a: SHR EAX,0x1 *)
(*    2736906: SHR EAX,0x1 *)
| 0x29c30a => Some (2,
	Move (V_TEMP 0xe0f00) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0x1 32)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xe0f00)) (Word 0x0 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 0x1 32))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c30c: SHR ECX,0x1 *)
(*    2736908: SHR ECX,0x1 *)
| 0x29c30c => Some (2,
	Move (V_TEMP 0xe0f00) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0x1 32)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xe0f00)) (Word 0x0 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 0x1 32))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c30e: MOVZX EDI,byte ptr [RDI + RDX*0x1 + -0x1] *)
(*    2736910: MOVZX EDI,byte ptr [RDI + RDX*0x1 + -0x1] *)
| 0x29c30e => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffff 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RDI (Concat (Extract 63 32 (Var R_RDI)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RDI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDI)))
)

(* 0x0029c313: MOVZX ESI,byte ptr [RSI + RDX*0x1 + -0x1] *)
(*    2736915: MOVZX ESI,byte ptr [RSI + RDX*0x1 + -0x1] *)
| 0x29c313 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffff 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RSI (Concat (Extract 63 32 (Var R_RSI)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RSI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RSI)))
)

(* 0x0029c318: OR EAX,EDI *)
(*    2736920: OR EAX,EDI *)
| 0x29c318 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_OR (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RDI)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c31a: OR ECX,ESI *)
(*    2736922: OR ECX,ESI *)
| 0x29c31a => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_OR (Extract 31 0 (Var R_RCX)) (Extract 31 0 (Var R_RSI)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c31c: SUB EAX,ECX *)
(*    2736924: SUB EAX,ECX *)
| 0x29c31c => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029c31e: RET *)
(*    2736926: RET *)
| 0x29c31e => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx memcmp_avx2_amd64.
Proof. Picinae_typecheck. Qed.
