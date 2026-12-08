(* Automatically generated with pcode2coq
arch: amd64
file: libc.so.6
SHA256: 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
function: FUN_0029ec50
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition strcmp_avx2_amd64 : program := fun _ a => match a with

(* 0x0029ec50: ENDBR64 *)
(*    2747472: ENDBR64 *)
| 0x29ec50 => Some (4,
	Nop
)

(* 0x0029ec54: VPXOR XMM15,XMM15,XMM15 *)
(*    2747476: VPXOR XMM15,XMM15,XMM15 *)
| 0x29ec54 => Some (5,
	Move (V_TEMP 0x265100) (BinOp OP_XOR (Extract 127 0 (Var R_YMM15)) (Extract 127 0 (Var R_YMM15))) $;
	Move R_YMM15 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x265100))))
)

(* 0x0029ec59: MOV EAX,EDI *)
(*    2747481: MOV EAX,EDI *)
| 0x29ec59 => Some (2,
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Extract 31 0 (Var R_RDI))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029ec5b: OR EAX,ESI *)
(*    2747483: OR EAX,ESI *)
| 0x29ec5b => Some (2,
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

(* 0x0029ec5d: SHL EAX,0x14 *)
(*    2747485: SHL EAX,0x14 *)
| 0x29ec5d => Some (3,
	Move (V_TEMP 0xd9700) (BinOp OP_AND (Word 0x14 32) (Word 0x1f 32)) $;
	Move (V_TEMP 0xd9800) (Extract 31 0 (Var R_RAX)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_LSHIFT (Extract 31 0 (Var R_RAX)) (Var (V_TEMP 0xd9700)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move (V_TEMP 0x5cb00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xd9700)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5cc00) (BinOp OP_MINUS (Var (V_TEMP 0xd9700)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5cd00) (BinOp OP_LSHIFT (Var (V_TEMP 0xd9800)) (Var (V_TEMP 0x5cc00))) $;
	Move (V_TEMP 0x5cf00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x5cd00)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5d000) (BinOp OP_XOR (Var (V_TEMP 0x5cb00)) (Word 1 8)) $;
	Move (V_TEMP 0x5d100) (BinOp OP_AND (Var (V_TEMP 0x5d000)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5d200) (BinOp OP_AND (Var (V_TEMP 0x5cb00)) (Var (V_TEMP 0x5cf00))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5d100)) (Var (V_TEMP 0x5d200)))) $;
	Move (V_TEMP 0x5d500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xd9700)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5d600) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5d800) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Var (V_TEMP 0x5d600))) $;
	Move (V_TEMP 0x5d900) (BinOp OP_XOR (Var (V_TEMP 0x5d500)) (Word 1 8)) $;
	Move (V_TEMP 0x5da00) (BinOp OP_AND (Var (V_TEMP 0x5d900)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5db00) (BinOp OP_AND (Var (V_TEMP 0x5d500)) (Var (V_TEMP 0x5d800))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5da00)) (Var (V_TEMP 0x5db00)))) $;
	Move (V_TEMP 0x58800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xd9700)) (Word 0x0 32))) $;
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

(* 0x0029ec60: CMP EAX,0xf8000000 *)
(*    2747488: CMP EAX,0xf8000000 *)
| 0x29ec60 => Some (5,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RAX)) (Word 0xf8000000 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Word 0xf8000000 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Word 0xf8000000 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xf8000000 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x7bf00) (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Word 0xf8000000 32)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7bf00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7bf00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7bf00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029ec65: JA 0x0029ef90 *)
(*    2747493: JA 0x0029ef90 *)
| 0x29ec65 => Some (6,
	Move (V_TEMP 0x25200) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x25400) (BinOp OP_XOR (Var (V_TEMP 0x25200)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25400))) (
		Jmp (Word 0x29ef90 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029ec6b: VMOVDQU YMM0,ymmword ptr [RDI] *)
(*    2747499: VMOVDQU YMM0,ymmword ptr [RDI] *)
| 0x29ec6b => Some (4,
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var R_RDI) LittleE 32) $;
	Move R_YMM0 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd800))))
)

(* 0x0029ec6f: VPCMPEQB YMM1,YMM0,ymmword ptr [RSI] *)
(*    2747503: VPCMPEQB YMM1,YMM0,ymmword ptr [RSI] *)
| 0x29ec6f => Some (4,
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var R_RSI) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM0)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM0)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM0)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM0)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM0)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM0)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM0)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM0)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM0)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM0)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM0)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM0)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM0)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM0)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM0)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM0)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029ec73: VPCMPEQB YMM2,YMM15,YMM0 *)
(*    2747507: VPCMPEQB YMM2,YMM15,YMM0 *)
| 0x29ec73 => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM15)) (Extract 255 248 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM15)) (Extract 247 240 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM15)) (Extract 239 232 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM15)) (Extract 231 224 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM15)) (Extract 223 216 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM15)) (Extract 215 208 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM15)) (Extract 207 200 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM15)) (Extract 199 192 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM15)) (Extract 191 184 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM15)) (Extract 183 176 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM15)) (Extract 175 168 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM15)) (Extract 167 160 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM15)) (Extract 159 152 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM15)) (Extract 151 144 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM15)) (Extract 143 136 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM15)) (Extract 135 128 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM15)) (Extract 127 120 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM15)) (Extract 119 112 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM15)) (Extract 111 104 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM15)) (Extract 103 96 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM15)) (Extract 95 88 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM15)) (Extract 87 80 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM15)) (Extract 79 72 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM15)) (Extract 71 64 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM15)) (Extract 63 56 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM15)) (Extract 55 48 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM15)) (Extract 47 40 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM15)) (Extract 39 32 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM15)) (Extract 31 24 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM15)) (Extract 23 16 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM15)) (Extract 15 8 (Var R_YMM0)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM15)) (Extract 7 0 (Var R_YMM0)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029ec77: VPANDN YMM1,YMM2,YMM1 *)
(*    2747511: VPANDN YMM1,YMM2,YMM1 *)
| 0x29ec77 => Some (4,
	Move (V_TEMP 0x288800) (UnOp OP_NOT (Var R_YMM2)) $;
	Move (V_TEMP 0x288a00) (BinOp OP_AND (Var (V_TEMP 0x288800)) (Var R_YMM1)) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x288a00))))
)

(* 0x0029ec7b: VPMOVMSKB ECX,YMM1 *)
(*    2747515: VPMOVMSKB ECX,YMM1 *)
| 0x29ec7b => Some (4,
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
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029ec7f: INC ECX *)
(*    2747519: INC ECX *)
| 0x29ec7f => Some (2,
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

(* 0x0029ec81: JZ 0x0029ece0 *)
(*    2747521: JZ 0x0029ece0 *)
| 0x29ec81 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x29ece0 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029ec83: TZCNT ECX,ECX *)
(*    2747523: TZCNT ECX,ECX *)
| 0x29ec83 => Some (4,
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

(* 0x0029ec87: MOVZX EAX,byte ptr [RDI + RCX*0x1] *)
(*    2747527: MOVZX EAX,byte ptr [RDI + RCX*0x1] *)
| 0x29ec87 => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RCX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RDI) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 1) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029ec8b: MOVZX ECX,byte ptr [RSI + RCX*0x1] *)
(*    2747531: MOVZX ECX,byte ptr [RSI + RCX*0x1] *)
| 0x29ec8b => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RCX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RSI) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 1) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029ec8f: SUB EAX,ECX *)
(*    2747535: SUB EAX,ECX *)
| 0x29ec8f => Some (2,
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

(* 0x0029ec91: VZEROUPPER *)
(*    2747537: VZEROUPPER *)
| 0x29ec91 => Some (3,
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

(* 0x0029ec94: RET *)
(*    2747540: RET *)
| 0x29ec94 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029ec95: TZCNT ECX,ECX *)
(*    2747541: TZCNT ECX,ECX *)
| 0x29ec95 => Some (4,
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

(* 0x0029ec99: MOVZX EAX,byte ptr [RDI + RCX*0x1 + 0x20] *)
(*    2747545: MOVZX EAX,byte ptr [RDI + RCX*0x1 + 0x20] *)
| 0x29ec99 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x20 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RCX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029ec9e: MOVZX ECX,byte ptr [RSI + RCX*0x1 + 0x20] *)
(*    2747550: MOVZX ECX,byte ptr [RSI + RCX*0x1 + 0x20] *)
| 0x29ec9e => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x20 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RCX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029eca3: SUB EAX,ECX *)
(*    2747555: SUB EAX,ECX *)
| 0x29eca3 => Some (2,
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

(* 0x0029eca5: VZEROUPPER *)
(*    2747557: VZEROUPPER *)
| 0x29eca5 => Some (3,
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

(* 0x0029eca8: RET *)
(*    2747560: RET *)
| 0x29eca8 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029ecb0: TZCNT ECX,ECX *)
(*    2747568: TZCNT ECX,ECX *)
| 0x29ecb0 => Some (4,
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

(* 0x0029ecb4: MOVZX EAX,byte ptr [RDI + RCX*0x1 + 0x40] *)
(*    2747572: MOVZX EAX,byte ptr [RDI + RCX*0x1 + 0x40] *)
| 0x29ecb4 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x40 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RCX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029ecb9: MOVZX ECX,byte ptr [RSI + RCX*0x1 + 0x40] *)
(*    2747577: MOVZX ECX,byte ptr [RSI + RCX*0x1 + 0x40] *)
| 0x29ecb9 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x40 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RCX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029ecbe: SUB EAX,ECX *)
(*    2747582: SUB EAX,ECX *)
| 0x29ecbe => Some (2,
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

(* 0x0029ecc0: VZEROUPPER *)
(*    2747584: VZEROUPPER *)
| 0x29ecc0 => Some (3,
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

(* 0x0029ecc3: RET *)
(*    2747587: RET *)
| 0x29ecc3 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029ecc4: TZCNT ECX,ECX *)
(*    2747588: TZCNT ECX,ECX *)
| 0x29ecc4 => Some (4,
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

(* 0x0029ecc8: MOVZX EAX,byte ptr [RDI + RCX*0x1 + 0x60] *)
(*    2747592: MOVZX EAX,byte ptr [RDI + RCX*0x1 + 0x60] *)
| 0x29ecc8 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x60 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RCX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029eccd: MOVZX ECX,byte ptr [RSI + RCX*0x1 + 0x60] *)
(*    2747597: MOVZX ECX,byte ptr [RSI + RCX*0x1 + 0x60] *)
| 0x29eccd => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x60 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RCX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029ecd2: SUB EAX,ECX *)
(*    2747602: SUB EAX,ECX *)
| 0x29ecd2 => Some (2,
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

(* 0x0029ecd4: VZEROUPPER *)
(*    2747604: VZEROUPPER *)
| 0x29ecd4 => Some (3,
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

(* 0x0029ecd7: RET *)
(*    2747607: RET *)
| 0x29ecd7 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029ece0: VMOVDQU YMM0,ymmword ptr [RDI + 0x20] *)
(*    2747616: VMOVDQU YMM0,ymmword ptr [RDI + 0x20] *)
| 0x29ece0 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move R_YMM0 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd800))))
)

(* 0x0029ece5: VPCMPEQB YMM1,YMM0,ymmword ptr [RSI + 0x20] *)
(*    2747621: VPCMPEQB YMM1,YMM0,ymmword ptr [RSI + 0x20] *)
| 0x29ece5 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM0)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM0)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM0)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM0)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM0)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM0)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM0)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM0)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM0)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM0)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM0)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM0)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM0)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM0)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM0)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM0)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029ecea: VPCMPEQB YMM2,YMM15,YMM0 *)
(*    2747626: VPCMPEQB YMM2,YMM15,YMM0 *)
| 0x29ecea => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM15)) (Extract 255 248 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM15)) (Extract 247 240 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM15)) (Extract 239 232 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM15)) (Extract 231 224 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM15)) (Extract 223 216 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM15)) (Extract 215 208 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM15)) (Extract 207 200 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM15)) (Extract 199 192 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM15)) (Extract 191 184 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM15)) (Extract 183 176 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM15)) (Extract 175 168 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM15)) (Extract 167 160 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM15)) (Extract 159 152 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM15)) (Extract 151 144 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM15)) (Extract 143 136 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM15)) (Extract 135 128 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM15)) (Extract 127 120 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM15)) (Extract 119 112 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM15)) (Extract 111 104 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM15)) (Extract 103 96 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM15)) (Extract 95 88 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM15)) (Extract 87 80 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM15)) (Extract 79 72 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM15)) (Extract 71 64 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM15)) (Extract 63 56 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM15)) (Extract 55 48 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM15)) (Extract 47 40 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM15)) (Extract 39 32 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM15)) (Extract 31 24 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM15)) (Extract 23 16 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM15)) (Extract 15 8 (Var R_YMM0)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM15)) (Extract 7 0 (Var R_YMM0)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029ecee: VPANDN YMM1,YMM2,YMM1 *)
(*    2747630: VPANDN YMM1,YMM2,YMM1 *)
| 0x29ecee => Some (4,
	Move (V_TEMP 0x288800) (UnOp OP_NOT (Var R_YMM2)) $;
	Move (V_TEMP 0x288a00) (BinOp OP_AND (Var (V_TEMP 0x288800)) (Var R_YMM1)) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x288a00))))
)

(* 0x0029ecf2: VPMOVMSKB ECX,YMM1 *)
(*    2747634: VPMOVMSKB ECX,YMM1 *)
| 0x29ecf2 => Some (4,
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
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029ecf6: INC ECX *)
(*    2747638: INC ECX *)
| 0x29ecf6 => Some (2,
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

(* 0x0029ecf8: JNZ 0x0029ec95 *)
(*    2747640: JNZ 0x0029ec95 *)
| 0x29ecf8 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29ec95 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029ecfa: VMOVDQU YMM0,ymmword ptr [RDI + 0x40] *)
(*    2747642: VMOVDQU YMM0,ymmword ptr [RDI + 0x40] *)
| 0x29ecfa => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x40 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move R_YMM0 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd800))))
)

(* 0x0029ecff: VPCMPEQB YMM1,YMM0,ymmword ptr [RSI + 0x40] *)
(*    2747647: VPCMPEQB YMM1,YMM0,ymmword ptr [RSI + 0x40] *)
| 0x29ecff => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x40 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM0)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM0)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM0)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM0)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM0)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM0)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM0)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM0)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM0)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM0)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM0)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM0)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM0)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM0)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM0)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM0)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029ed04: VPCMPEQB YMM2,YMM15,YMM0 *)
(*    2747652: VPCMPEQB YMM2,YMM15,YMM0 *)
| 0x29ed04 => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM15)) (Extract 255 248 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM15)) (Extract 247 240 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM15)) (Extract 239 232 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM15)) (Extract 231 224 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM15)) (Extract 223 216 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM15)) (Extract 215 208 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM15)) (Extract 207 200 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM15)) (Extract 199 192 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM15)) (Extract 191 184 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM15)) (Extract 183 176 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM15)) (Extract 175 168 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM15)) (Extract 167 160 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM15)) (Extract 159 152 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM15)) (Extract 151 144 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM15)) (Extract 143 136 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM15)) (Extract 135 128 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM15)) (Extract 127 120 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM15)) (Extract 119 112 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM15)) (Extract 111 104 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM15)) (Extract 103 96 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM15)) (Extract 95 88 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM15)) (Extract 87 80 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM15)) (Extract 79 72 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM15)) (Extract 71 64 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM15)) (Extract 63 56 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM15)) (Extract 55 48 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM15)) (Extract 47 40 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM15)) (Extract 39 32 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM15)) (Extract 31 24 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM15)) (Extract 23 16 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM15)) (Extract 15 8 (Var R_YMM0)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM15)) (Extract 7 0 (Var R_YMM0)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029ed08: VPANDN YMM1,YMM2,YMM1 *)
(*    2747656: VPANDN YMM1,YMM2,YMM1 *)
| 0x29ed08 => Some (4,
	Move (V_TEMP 0x288800) (UnOp OP_NOT (Var R_YMM2)) $;
	Move (V_TEMP 0x288a00) (BinOp OP_AND (Var (V_TEMP 0x288800)) (Var R_YMM1)) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x288a00))))
)

(* 0x0029ed0c: VPMOVMSKB ECX,YMM1 *)
(*    2747660: VPMOVMSKB ECX,YMM1 *)
| 0x29ed0c => Some (4,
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
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029ed10: INC ECX *)
(*    2747664: INC ECX *)
| 0x29ed10 => Some (2,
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

(* 0x0029ed12: JNZ 0x0029ecb0 *)
(*    2747666: JNZ 0x0029ecb0 *)
| 0x29ed12 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29ecb0 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029ed14: VMOVDQU YMM0,ymmword ptr [RDI + 0x60] *)
(*    2747668: VMOVDQU YMM0,ymmword ptr [RDI + 0x60] *)
| 0x29ed14 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x60 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move R_YMM0 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd800))))
)

(* 0x0029ed19: VPCMPEQB YMM1,YMM0,ymmword ptr [RSI + 0x60] *)
(*    2747673: VPCMPEQB YMM1,YMM0,ymmword ptr [RSI + 0x60] *)
| 0x29ed19 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x60 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM0)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM0)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM0)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM0)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM0)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM0)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM0)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM0)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM0)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM0)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM0)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM0)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM0)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM0)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM0)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM0)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029ed1e: VPCMPEQB YMM2,YMM15,YMM0 *)
(*    2747678: VPCMPEQB YMM2,YMM15,YMM0 *)
| 0x29ed1e => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM15)) (Extract 255 248 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM15)) (Extract 247 240 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM15)) (Extract 239 232 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM15)) (Extract 231 224 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM15)) (Extract 223 216 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM15)) (Extract 215 208 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM15)) (Extract 207 200 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM15)) (Extract 199 192 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM15)) (Extract 191 184 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM15)) (Extract 183 176 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM15)) (Extract 175 168 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM15)) (Extract 167 160 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM15)) (Extract 159 152 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM15)) (Extract 151 144 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM15)) (Extract 143 136 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM15)) (Extract 135 128 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM15)) (Extract 127 120 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM15)) (Extract 119 112 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM15)) (Extract 111 104 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM15)) (Extract 103 96 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM15)) (Extract 95 88 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM15)) (Extract 87 80 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM15)) (Extract 79 72 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM15)) (Extract 71 64 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM15)) (Extract 63 56 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM15)) (Extract 55 48 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM15)) (Extract 47 40 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM15)) (Extract 39 32 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM15)) (Extract 31 24 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM15)) (Extract 23 16 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM15)) (Extract 15 8 (Var R_YMM0)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM15)) (Extract 7 0 (Var R_YMM0)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029ed22: VPANDN YMM1,YMM2,YMM1 *)
(*    2747682: VPANDN YMM1,YMM2,YMM1 *)
| 0x29ed22 => Some (4,
	Move (V_TEMP 0x288800) (UnOp OP_NOT (Var R_YMM2)) $;
	Move (V_TEMP 0x288a00) (BinOp OP_AND (Var (V_TEMP 0x288800)) (Var R_YMM1)) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x288a00))))
)

(* 0x0029ed26: VPMOVMSKB ECX,YMM1 *)
(*    2747686: VPMOVMSKB ECX,YMM1 *)
| 0x29ed26 => Some (4,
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
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029ed2a: INC ECX *)
(*    2747690: INC ECX *)
| 0x29ed2a => Some (2,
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

(* 0x0029ed2c: JNZ 0x0029ecc4 *)
(*    2747692: JNZ 0x0029ecc4 *)
| 0x29ed2c => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29ecc4 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029ed2e: XOR R8D,R8D *)
(*    2747694: XOR R8D,R8D *)
| 0x29ed2e => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_R8 (Concat (Extract 63 32 (Var R_R8)) (BinOp OP_XOR (Extract 31 0 (Var R_R8)) (Extract 31 0 (Var R_R8)))) $;
	Move R_R8 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R8))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_R8)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_R8)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_R8)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029ed31: SUB RSI,RDI *)
(*    2747697: SUB RSI,RDI *)
| 0x29ed31 => Some (3,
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

(* 0x0029ed34: AND RDI,-0x80 *)
(*    2747700: AND RDI,-0x80 *)
| 0x29ed34 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RDI (BinOp OP_AND (Var R_RDI) (Word 0xffffffffffffff80 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029ed38: ADD RSI,RDI *)
(*    2747704: ADD RSI,RDI *)
| 0x29ed38 => Some (3,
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

(* 0x0029ed3b: MOV EAX,0xffffff80 *)
(*    2747707: MOV EAX,0xffffff80 *)
| 0x29ed3b => Some (5,
	Move R_RAX (Word 0xffffff80 64)
)

(* 0x0029ed40: SUB EAX,ESI *)
(*    2747712: SUB EAX,ESI *)
| 0x29ed40 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RSI))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RSI))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RSI))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RSI)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RSI)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029ed42: AND EAX,0xfff *)
(*    2747714: AND EAX,0xfff *)
| 0x29ed42 => Some (5,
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

(* 0x0029ed47: NOP word ptr [RAX + RAX*0x1] *)
(*    2747719: NOP word ptr [RAX + RAX*0x1] *)
| 0x29ed47 => Some (9,
	Move (V_TEMP 0xab00) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xad00) (BinOp OP_PLUS (Var R_RAX) (Var (V_TEMP 0xab00)))
)

(* 0x0029ed50: SUB RDI,-0x80 *)
(*    2747728: SUB RDI,-0x80 *)
| 0x29ed50 => Some (4,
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

(* 0x0029ed54: SUB RSI,-0x80 *)
(*    2747732: SUB RSI,-0x80 *)
| 0x29ed54 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RSI) (Word 0xffffffffffffff80 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RSI) (Word 0xffffffffffffff80 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RSI) (Word 0xffffffffffffff80 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xffffffffffffff80 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSI (BinOp OP_MINUS (Var R_RSI) (Word 0xffffffffffffff80 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RSI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RSI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RSI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029ed58: ADD EAX,-0x80 *)
(*    2747736: ADD EAX,-0x80 *)
| 0x29ed58 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0xffffff80 32)) (Extract 31 0 (Var R_RAX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0xffffff80 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xffffff80 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0xffffff80 32))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029ed5b: JNC 0x0029ee50 *)
(*    2747739: JNC 0x0029ee50 *)
| 0x29ed5b => Some (6,
	Move (V_TEMP 0x24d00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24d00))) (
		Jmp (Word 0x29ee50 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029ed61: VMOVDQA YMM0,ymmword ptr [RDI] *)
(*    2747745: VMOVDQA YMM0,ymmword ptr [RDI] *)
| 0x29ed61 => Some (4,
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var R_RDI) LittleE 32) $;
	Move R_YMM0 (Var (V_TEMP 0xd800)) $;
	Move R_YMM0 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var R_YMM0)))
)

(* 0x0029ed65: VMOVDQA YMM2,ymmword ptr [RDI + 0x20] *)
(*    2747749: VMOVDQA YMM2,ymmword ptr [RDI + 0x20] *)
| 0x29ed65 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move R_YMM2 (Var (V_TEMP 0xd800)) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var R_YMM2)))
)

(* 0x0029ed6a: VMOVDQA YMM4,ymmword ptr [RDI + 0x40] *)
(*    2747754: VMOVDQA YMM4,ymmword ptr [RDI + 0x40] *)
| 0x29ed6a => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x40 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move R_YMM4 (Var (V_TEMP 0xd800)) $;
	Move R_YMM4 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var R_YMM4)))
)

(* 0x0029ed6f: VMOVDQA YMM6,ymmword ptr [RDI + 0x60] *)
(*    2747759: VMOVDQA YMM6,ymmword ptr [RDI + 0x60] *)
| 0x29ed6f => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x60 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move R_YMM6 (Var (V_TEMP 0xd800)) $;
	Move R_YMM6 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var R_YMM6)))
)

(* 0x0029ed74: VPCMPEQB YMM1,YMM0,ymmword ptr [RSI] *)
(*    2747764: VPCMPEQB YMM1,YMM0,ymmword ptr [RSI] *)
| 0x29ed74 => Some (4,
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var R_RSI) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM0)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM0)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM0)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM0)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM0)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM0)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM0)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM0)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM0)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM0)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM0)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM0)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM0)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM0)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM0)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM0)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029ed78: VPCMPEQB YMM3,YMM2,ymmword ptr [RSI + 0x20] *)
(*    2747768: VPCMPEQB YMM3,YMM2,ymmword ptr [RSI + 0x20] *)
| 0x29ed78 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM2)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM2)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM2)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM2)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM2)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM2)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM2)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM2)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM2)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM2)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM2)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM2)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM2)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM2)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM2)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM2)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM2)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM2)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM2)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM2)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM2)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM2)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM2)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM2)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM2)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM2)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM2)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM2)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM2)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM2)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM2)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM2)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM3 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029ed7d: VPCMPEQB YMM5,YMM4,ymmword ptr [RSI + 0x40] *)
(*    2747773: VPCMPEQB YMM5,YMM4,ymmword ptr [RSI + 0x40] *)
| 0x29ed7d => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x40 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM4)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM4)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM4)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM4)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM4)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM4)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM4)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM4)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM4)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM4)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM4)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM4)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM4)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM4)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM4)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM4)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM4)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM4)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM4)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM4)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM4)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM4)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM4)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM4)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM4)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM4)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM4)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM4)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM4)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM4)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM4)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM4)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM5 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029ed82: VPCMPEQB YMM7,YMM6,ymmword ptr [RSI + 0x60] *)
(*    2747778: VPCMPEQB YMM7,YMM6,ymmword ptr [RSI + 0x60] *)
| 0x29ed82 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x60 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM6)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM6)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM6)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM6)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM6)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM6)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM6)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM6)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM6)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM6)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM6)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM6)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM6)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM6)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM6)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM6)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM6)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM6)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM6)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM6)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM6)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM6)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM6)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM6)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM6)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM6)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM6)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM6)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM6)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM6)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM6)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM6)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM7 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029ed87: VPAND YMM1,YMM1,YMM0 *)
(*    2747783: VPAND YMM1,YMM1,YMM0 *)
| 0x29ed87 => Some (4,
	Move (V_TEMP 0x288300) (BinOp OP_AND (Var R_YMM1) (Var R_YMM0)) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x288300))))
)

(* 0x0029ed8b: VPAND YMM3,YMM3,YMM2 *)
(*    2747787: VPAND YMM3,YMM3,YMM2 *)
| 0x29ed8b => Some (4,
	Move (V_TEMP 0x288300) (BinOp OP_AND (Var R_YMM3) (Var R_YMM2)) $;
	Move R_YMM3 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x288300))))
)

(* 0x0029ed8f: VPAND YMM5,YMM5,YMM4 *)
(*    2747791: VPAND YMM5,YMM5,YMM4 *)
| 0x29ed8f => Some (4,
	Move (V_TEMP 0x288300) (BinOp OP_AND (Var R_YMM5) (Var R_YMM4)) $;
	Move R_YMM5 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x288300))))
)

(* 0x0029ed93: VPAND YMM7,YMM7,YMM6 *)
(*    2747795: VPAND YMM7,YMM7,YMM6 *)
| 0x29ed93 => Some (4,
	Move (V_TEMP 0x288300) (BinOp OP_AND (Var R_YMM7) (Var R_YMM6)) $;
	Move R_YMM7 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x288300))))
)

(* 0x0029ed97: VPMINUB YMM3,YMM3,YMM1 *)
(*    2747799: VPMINUB YMM3,YMM3,YMM1 *)
| 0x29ed97 => Some (4,
	Move (V_TEMP 0x306c00) (Concat (Ite (BinOp OP_LT (Extract 255 248 (Var R_YMM3)) (Extract 255 248 (Var R_YMM1))) (Extract 255 248 (Var R_YMM3)) (Extract 255 248 (Var R_YMM1))) (Concat (Ite (BinOp OP_LT (Extract 247 240 (Var R_YMM3)) (Extract 247 240 (Var R_YMM1))) (Extract 247 240 (Var R_YMM3)) (Extract 247 240 (Var R_YMM1))) (Concat (Ite (BinOp OP_LT (Extract 239 232 (Var R_YMM3)) (Extract 239 232 (Var R_YMM1))) (Extract 239 232 (Var R_YMM3)) (Extract 239 232 (Var R_YMM1))) (Concat (Ite (BinOp OP_LT (Extract 231 224 (Var R_YMM3)) (Extract 231 224 (Var R_YMM1))) (Extract 231 224 (Var R_YMM3)) (Extract 231 224 (Var R_YMM1))) (Concat (Ite (BinOp OP_LT (Extract 223 216 (Var R_YMM3)) (Extract 223 216 (Var R_YMM1))) (Extract 223 216 (Var R_YMM3)) (Extract 223 216 (Var R_YMM1))) (Concat (Ite (BinOp OP_LT (Extract 215 208 (Var R_YMM3)) (Extract 215 208 (Var R_YMM1))) (Extract 215 208 (Var R_YMM3)) (Extract 215 208 (Var R_YMM1))) (Concat (Ite (BinOp OP_LT (Extract 207 200 (Var R_YMM3)) (Extract 207 200 (Var R_YMM1))) (Extract 207 200 (Var R_YMM3)) (Extract 207 200 (Var R_YMM1))) (Concat (Ite (BinOp OP_LT (Extract 199 192 (Var R_YMM3)) (Extract 199 192 (Var R_YMM1))) (Extract 199 192 (Var R_YMM3)) (Extract 199 192 (Var R_YMM1))) (Concat (Ite (BinOp OP_LT (Extract 191 184 (Var R_YMM3)) (Extract 191 184 (Var R_YMM1))) (Extract 191 184 (Var R_YMM3)) (Extract 191 184 (Var R_YMM1))) (Concat (Ite (BinOp OP_LT (Extract 183 176 (Var R_YMM3)) (Extract 183 176 (Var R_YMM1))) (Extract 183 176 (Var R_YMM3)) (Extract 183 176 (Var R_YMM1))) (Concat (Ite (BinOp OP_LT (Extract 175 168 (Var R_YMM3)) (Extract 175 168 (Var R_YMM1))) (Extract 175 168 (Var R_YMM3)) (Extract 175 168 (Var R_YMM1))) (Concat (Ite (BinOp OP_LT (Extract 167 160 (Var R_YMM3)) (Extract 167 160 (Var R_YMM1))) (Extract 167 160 (Var R_YMM3)) (Extract 167 160 (Var R_YMM1))) (Concat (Ite (BinOp OP_LT (Extract 159 152 (Var R_YMM3)) (Extract 159 152 (Var R_YMM1))) (Extract 159 152 (Var R_YMM3)) (Extract 159 152 (Var R_YMM1))) (Concat (Ite (BinOp OP_LT (Extract 151 144 (Var R_YMM3)) (Extract 151 144 (Var R_YMM1))) (Extract 151 144 (Var R_YMM3)) (Extract 151 144 (Var R_YMM1))) (Concat (Ite (BinOp OP_LT (Extract 143 136 (Var R_YMM3)) (Extract 143 136 (Var R_YMM1))) (Extract 143 136 (Var R_YMM3)) (Extract 143 136 (Var R_YMM1))) (Concat (Ite (BinOp OP_LT (Extract 135 128 (Var R_YMM3)) (Extract 135 128 (Var R_YMM1))) (Extract 135 128 (Var R_YMM3)) (Extract 135 128 (Var R_YMM1))) (Concat (Ite (BinOp OP_LT (Extract 127 120 (Var R_YMM3)) (Extract 127 120 (Var R_YMM1))) (Extract 127 120 (Var R_YMM3)) (Extract 127 120 (Var R_YMM1))) (Concat (Ite (BinOp OP_LT (Extract 119 112 (Var R_YMM3)) (Extract 119 112 (Var R_YMM1))) (Extract 119 112 (Var R_YMM3)) (Extract 119 112 (Var R_YMM1))) (Concat (Ite (BinOp OP_LT (Extract 111 104 (Var R_YMM3)) (Extract 111 104 (Var R_YMM1))) (Extract 111 104 (Var R_YMM3)) (Extract 111 104 (Var R_YMM1))) (Concat (Ite (BinOp OP_LT (Extract 103 96 (Var R_YMM3)) (Extract 103 96 (Var R_YMM1))) (Extract 103 96 (Var R_YMM3)) (Extract 103 96 (Var R_YMM1))) (Concat (Ite (BinOp OP_LT (Extract 95 88 (Var R_YMM3)) (Extract 95 88 (Var R_YMM1))) (Extract 95 88 (Var R_YMM3)) (Extract 95 88 (Var R_YMM1))) (Concat (Ite (BinOp OP_LT (Extract 87 80 (Var R_YMM3)) (Extract 87 80 (Var R_YMM1))) (Extract 87 80 (Var R_YMM3)) (Extract 87 80 (Var R_YMM1))) (Concat (Ite (BinOp OP_LT (Extract 79 72 (Var R_YMM3)) (Extract 79 72 (Var R_YMM1))) (Extract 79 72 (Var R_YMM3)) (Extract 79 72 (Var R_YMM1))) (Concat (Ite (BinOp OP_LT (Extract 71 64 (Var R_YMM3)) (Extract 71 64 (Var R_YMM1))) (Extract 71 64 (Var R_YMM3)) (Extract 71 64 (Var R_YMM1))) (Concat (Ite (BinOp OP_LT (Extract 63 56 (Var R_YMM3)) (Extract 63 56 (Var R_YMM1))) (Extract 63 56 (Var R_YMM3)) (Extract 63 56 (Var R_YMM1))) (Concat (Ite (BinOp OP_LT (Extract 55 48 (Var R_YMM3)) (Extract 55 48 (Var R_YMM1))) (Extract 55 48 (Var R_YMM3)) (Extract 55 48 (Var R_YMM1))) (Concat (Ite (BinOp OP_LT (Extract 47 40 (Var R_YMM3)) (Extract 47 40 (Var R_YMM1))) (Extract 47 40 (Var R_YMM3)) (Extract 47 40 (Var R_YMM1))) (Concat (Ite (BinOp OP_LT (Extract 39 32 (Var R_YMM3)) (Extract 39 32 (Var R_YMM1))) (Extract 39 32 (Var R_YMM3)) (Extract 39 32 (Var R_YMM1))) (Concat (Ite (BinOp OP_LT (Extract 31 24 (Var R_YMM3)) (Extract 31 24 (Var R_YMM1))) (Extract 31 24 (Var R_YMM3)) (Extract 31 24 (Var R_YMM1))) (Concat (Ite (BinOp OP_LT (Extract 23 16 (Var R_YMM3)) (Extract 23 16 (Var R_YMM1))) (Extract 23 16 (Var R_YMM3)) (Extract 23 16 (Var R_YMM1))) (Concat (Ite (BinOp OP_LT (Extract 15 8 (Var R_YMM3)) (Extract 15 8 (Var R_YMM1))) (Extract 15 8 (Var R_YMM3)) (Extract 15 8 (Var R_YMM1))) (Ite (BinOp OP_LT (Extract 7 0 (Var R_YMM3)) (Extract 7 0 (Var R_YMM1))) (Extract 7 0 (Var R_YMM3)) (Extract 7 0 (Var R_YMM1)))))))))))))))))))))))))))))))))) $;
	Move R_YMM3 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x306c00))))
)

(* 0x0029ed9b: VPMINUB YMM7,YMM7,YMM5 *)
(*    2747803: VPMINUB YMM7,YMM7,YMM5 *)
| 0x29ed9b => Some (4,
	Move (V_TEMP 0x306c00) (Concat (Ite (BinOp OP_LT (Extract 255 248 (Var R_YMM7)) (Extract 255 248 (Var R_YMM5))) (Extract 255 248 (Var R_YMM7)) (Extract 255 248 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 247 240 (Var R_YMM7)) (Extract 247 240 (Var R_YMM5))) (Extract 247 240 (Var R_YMM7)) (Extract 247 240 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 239 232 (Var R_YMM7)) (Extract 239 232 (Var R_YMM5))) (Extract 239 232 (Var R_YMM7)) (Extract 239 232 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 231 224 (Var R_YMM7)) (Extract 231 224 (Var R_YMM5))) (Extract 231 224 (Var R_YMM7)) (Extract 231 224 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 223 216 (Var R_YMM7)) (Extract 223 216 (Var R_YMM5))) (Extract 223 216 (Var R_YMM7)) (Extract 223 216 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 215 208 (Var R_YMM7)) (Extract 215 208 (Var R_YMM5))) (Extract 215 208 (Var R_YMM7)) (Extract 215 208 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 207 200 (Var R_YMM7)) (Extract 207 200 (Var R_YMM5))) (Extract 207 200 (Var R_YMM7)) (Extract 207 200 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 199 192 (Var R_YMM7)) (Extract 199 192 (Var R_YMM5))) (Extract 199 192 (Var R_YMM7)) (Extract 199 192 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 191 184 (Var R_YMM7)) (Extract 191 184 (Var R_YMM5))) (Extract 191 184 (Var R_YMM7)) (Extract 191 184 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 183 176 (Var R_YMM7)) (Extract 183 176 (Var R_YMM5))) (Extract 183 176 (Var R_YMM7)) (Extract 183 176 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 175 168 (Var R_YMM7)) (Extract 175 168 (Var R_YMM5))) (Extract 175 168 (Var R_YMM7)) (Extract 175 168 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 167 160 (Var R_YMM7)) (Extract 167 160 (Var R_YMM5))) (Extract 167 160 (Var R_YMM7)) (Extract 167 160 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 159 152 (Var R_YMM7)) (Extract 159 152 (Var R_YMM5))) (Extract 159 152 (Var R_YMM7)) (Extract 159 152 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 151 144 (Var R_YMM7)) (Extract 151 144 (Var R_YMM5))) (Extract 151 144 (Var R_YMM7)) (Extract 151 144 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 143 136 (Var R_YMM7)) (Extract 143 136 (Var R_YMM5))) (Extract 143 136 (Var R_YMM7)) (Extract 143 136 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 135 128 (Var R_YMM7)) (Extract 135 128 (Var R_YMM5))) (Extract 135 128 (Var R_YMM7)) (Extract 135 128 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 127 120 (Var R_YMM7)) (Extract 127 120 (Var R_YMM5))) (Extract 127 120 (Var R_YMM7)) (Extract 127 120 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 119 112 (Var R_YMM7)) (Extract 119 112 (Var R_YMM5))) (Extract 119 112 (Var R_YMM7)) (Extract 119 112 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 111 104 (Var R_YMM7)) (Extract 111 104 (Var R_YMM5))) (Extract 111 104 (Var R_YMM7)) (Extract 111 104 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 103 96 (Var R_YMM7)) (Extract 103 96 (Var R_YMM5))) (Extract 103 96 (Var R_YMM7)) (Extract 103 96 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 95 88 (Var R_YMM7)) (Extract 95 88 (Var R_YMM5))) (Extract 95 88 (Var R_YMM7)) (Extract 95 88 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 87 80 (Var R_YMM7)) (Extract 87 80 (Var R_YMM5))) (Extract 87 80 (Var R_YMM7)) (Extract 87 80 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 79 72 (Var R_YMM7)) (Extract 79 72 (Var R_YMM5))) (Extract 79 72 (Var R_YMM7)) (Extract 79 72 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 71 64 (Var R_YMM7)) (Extract 71 64 (Var R_YMM5))) (Extract 71 64 (Var R_YMM7)) (Extract 71 64 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 63 56 (Var R_YMM7)) (Extract 63 56 (Var R_YMM5))) (Extract 63 56 (Var R_YMM7)) (Extract 63 56 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 55 48 (Var R_YMM7)) (Extract 55 48 (Var R_YMM5))) (Extract 55 48 (Var R_YMM7)) (Extract 55 48 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 47 40 (Var R_YMM7)) (Extract 47 40 (Var R_YMM5))) (Extract 47 40 (Var R_YMM7)) (Extract 47 40 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 39 32 (Var R_YMM7)) (Extract 39 32 (Var R_YMM5))) (Extract 39 32 (Var R_YMM7)) (Extract 39 32 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 31 24 (Var R_YMM7)) (Extract 31 24 (Var R_YMM5))) (Extract 31 24 (Var R_YMM7)) (Extract 31 24 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 23 16 (Var R_YMM7)) (Extract 23 16 (Var R_YMM5))) (Extract 23 16 (Var R_YMM7)) (Extract 23 16 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 15 8 (Var R_YMM7)) (Extract 15 8 (Var R_YMM5))) (Extract 15 8 (Var R_YMM7)) (Extract 15 8 (Var R_YMM5))) (Ite (BinOp OP_LT (Extract 7 0 (Var R_YMM7)) (Extract 7 0 (Var R_YMM5))) (Extract 7 0 (Var R_YMM7)) (Extract 7 0 (Var R_YMM5)))))))))))))))))))))))))))))))))) $;
	Move R_YMM7 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x306c00))))
)

(* 0x0029ed9f: VPMINUB YMM7,YMM7,YMM3 *)
(*    2747807: VPMINUB YMM7,YMM7,YMM3 *)
| 0x29ed9f => Some (4,
	Move (V_TEMP 0x306c00) (Concat (Ite (BinOp OP_LT (Extract 255 248 (Var R_YMM7)) (Extract 255 248 (Var R_YMM3))) (Extract 255 248 (Var R_YMM7)) (Extract 255 248 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 247 240 (Var R_YMM7)) (Extract 247 240 (Var R_YMM3))) (Extract 247 240 (Var R_YMM7)) (Extract 247 240 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 239 232 (Var R_YMM7)) (Extract 239 232 (Var R_YMM3))) (Extract 239 232 (Var R_YMM7)) (Extract 239 232 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 231 224 (Var R_YMM7)) (Extract 231 224 (Var R_YMM3))) (Extract 231 224 (Var R_YMM7)) (Extract 231 224 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 223 216 (Var R_YMM7)) (Extract 223 216 (Var R_YMM3))) (Extract 223 216 (Var R_YMM7)) (Extract 223 216 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 215 208 (Var R_YMM7)) (Extract 215 208 (Var R_YMM3))) (Extract 215 208 (Var R_YMM7)) (Extract 215 208 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 207 200 (Var R_YMM7)) (Extract 207 200 (Var R_YMM3))) (Extract 207 200 (Var R_YMM7)) (Extract 207 200 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 199 192 (Var R_YMM7)) (Extract 199 192 (Var R_YMM3))) (Extract 199 192 (Var R_YMM7)) (Extract 199 192 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 191 184 (Var R_YMM7)) (Extract 191 184 (Var R_YMM3))) (Extract 191 184 (Var R_YMM7)) (Extract 191 184 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 183 176 (Var R_YMM7)) (Extract 183 176 (Var R_YMM3))) (Extract 183 176 (Var R_YMM7)) (Extract 183 176 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 175 168 (Var R_YMM7)) (Extract 175 168 (Var R_YMM3))) (Extract 175 168 (Var R_YMM7)) (Extract 175 168 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 167 160 (Var R_YMM7)) (Extract 167 160 (Var R_YMM3))) (Extract 167 160 (Var R_YMM7)) (Extract 167 160 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 159 152 (Var R_YMM7)) (Extract 159 152 (Var R_YMM3))) (Extract 159 152 (Var R_YMM7)) (Extract 159 152 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 151 144 (Var R_YMM7)) (Extract 151 144 (Var R_YMM3))) (Extract 151 144 (Var R_YMM7)) (Extract 151 144 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 143 136 (Var R_YMM7)) (Extract 143 136 (Var R_YMM3))) (Extract 143 136 (Var R_YMM7)) (Extract 143 136 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 135 128 (Var R_YMM7)) (Extract 135 128 (Var R_YMM3))) (Extract 135 128 (Var R_YMM7)) (Extract 135 128 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 127 120 (Var R_YMM7)) (Extract 127 120 (Var R_YMM3))) (Extract 127 120 (Var R_YMM7)) (Extract 127 120 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 119 112 (Var R_YMM7)) (Extract 119 112 (Var R_YMM3))) (Extract 119 112 (Var R_YMM7)) (Extract 119 112 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 111 104 (Var R_YMM7)) (Extract 111 104 (Var R_YMM3))) (Extract 111 104 (Var R_YMM7)) (Extract 111 104 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 103 96 (Var R_YMM7)) (Extract 103 96 (Var R_YMM3))) (Extract 103 96 (Var R_YMM7)) (Extract 103 96 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 95 88 (Var R_YMM7)) (Extract 95 88 (Var R_YMM3))) (Extract 95 88 (Var R_YMM7)) (Extract 95 88 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 87 80 (Var R_YMM7)) (Extract 87 80 (Var R_YMM3))) (Extract 87 80 (Var R_YMM7)) (Extract 87 80 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 79 72 (Var R_YMM7)) (Extract 79 72 (Var R_YMM3))) (Extract 79 72 (Var R_YMM7)) (Extract 79 72 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 71 64 (Var R_YMM7)) (Extract 71 64 (Var R_YMM3))) (Extract 71 64 (Var R_YMM7)) (Extract 71 64 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 63 56 (Var R_YMM7)) (Extract 63 56 (Var R_YMM3))) (Extract 63 56 (Var R_YMM7)) (Extract 63 56 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 55 48 (Var R_YMM7)) (Extract 55 48 (Var R_YMM3))) (Extract 55 48 (Var R_YMM7)) (Extract 55 48 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 47 40 (Var R_YMM7)) (Extract 47 40 (Var R_YMM3))) (Extract 47 40 (Var R_YMM7)) (Extract 47 40 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 39 32 (Var R_YMM7)) (Extract 39 32 (Var R_YMM3))) (Extract 39 32 (Var R_YMM7)) (Extract 39 32 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 31 24 (Var R_YMM7)) (Extract 31 24 (Var R_YMM3))) (Extract 31 24 (Var R_YMM7)) (Extract 31 24 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 23 16 (Var R_YMM7)) (Extract 23 16 (Var R_YMM3))) (Extract 23 16 (Var R_YMM7)) (Extract 23 16 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 15 8 (Var R_YMM7)) (Extract 15 8 (Var R_YMM3))) (Extract 15 8 (Var R_YMM7)) (Extract 15 8 (Var R_YMM3))) (Ite (BinOp OP_LT (Extract 7 0 (Var R_YMM7)) (Extract 7 0 (Var R_YMM3))) (Extract 7 0 (Var R_YMM7)) (Extract 7 0 (Var R_YMM3)))))))))))))))))))))))))))))))))) $;
	Move R_YMM7 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x306c00))))
)

(* 0x0029eda3: VPCMPEQB YMM7,YMM15,YMM7 *)
(*    2747811: VPCMPEQB YMM7,YMM15,YMM7 *)
| 0x29eda3 => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM15)) (Extract 255 248 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM15)) (Extract 247 240 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM15)) (Extract 239 232 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM15)) (Extract 231 224 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM15)) (Extract 223 216 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM15)) (Extract 215 208 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM15)) (Extract 207 200 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM15)) (Extract 199 192 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM15)) (Extract 191 184 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM15)) (Extract 183 176 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM15)) (Extract 175 168 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM15)) (Extract 167 160 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM15)) (Extract 159 152 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM15)) (Extract 151 144 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM15)) (Extract 143 136 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM15)) (Extract 135 128 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM15)) (Extract 127 120 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM15)) (Extract 119 112 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM15)) (Extract 111 104 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM15)) (Extract 103 96 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM15)) (Extract 95 88 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM15)) (Extract 87 80 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM15)) (Extract 79 72 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM15)) (Extract 71 64 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM15)) (Extract 63 56 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM15)) (Extract 55 48 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM15)) (Extract 47 40 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM15)) (Extract 39 32 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM15)) (Extract 31 24 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM15)) (Extract 23 16 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM15)) (Extract 15 8 (Var R_YMM7)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM15)) (Extract 7 0 (Var R_YMM7)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM7 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029eda7: VPMOVMSKB EDX,YMM7 *)
(*    2747815: VPMOVMSKB EDX,YMM7 *)
| 0x29eda7 => Some (4,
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
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX)))
)

(* 0x0029edab: TEST EDX,EDX *)
(*    2747819: TEST EDX,EDX *)
| 0x29edab => Some (2,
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

(* 0x0029edad: JZ 0x0029ed50 *)
(*    2747821: JZ 0x0029ed50 *)
| 0x29edad => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x29ed50 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029edaf: VPCMPEQB YMM1,YMM15,YMM1 *)
(*    2747823: VPCMPEQB YMM1,YMM15,YMM1 *)
| 0x29edaf => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM15)) (Extract 255 248 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM15)) (Extract 247 240 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM15)) (Extract 239 232 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM15)) (Extract 231 224 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM15)) (Extract 223 216 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM15)) (Extract 215 208 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM15)) (Extract 207 200 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM15)) (Extract 199 192 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM15)) (Extract 191 184 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM15)) (Extract 183 176 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM15)) (Extract 175 168 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM15)) (Extract 167 160 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM15)) (Extract 159 152 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM15)) (Extract 151 144 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM15)) (Extract 143 136 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM15)) (Extract 135 128 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM15)) (Extract 127 120 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM15)) (Extract 119 112 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM15)) (Extract 111 104 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM15)) (Extract 103 96 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM15)) (Extract 95 88 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM15)) (Extract 87 80 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM15)) (Extract 79 72 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM15)) (Extract 71 64 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM15)) (Extract 63 56 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM15)) (Extract 55 48 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM15)) (Extract 47 40 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM15)) (Extract 39 32 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM15)) (Extract 31 24 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM15)) (Extract 23 16 (Var R_YMM1)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM15)) (Extract 15 8 (Var R_YMM1)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM15)) (Extract 7 0 (Var R_YMM1)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029edb3: VPMOVMSKB ECX,YMM1 *)
(*    2747827: VPMOVMSKB ECX,YMM1 *)
| 0x29edb3 => Some (4,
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
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029edb7: TEST ECX,ECX *)
(*    2747831: TEST ECX,ECX *)
| 0x29edb7 => Some (2,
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

(* 0x0029edb9: JNZ 0x0029edf0 *)
(*    2747833: JNZ 0x0029edf0 *)
| 0x29edb9 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29edf0 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029edbb: VPCMPEQB YMM3,YMM15,YMM3 *)
(*    2747835: VPCMPEQB YMM3,YMM15,YMM3 *)
| 0x29edbb => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM15)) (Extract 255 248 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM15)) (Extract 247 240 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM15)) (Extract 239 232 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM15)) (Extract 231 224 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM15)) (Extract 223 216 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM15)) (Extract 215 208 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM15)) (Extract 207 200 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM15)) (Extract 199 192 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM15)) (Extract 191 184 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM15)) (Extract 183 176 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM15)) (Extract 175 168 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM15)) (Extract 167 160 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM15)) (Extract 159 152 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM15)) (Extract 151 144 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM15)) (Extract 143 136 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM15)) (Extract 135 128 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM15)) (Extract 127 120 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM15)) (Extract 119 112 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM15)) (Extract 111 104 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM15)) (Extract 103 96 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM15)) (Extract 95 88 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM15)) (Extract 87 80 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM15)) (Extract 79 72 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM15)) (Extract 71 64 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM15)) (Extract 63 56 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM15)) (Extract 55 48 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM15)) (Extract 47 40 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM15)) (Extract 39 32 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM15)) (Extract 31 24 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM15)) (Extract 23 16 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM15)) (Extract 15 8 (Var R_YMM3)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM15)) (Extract 7 0 (Var R_YMM3)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM3 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029edbf: VPMOVMSKB ECX,YMM3 *)
(*    2747839: VPMOVMSKB ECX,YMM3 *)
| 0x29edbf => Some (4,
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
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029edc3: TEST ECX,ECX *)
(*    2747843: TEST ECX,ECX *)
| 0x29edc3 => Some (2,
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

(* 0x0029edc5: JNZ 0x0029ee10 *)
(*    2747845: JNZ 0x0029ee10 *)
| 0x29edc5 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29ee10 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029edc7: VPCMPEQB YMM5,YMM15,YMM5 *)
(*    2747847: VPCMPEQB YMM5,YMM15,YMM5 *)
| 0x29edc7 => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM15)) (Extract 255 248 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM15)) (Extract 247 240 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM15)) (Extract 239 232 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM15)) (Extract 231 224 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM15)) (Extract 223 216 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM15)) (Extract 215 208 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM15)) (Extract 207 200 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM15)) (Extract 199 192 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM15)) (Extract 191 184 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM15)) (Extract 183 176 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM15)) (Extract 175 168 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM15)) (Extract 167 160 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM15)) (Extract 159 152 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM15)) (Extract 151 144 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM15)) (Extract 143 136 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM15)) (Extract 135 128 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM15)) (Extract 127 120 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM15)) (Extract 119 112 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM15)) (Extract 111 104 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM15)) (Extract 103 96 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM15)) (Extract 95 88 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM15)) (Extract 87 80 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM15)) (Extract 79 72 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM15)) (Extract 71 64 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM15)) (Extract 63 56 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM15)) (Extract 55 48 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM15)) (Extract 47 40 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM15)) (Extract 39 32 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM15)) (Extract 31 24 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM15)) (Extract 23 16 (Var R_YMM5)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM15)) (Extract 15 8 (Var R_YMM5)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM15)) (Extract 7 0 (Var R_YMM5)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM5 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029edcb: VPMOVMSKB ECX,YMM5 *)
(*    2747851: VPMOVMSKB ECX,YMM5 *)
| 0x29edcb => Some (4,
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

(* 0x0029edcf: TEST ECX,ECX *)
(*    2747855: TEST ECX,ECX *)
| 0x29edcf => Some (2,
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

(* 0x0029edd1: JNZ 0x0029ee30 *)
(*    2747857: JNZ 0x0029ee30 *)
| 0x29edd1 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29ee30 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029edd3: TZCNT EDX,EDX *)
(*    2747859: TZCNT EDX,EDX *)
| 0x29edd3 => Some (4,
	Move (V_TEMP 0x480200) (Word 0x0 32) $;
	Move (V_TEMP 0x480300) (Extract 31 0 (Var R_RDX)) $;
	Rep (Word 33 32) (
			Move (V_TEMP 0x480200) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND (Var (V_TEMP 0x480300)) (Word 0x1 32))) (Word 0x0 32))))) (Var (V_TEMP 0x480200)) (BinOp OP_PLUS (Var (V_TEMP 0x480200)) (Word 0x1 32))) $;
			Move (V_TEMP 0x480300) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_AND (Var (V_TEMP 0x480300)) (Word 0x1 32))) (Word 0x0 32))))) (Var (V_TEMP 0x480300)) (BinOp OP_OR ((BinOp OP_RSHIFT (Var (V_TEMP 0x480300)) (Word 0x1 32))) (Word 0x80000000 32)))
		) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x480200)) (Word 0x0 32)))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (Var (V_TEMP 0x480200))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX)))
)

(* 0x0029edd7: MOVZX EAX,byte ptr [RDI + RDX*0x1 + 0x60] *)
(*    2747863: MOVZX EAX,byte ptr [RDI + RDX*0x1 + 0x60] *)
| 0x29edd7 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x60 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029eddc: MOVZX ECX,byte ptr [RSI + RDX*0x1 + 0x60] *)
(*    2747868: MOVZX ECX,byte ptr [RSI + RDX*0x1 + 0x60] *)
| 0x29eddc => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x60 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029ede1: SUB EAX,ECX *)
(*    2747873: SUB EAX,ECX *)
| 0x29ede1 => Some (2,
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

(* 0x0029ede3: XOR EAX,R8D *)
(*    2747875: XOR EAX,R8D *)
| 0x29ede3 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_XOR (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029ede6: SUB EAX,R8D *)
(*    2747878: SUB EAX,R8D *)
| 0x29ede6 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_R8)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029ede9: VZEROUPPER *)
(*    2747881: VZEROUPPER *)
| 0x29ede9 => Some (3,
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

(* 0x0029edec: RET *)
(*    2747884: RET *)
| 0x29edec => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029edf0: TZCNT ECX,ECX *)
(*    2747888: TZCNT ECX,ECX *)
| 0x29edf0 => Some (4,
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

(* 0x0029edf4: MOVZX EAX,byte ptr [RDI + RCX*0x1] *)
(*    2747892: MOVZX EAX,byte ptr [RDI + RCX*0x1] *)
| 0x29edf4 => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RCX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RDI) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 1) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029edf8: MOVZX ECX,byte ptr [RSI + RCX*0x1] *)
(*    2747896: MOVZX ECX,byte ptr [RSI + RCX*0x1] *)
| 0x29edf8 => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RCX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RSI) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 1) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029edfc: SUB EAX,ECX *)
(*    2747900: SUB EAX,ECX *)
| 0x29edfc => Some (2,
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

(* 0x0029edfe: XOR EAX,R8D *)
(*    2747902: XOR EAX,R8D *)
| 0x29edfe => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_XOR (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029ee01: SUB EAX,R8D *)
(*    2747905: SUB EAX,R8D *)
| 0x29ee01 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_R8)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029ee04: VZEROUPPER *)
(*    2747908: VZEROUPPER *)
| 0x29ee04 => Some (3,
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

(* 0x0029ee07: RET *)
(*    2747911: RET *)
| 0x29ee07 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029ee10: TZCNT ECX,ECX *)
(*    2747920: TZCNT ECX,ECX *)
| 0x29ee10 => Some (4,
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

(* 0x0029ee14: MOVZX EAX,byte ptr [RDI + RCX*0x1 + 0x20] *)
(*    2747924: MOVZX EAX,byte ptr [RDI + RCX*0x1 + 0x20] *)
| 0x29ee14 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x20 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RCX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029ee19: MOVZX ECX,byte ptr [RSI + RCX*0x1 + 0x20] *)
(*    2747929: MOVZX ECX,byte ptr [RSI + RCX*0x1 + 0x20] *)
| 0x29ee19 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x20 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RCX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029ee1e: SUB EAX,ECX *)
(*    2747934: SUB EAX,ECX *)
| 0x29ee1e => Some (2,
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

(* 0x0029ee20: XOR EAX,R8D *)
(*    2747936: XOR EAX,R8D *)
| 0x29ee20 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_XOR (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029ee23: SUB EAX,R8D *)
(*    2747939: SUB EAX,R8D *)
| 0x29ee23 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_R8)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029ee26: VZEROUPPER *)
(*    2747942: VZEROUPPER *)
| 0x29ee26 => Some (3,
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

(* 0x0029ee29: RET *)
(*    2747945: RET *)
| 0x29ee29 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029ee30: TZCNT ECX,ECX *)
(*    2747952: TZCNT ECX,ECX *)
| 0x29ee30 => Some (4,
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

(* 0x0029ee34: MOVZX EAX,byte ptr [RDI + RCX*0x1 + 0x40] *)
(*    2747956: MOVZX EAX,byte ptr [RDI + RCX*0x1 + 0x40] *)
| 0x29ee34 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x40 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RCX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029ee39: MOVZX ECX,byte ptr [RSI + RCX*0x1 + 0x40] *)
(*    2747961: MOVZX ECX,byte ptr [RSI + RCX*0x1 + 0x40] *)
| 0x29ee39 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x40 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RCX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029ee3e: SUB EAX,ECX *)
(*    2747966: SUB EAX,ECX *)
| 0x29ee3e => Some (2,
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

(* 0x0029ee40: XOR EAX,R8D *)
(*    2747968: XOR EAX,R8D *)
| 0x29ee40 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_XOR (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029ee43: SUB EAX,R8D *)
(*    2747971: SUB EAX,R8D *)
| 0x29ee43 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_R8)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029ee46: VZEROUPPER *)
(*    2747974: VZEROUPPER *)
| 0x29ee46 => Some (3,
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

(* 0x0029ee49: RET *)
(*    2747977: RET *)
| 0x29ee49 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029ee50: CMP EAX,-0x80 *)
(*    2747984: CMP EAX,-0x80 *)
| 0x29ee50 => Some (3,
	Move (V_TEMP 0x7d100) (Extract 31 0 (Var R_RAX)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d100)) (Word 0xffffff80 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d100)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0xffffff80 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0xffffff80 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xffffff80 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x7d300) (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0xffffff80 32)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d300)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029ee53: JZ 0x0029ed61 *)
(*    2747987: JZ 0x0029ed61 *)
| 0x29ee53 => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0x29ed61 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029ee59: CMP EAX,-0x60 *)
(*    2747993: CMP EAX,-0x60 *)
| 0x29ee59 => Some (3,
	Move (V_TEMP 0x7d100) (Extract 31 0 (Var R_RAX)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d100)) (Word 0xffffffa0 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d100)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0xffffffa0 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0xffffffa0 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xffffffa0 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x7d300) (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0xffffffa0 32)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d300)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029ee5c: JLE 0x0029ee80 *)
(*    2747996: JLE 0x0029ee80 *)
| 0x29ee5c => Some (2,
	Move (V_TEMP 0x25d00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Cast CAST_UNSIGNED 8 (Var R_OF)) (Cast CAST_UNSIGNED 8 (Var R_SF)))) $;
	Move (V_TEMP 0x25f00) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Var (V_TEMP 0x25d00))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25f00))) (
		Jmp (Word 0x29ee80 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029ee5e: VMOVDQA YMM0,ymmword ptr [RDI] *)
(*    2747998: VMOVDQA YMM0,ymmword ptr [RDI] *)
| 0x29ee5e => Some (4,
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var R_RDI) LittleE 32) $;
	Move R_YMM0 (Var (V_TEMP 0xd800)) $;
	Move R_YMM0 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var R_YMM0)))
)

(* 0x0029ee62: VPCMPEQB YMM1,YMM0,ymmword ptr [RSI] *)
(*    2748002: VPCMPEQB YMM1,YMM0,ymmword ptr [RSI] *)
| 0x29ee62 => Some (4,
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var R_RSI) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM0)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM0)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM0)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM0)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM0)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM0)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM0)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM0)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM0)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM0)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM0)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM0)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM0)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM0)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM0)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM0)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029ee66: VPCMPEQB YMM2,YMM15,YMM0 *)
(*    2748006: VPCMPEQB YMM2,YMM15,YMM0 *)
| 0x29ee66 => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM15)) (Extract 255 248 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM15)) (Extract 247 240 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM15)) (Extract 239 232 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM15)) (Extract 231 224 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM15)) (Extract 223 216 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM15)) (Extract 215 208 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM15)) (Extract 207 200 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM15)) (Extract 199 192 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM15)) (Extract 191 184 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM15)) (Extract 183 176 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM15)) (Extract 175 168 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM15)) (Extract 167 160 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM15)) (Extract 159 152 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM15)) (Extract 151 144 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM15)) (Extract 143 136 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM15)) (Extract 135 128 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM15)) (Extract 127 120 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM15)) (Extract 119 112 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM15)) (Extract 111 104 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM15)) (Extract 103 96 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM15)) (Extract 95 88 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM15)) (Extract 87 80 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM15)) (Extract 79 72 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM15)) (Extract 71 64 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM15)) (Extract 63 56 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM15)) (Extract 55 48 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM15)) (Extract 47 40 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM15)) (Extract 39 32 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM15)) (Extract 31 24 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM15)) (Extract 23 16 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM15)) (Extract 15 8 (Var R_YMM0)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM15)) (Extract 7 0 (Var R_YMM0)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029ee6a: VPANDN YMM1,YMM2,YMM1 *)
(*    2748010: VPANDN YMM1,YMM2,YMM1 *)
| 0x29ee6a => Some (4,
	Move (V_TEMP 0x288800) (UnOp OP_NOT (Var R_YMM2)) $;
	Move (V_TEMP 0x288a00) (BinOp OP_AND (Var (V_TEMP 0x288800)) (Var R_YMM1)) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x288a00))))
)

(* 0x0029ee6e: VPMOVMSKB ECX,YMM1 *)
(*    2748014: VPMOVMSKB ECX,YMM1 *)
| 0x29ee6e => Some (4,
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
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029ee72: INC ECX *)
(*    2748018: INC ECX *)
| 0x29ee72 => Some (2,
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

(* 0x0029ee74: JNZ 0x0029edf0 *)
(*    2748020: JNZ 0x0029edf0 *)
| 0x29ee74 => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29edf0 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029ee7a: CMP EAX,-0x40 *)
(*    2748026: CMP EAX,-0x40 *)
| 0x29ee7a => Some (3,
	Move (V_TEMP 0x7d100) (Extract 31 0 (Var R_RAX)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d100)) (Word 0xffffffc0 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d100)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0xffffffc0 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0xffffffc0 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xffffffc0 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x7d300) (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0xffffffc0 32)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d300)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029ee7d: JG 0x0029eed4 *)
(*    2748029: JG 0x0029eed4 *)
| 0x29ee7d => Some (2,
	Move (V_TEMP 0x26000) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	Move (V_TEMP 0x26100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Cast CAST_UNSIGNED 8 (Var R_OF)) (Cast CAST_UNSIGNED 8 (Var R_SF)))) $;
	Move (V_TEMP 0x26300) (BinOp OP_AND (Var (V_TEMP 0x26000)) (Var (V_TEMP 0x26100))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x26300))) (
		Jmp (Word 0x29eed4 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029ee7f: NOP *)
(*    2748031: NOP *)
| 0x29ee7f => Some (1,
	Nop
)

(* 0x0029ee80: SUB EAX,-0x80 *)
(*    2748032: SUB EAX,-0x80 *)
| 0x29ee80 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RAX)) (Word 0xffffff80 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Word 0xffffff80 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Word 0xffffff80 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xffffff80 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Word 0xffffff80 32))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029ee83: VMOVDQU YMM0,ymmword ptr [RDI + RAX*0x1 + -0x20] *)
(*    2748035: VMOVDQU YMM0,ymmword ptr [RDI + RAX*0x1 + -0x20] *)
| 0x29ee83 => Some (6,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffe0 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 32) $;
	Move R_YMM0 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd800))))
)

(* 0x0029ee89: VPCMPEQB YMM1,YMM0,ymmword ptr [RSI + RAX*0x1 + -0x20] *)
(*    2748041: VPCMPEQB YMM1,YMM0,ymmword ptr [RSI + RAX*0x1 + -0x20] *)
| 0x29ee89 => Some (6,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffe0 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM0)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM0)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM0)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM0)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM0)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM0)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM0)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM0)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM0)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM0)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM0)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM0)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM0)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM0)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM0)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM0)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029ee8f: VPCMPEQB YMM2,YMM15,YMM0 *)
(*    2748047: VPCMPEQB YMM2,YMM15,YMM0 *)
| 0x29ee8f => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM15)) (Extract 255 248 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM15)) (Extract 247 240 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM15)) (Extract 239 232 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM15)) (Extract 231 224 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM15)) (Extract 223 216 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM15)) (Extract 215 208 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM15)) (Extract 207 200 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM15)) (Extract 199 192 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM15)) (Extract 191 184 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM15)) (Extract 183 176 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM15)) (Extract 175 168 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM15)) (Extract 167 160 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM15)) (Extract 159 152 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM15)) (Extract 151 144 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM15)) (Extract 143 136 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM15)) (Extract 135 128 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM15)) (Extract 127 120 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM15)) (Extract 119 112 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM15)) (Extract 111 104 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM15)) (Extract 103 96 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM15)) (Extract 95 88 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM15)) (Extract 87 80 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM15)) (Extract 79 72 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM15)) (Extract 71 64 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM15)) (Extract 63 56 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM15)) (Extract 55 48 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM15)) (Extract 47 40 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM15)) (Extract 39 32 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM15)) (Extract 31 24 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM15)) (Extract 23 16 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM15)) (Extract 15 8 (Var R_YMM0)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM15)) (Extract 7 0 (Var R_YMM0)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029ee93: VPANDN YMM1,YMM2,YMM1 *)
(*    2748051: VPANDN YMM1,YMM2,YMM1 *)
| 0x29ee93 => Some (4,
	Move (V_TEMP 0x288800) (UnOp OP_NOT (Var R_YMM2)) $;
	Move (V_TEMP 0x288a00) (BinOp OP_AND (Var (V_TEMP 0x288800)) (Var R_YMM1)) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x288a00))))
)

(* 0x0029ee97: VPMOVMSKB ECX,YMM1 *)
(*    2748055: VPMOVMSKB ECX,YMM1 *)
| 0x29ee97 => Some (4,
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
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029ee9b: MOV R10D,0xffffffff *)
(*    2748059: MOV R10D,0xffffffff *)
| 0x29ee9b => Some (6,
	Move R_R10 (Word 0xffffffff 64)
)

(* 0x0029eea1: SHLX R10D,R10D,ESI *)
(*    2748065: SHLX R10D,R10D,ESI *)
| 0x29eea1 => Some (5,
	Move (V_TEMP 0x486e00) (BinOp OP_AND (Extract 31 0 (Var R_RSI)) (Word 0x1f 32)) $;
	Move R_R10 (Concat (Extract 63 32 (Var R_R10)) (BinOp OP_LSHIFT (Extract 31 0 (Var R_R10)) (Var (V_TEMP 0x486e00)))) $;
	Move R_R10 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R10)))
)

(* 0x0029eea6: NOT ECX *)
(*    2748070: NOT ECX *)
| 0x29eea6 => Some (2,
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (UnOp OP_NOT (Extract 31 0 (Var R_RCX)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029eea8: MOV EDX,EAX *)
(*    2748072: MOV EDX,EAX *)
| 0x29eea8 => Some (2,
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (Extract 31 0 (Var R_RAX))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX)))
)

(* 0x0029eeaa: ADD EAX,0xf80 *)
(*    2748074: ADD EAX,0xf80 *)
| 0x29eeaa => Some (5,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0xf80 32)) (Extract 31 0 (Var R_RAX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0xf80 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xf80 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0xf80 32))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029eeaf: AND ECX,R10D *)
(*    2748079: AND ECX,R10D *)
| 0x29eeaf => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Extract 31 0 (Var R_R10)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029eeb2: JZ 0x0029ed61 *)
(*    2748082: JZ 0x0029ed61 *)
| 0x29eeb2 => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0x29ed61 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029eeb8: TZCNT ECX,ECX *)
(*    2748088: TZCNT ECX,ECX *)
| 0x29eeb8 => Some (4,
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

(* 0x0029eebc: ADD ECX,EDX *)
(*    2748092: ADD ECX,EDX *)
| 0x29eebc => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_RCX)) (Extract 31 0 (Var R_RDX))) (Extract 31 0 (Var R_RCX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RCX)) (Extract 31 0 (Var R_RDX))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RCX)) (Extract 31 0 (Var R_RDX)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029eebe: MOVZX EAX,byte ptr [RDI + RCX*0x1 + -0x20] *)
(*    2748094: MOVZX EAX,byte ptr [RDI + RCX*0x1 + -0x20] *)
| 0x29eebe => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffe0 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RCX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029eec3: MOVZX ECX,byte ptr [RSI + RCX*0x1 + -0x20] *)
(*    2748099: MOVZX ECX,byte ptr [RSI + RCX*0x1 + -0x20] *)
| 0x29eec3 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffe0 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RCX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029eec8: SUB EAX,ECX *)
(*    2748104: SUB EAX,ECX *)
| 0x29eec8 => Some (2,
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

(* 0x0029eeca: XOR EAX,R8D *)
(*    2748106: XOR EAX,R8D *)
| 0x29eeca => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_XOR (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029eecd: SUB EAX,R8D *)
(*    2748109: SUB EAX,R8D *)
| 0x29eecd => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_R8)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029eed0: VZEROUPPER *)
(*    2748112: VZEROUPPER *)
| 0x29eed0 => Some (3,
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

(* 0x0029eed3: RET *)
(*    2748115: RET *)
| 0x29eed3 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029eed4: VMOVDQU YMM0,ymmword ptr [RDI + 0x20] *)
(*    2748116: VMOVDQU YMM0,ymmword ptr [RDI + 0x20] *)
| 0x29eed4 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move R_YMM0 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd800))))
)

(* 0x0029eed9: VPCMPEQB YMM1,YMM0,ymmword ptr [RSI + 0x20] *)
(*    2748121: VPCMPEQB YMM1,YMM0,ymmword ptr [RSI + 0x20] *)
| 0x29eed9 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM0)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM0)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM0)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM0)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM0)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM0)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM0)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM0)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM0)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM0)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM0)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM0)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM0)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM0)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM0)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM0)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029eede: VPCMPEQB YMM2,YMM15,YMM0 *)
(*    2748126: VPCMPEQB YMM2,YMM15,YMM0 *)
| 0x29eede => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM15)) (Extract 255 248 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM15)) (Extract 247 240 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM15)) (Extract 239 232 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM15)) (Extract 231 224 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM15)) (Extract 223 216 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM15)) (Extract 215 208 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM15)) (Extract 207 200 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM15)) (Extract 199 192 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM15)) (Extract 191 184 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM15)) (Extract 183 176 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM15)) (Extract 175 168 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM15)) (Extract 167 160 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM15)) (Extract 159 152 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM15)) (Extract 151 144 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM15)) (Extract 143 136 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM15)) (Extract 135 128 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM15)) (Extract 127 120 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM15)) (Extract 119 112 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM15)) (Extract 111 104 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM15)) (Extract 103 96 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM15)) (Extract 95 88 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM15)) (Extract 87 80 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM15)) (Extract 79 72 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM15)) (Extract 71 64 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM15)) (Extract 63 56 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM15)) (Extract 55 48 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM15)) (Extract 47 40 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM15)) (Extract 39 32 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM15)) (Extract 31 24 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM15)) (Extract 23 16 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM15)) (Extract 15 8 (Var R_YMM0)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM15)) (Extract 7 0 (Var R_YMM0)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029eee2: VPANDN YMM1,YMM2,YMM1 *)
(*    2748130: VPANDN YMM1,YMM2,YMM1 *)
| 0x29eee2 => Some (4,
	Move (V_TEMP 0x288800) (UnOp OP_NOT (Var R_YMM2)) $;
	Move (V_TEMP 0x288a00) (BinOp OP_AND (Var (V_TEMP 0x288800)) (Var R_YMM1)) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x288a00))))
)

(* 0x0029eee6: VPMOVMSKB ECX,YMM1 *)
(*    2748134: VPMOVMSKB ECX,YMM1 *)
| 0x29eee6 => Some (4,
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
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029eeea: INC ECX *)
(*    2748138: INC ECX *)
| 0x29eeea => Some (2,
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

(* 0x0029eeec: JNZ 0x0029ee10 *)
(*    2748140: JNZ 0x0029ee10 *)
| 0x29eeec => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29ee10 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029eef2: SUB EAX,-0x80 *)
(*    2748146: SUB EAX,-0x80 *)
| 0x29eef2 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RAX)) (Word 0xffffff80 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Word 0xffffff80 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Word 0xffffff80 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xffffff80 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Word 0xffffff80 32))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029eef5: VMOVDQU YMM0,ymmword ptr [RDI + RAX*0x1 + -0x40] *)
(*    2748149: VMOVDQU YMM0,ymmword ptr [RDI + RAX*0x1 + -0x40] *)
| 0x29eef5 => Some (6,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffc0 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 32) $;
	Move R_YMM0 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd800))))
)

(* 0x0029eefb: VPCMPEQB YMM1,YMM0,ymmword ptr [RSI + RAX*0x1 + -0x40] *)
(*    2748155: VPCMPEQB YMM1,YMM0,ymmword ptr [RSI + RAX*0x1 + -0x40] *)
| 0x29eefb => Some (6,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffc0 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM0)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM0)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM0)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM0)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM0)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM0)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM0)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM0)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM0)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM0)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM0)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM0)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM0)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM0)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM0)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM0)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029ef01: VPCMPEQB YMM2,YMM15,YMM0 *)
(*    2748161: VPCMPEQB YMM2,YMM15,YMM0 *)
| 0x29ef01 => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM15)) (Extract 255 248 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM15)) (Extract 247 240 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM15)) (Extract 239 232 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM15)) (Extract 231 224 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM15)) (Extract 223 216 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM15)) (Extract 215 208 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM15)) (Extract 207 200 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM15)) (Extract 199 192 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM15)) (Extract 191 184 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM15)) (Extract 183 176 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM15)) (Extract 175 168 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM15)) (Extract 167 160 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM15)) (Extract 159 152 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM15)) (Extract 151 144 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM15)) (Extract 143 136 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM15)) (Extract 135 128 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM15)) (Extract 127 120 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM15)) (Extract 119 112 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM15)) (Extract 111 104 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM15)) (Extract 103 96 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM15)) (Extract 95 88 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM15)) (Extract 87 80 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM15)) (Extract 79 72 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM15)) (Extract 71 64 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM15)) (Extract 63 56 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM15)) (Extract 55 48 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM15)) (Extract 47 40 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM15)) (Extract 39 32 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM15)) (Extract 31 24 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM15)) (Extract 23 16 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM15)) (Extract 15 8 (Var R_YMM0)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM15)) (Extract 7 0 (Var R_YMM0)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029ef05: VPANDN YMM1,YMM2,YMM1 *)
(*    2748165: VPANDN YMM1,YMM2,YMM1 *)
| 0x29ef05 => Some (4,
	Move (V_TEMP 0x288800) (UnOp OP_NOT (Var R_YMM2)) $;
	Move (V_TEMP 0x288a00) (BinOp OP_AND (Var (V_TEMP 0x288800)) (Var R_YMM1)) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x288a00))))
)

(* 0x0029ef09: VPMOVMSKB ECX,YMM1 *)
(*    2748169: VPMOVMSKB ECX,YMM1 *)
| 0x29ef09 => Some (4,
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
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029ef0d: INC ECX *)
(*    2748173: INC ECX *)
| 0x29ef0d => Some (2,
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

(* 0x0029ef0f: JNZ 0x0029ef70 *)
(*    2748175: JNZ 0x0029ef70 *)
| 0x29ef0f => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29ef70 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029ef11: VMOVDQU YMM0,ymmword ptr [RDI + RAX*0x1 + -0x20] *)
(*    2748177: VMOVDQU YMM0,ymmword ptr [RDI + RAX*0x1 + -0x20] *)
| 0x29ef11 => Some (6,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffe0 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 32) $;
	Move R_YMM0 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd800))))
)

(* 0x0029ef17: VPCMPEQB YMM1,YMM0,ymmword ptr [RSI + RAX*0x1 + -0x20] *)
(*    2748183: VPCMPEQB YMM1,YMM0,ymmword ptr [RSI + RAX*0x1 + -0x20] *)
| 0x29ef17 => Some (6,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffe0 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM0)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM0)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM0)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM0)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM0)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM0)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM0)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM0)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM0)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM0)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM0)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM0)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM0)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM0)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM0)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM0)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029ef1d: VPCMPEQB YMM2,YMM15,YMM0 *)
(*    2748189: VPCMPEQB YMM2,YMM15,YMM0 *)
| 0x29ef1d => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM15)) (Extract 255 248 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM15)) (Extract 247 240 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM15)) (Extract 239 232 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM15)) (Extract 231 224 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM15)) (Extract 223 216 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM15)) (Extract 215 208 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM15)) (Extract 207 200 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM15)) (Extract 199 192 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM15)) (Extract 191 184 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM15)) (Extract 183 176 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM15)) (Extract 175 168 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM15)) (Extract 167 160 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM15)) (Extract 159 152 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM15)) (Extract 151 144 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM15)) (Extract 143 136 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM15)) (Extract 135 128 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM15)) (Extract 127 120 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM15)) (Extract 119 112 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM15)) (Extract 111 104 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM15)) (Extract 103 96 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM15)) (Extract 95 88 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM15)) (Extract 87 80 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM15)) (Extract 79 72 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM15)) (Extract 71 64 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM15)) (Extract 63 56 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM15)) (Extract 55 48 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM15)) (Extract 47 40 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM15)) (Extract 39 32 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM15)) (Extract 31 24 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM15)) (Extract 23 16 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM15)) (Extract 15 8 (Var R_YMM0)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM15)) (Extract 7 0 (Var R_YMM0)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029ef21: VPANDN YMM1,YMM2,YMM1 *)
(*    2748193: VPANDN YMM1,YMM2,YMM1 *)
| 0x29ef21 => Some (4,
	Move (V_TEMP 0x288800) (UnOp OP_NOT (Var R_YMM2)) $;
	Move (V_TEMP 0x288a00) (BinOp OP_AND (Var (V_TEMP 0x288800)) (Var R_YMM1)) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x288a00))))
)

(* 0x0029ef25: VPMOVMSKB ECX,YMM1 *)
(*    2748197: VPMOVMSKB ECX,YMM1 *)
| 0x29ef25 => Some (4,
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
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029ef29: INC ECX *)
(*    2748201: INC ECX *)
| 0x29ef29 => Some (2,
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

(* 0x0029ef2b: JNZ 0x0029ef73 *)
(*    2748203: JNZ 0x0029ef73 *)
| 0x29ef2b => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29ef73 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029ef2d: VMOVDQA YMM4,ymmword ptr [RDI + 0x40] *)
(*    2748205: VMOVDQA YMM4,ymmword ptr [RDI + 0x40] *)
| 0x29ef2d => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x40 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move R_YMM4 (Var (V_TEMP 0xd800)) $;
	Move R_YMM4 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var R_YMM4)))
)

(* 0x0029ef32: VMOVDQA YMM6,ymmword ptr [RDI + 0x60] *)
(*    2748210: VMOVDQA YMM6,ymmword ptr [RDI + 0x60] *)
| 0x29ef32 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x60 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move R_YMM6 (Var (V_TEMP 0xd800)) $;
	Move R_YMM6 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var R_YMM6)))
)

(* 0x0029ef37: VPCMPEQB YMM5,YMM4,ymmword ptr [RSI + 0x40] *)
(*    2748215: VPCMPEQB YMM5,YMM4,ymmword ptr [RSI + 0x40] *)
| 0x29ef37 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x40 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM4)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM4)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM4)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM4)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM4)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM4)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM4)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM4)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM4)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM4)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM4)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM4)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM4)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM4)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM4)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM4)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM4)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM4)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM4)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM4)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM4)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM4)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM4)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM4)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM4)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM4)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM4)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM4)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM4)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM4)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM4)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM4)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM5 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029ef3c: VPCMPEQB YMM7,YMM6,ymmword ptr [RSI + 0x60] *)
(*    2748220: VPCMPEQB YMM7,YMM6,ymmword ptr [RSI + 0x60] *)
| 0x29ef3c => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x60 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM6)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM6)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM6)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM6)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM6)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM6)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM6)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM6)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM6)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM6)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM6)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM6)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM6)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM6)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM6)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM6)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM6)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM6)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM6)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM6)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM6)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM6)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM6)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM6)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM6)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM6)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM6)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM6)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM6)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM6)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM6)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM6)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM7 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029ef41: VPAND YMM5,YMM5,YMM4 *)
(*    2748225: VPAND YMM5,YMM5,YMM4 *)
| 0x29ef41 => Some (4,
	Move (V_TEMP 0x288300) (BinOp OP_AND (Var R_YMM5) (Var R_YMM4)) $;
	Move R_YMM5 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x288300))))
)

(* 0x0029ef45: VPAND YMM7,YMM7,YMM6 *)
(*    2748229: VPAND YMM7,YMM7,YMM6 *)
| 0x29ef45 => Some (4,
	Move (V_TEMP 0x288300) (BinOp OP_AND (Var R_YMM7) (Var R_YMM6)) $;
	Move R_YMM7 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x288300))))
)

(* 0x0029ef49: VPMINUB YMM7,YMM7,YMM5 *)
(*    2748233: VPMINUB YMM7,YMM7,YMM5 *)
| 0x29ef49 => Some (4,
	Move (V_TEMP 0x306c00) (Concat (Ite (BinOp OP_LT (Extract 255 248 (Var R_YMM7)) (Extract 255 248 (Var R_YMM5))) (Extract 255 248 (Var R_YMM7)) (Extract 255 248 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 247 240 (Var R_YMM7)) (Extract 247 240 (Var R_YMM5))) (Extract 247 240 (Var R_YMM7)) (Extract 247 240 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 239 232 (Var R_YMM7)) (Extract 239 232 (Var R_YMM5))) (Extract 239 232 (Var R_YMM7)) (Extract 239 232 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 231 224 (Var R_YMM7)) (Extract 231 224 (Var R_YMM5))) (Extract 231 224 (Var R_YMM7)) (Extract 231 224 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 223 216 (Var R_YMM7)) (Extract 223 216 (Var R_YMM5))) (Extract 223 216 (Var R_YMM7)) (Extract 223 216 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 215 208 (Var R_YMM7)) (Extract 215 208 (Var R_YMM5))) (Extract 215 208 (Var R_YMM7)) (Extract 215 208 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 207 200 (Var R_YMM7)) (Extract 207 200 (Var R_YMM5))) (Extract 207 200 (Var R_YMM7)) (Extract 207 200 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 199 192 (Var R_YMM7)) (Extract 199 192 (Var R_YMM5))) (Extract 199 192 (Var R_YMM7)) (Extract 199 192 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 191 184 (Var R_YMM7)) (Extract 191 184 (Var R_YMM5))) (Extract 191 184 (Var R_YMM7)) (Extract 191 184 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 183 176 (Var R_YMM7)) (Extract 183 176 (Var R_YMM5))) (Extract 183 176 (Var R_YMM7)) (Extract 183 176 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 175 168 (Var R_YMM7)) (Extract 175 168 (Var R_YMM5))) (Extract 175 168 (Var R_YMM7)) (Extract 175 168 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 167 160 (Var R_YMM7)) (Extract 167 160 (Var R_YMM5))) (Extract 167 160 (Var R_YMM7)) (Extract 167 160 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 159 152 (Var R_YMM7)) (Extract 159 152 (Var R_YMM5))) (Extract 159 152 (Var R_YMM7)) (Extract 159 152 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 151 144 (Var R_YMM7)) (Extract 151 144 (Var R_YMM5))) (Extract 151 144 (Var R_YMM7)) (Extract 151 144 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 143 136 (Var R_YMM7)) (Extract 143 136 (Var R_YMM5))) (Extract 143 136 (Var R_YMM7)) (Extract 143 136 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 135 128 (Var R_YMM7)) (Extract 135 128 (Var R_YMM5))) (Extract 135 128 (Var R_YMM7)) (Extract 135 128 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 127 120 (Var R_YMM7)) (Extract 127 120 (Var R_YMM5))) (Extract 127 120 (Var R_YMM7)) (Extract 127 120 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 119 112 (Var R_YMM7)) (Extract 119 112 (Var R_YMM5))) (Extract 119 112 (Var R_YMM7)) (Extract 119 112 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 111 104 (Var R_YMM7)) (Extract 111 104 (Var R_YMM5))) (Extract 111 104 (Var R_YMM7)) (Extract 111 104 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 103 96 (Var R_YMM7)) (Extract 103 96 (Var R_YMM5))) (Extract 103 96 (Var R_YMM7)) (Extract 103 96 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 95 88 (Var R_YMM7)) (Extract 95 88 (Var R_YMM5))) (Extract 95 88 (Var R_YMM7)) (Extract 95 88 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 87 80 (Var R_YMM7)) (Extract 87 80 (Var R_YMM5))) (Extract 87 80 (Var R_YMM7)) (Extract 87 80 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 79 72 (Var R_YMM7)) (Extract 79 72 (Var R_YMM5))) (Extract 79 72 (Var R_YMM7)) (Extract 79 72 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 71 64 (Var R_YMM7)) (Extract 71 64 (Var R_YMM5))) (Extract 71 64 (Var R_YMM7)) (Extract 71 64 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 63 56 (Var R_YMM7)) (Extract 63 56 (Var R_YMM5))) (Extract 63 56 (Var R_YMM7)) (Extract 63 56 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 55 48 (Var R_YMM7)) (Extract 55 48 (Var R_YMM5))) (Extract 55 48 (Var R_YMM7)) (Extract 55 48 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 47 40 (Var R_YMM7)) (Extract 47 40 (Var R_YMM5))) (Extract 47 40 (Var R_YMM7)) (Extract 47 40 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 39 32 (Var R_YMM7)) (Extract 39 32 (Var R_YMM5))) (Extract 39 32 (Var R_YMM7)) (Extract 39 32 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 31 24 (Var R_YMM7)) (Extract 31 24 (Var R_YMM5))) (Extract 31 24 (Var R_YMM7)) (Extract 31 24 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 23 16 (Var R_YMM7)) (Extract 23 16 (Var R_YMM5))) (Extract 23 16 (Var R_YMM7)) (Extract 23 16 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 15 8 (Var R_YMM7)) (Extract 15 8 (Var R_YMM5))) (Extract 15 8 (Var R_YMM7)) (Extract 15 8 (Var R_YMM5))) (Ite (BinOp OP_LT (Extract 7 0 (Var R_YMM7)) (Extract 7 0 (Var R_YMM5))) (Extract 7 0 (Var R_YMM7)) (Extract 7 0 (Var R_YMM5)))))))))))))))))))))))))))))))))) $;
	Move R_YMM7 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x306c00))))
)

(* 0x0029ef4d: VPCMPEQB YMM7,YMM15,YMM7 *)
(*    2748237: VPCMPEQB YMM7,YMM15,YMM7 *)
| 0x29ef4d => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM15)) (Extract 255 248 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM15)) (Extract 247 240 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM15)) (Extract 239 232 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM15)) (Extract 231 224 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM15)) (Extract 223 216 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM15)) (Extract 215 208 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM15)) (Extract 207 200 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM15)) (Extract 199 192 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM15)) (Extract 191 184 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM15)) (Extract 183 176 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM15)) (Extract 175 168 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM15)) (Extract 167 160 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM15)) (Extract 159 152 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM15)) (Extract 151 144 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM15)) (Extract 143 136 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM15)) (Extract 135 128 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM15)) (Extract 127 120 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM15)) (Extract 119 112 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM15)) (Extract 111 104 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM15)) (Extract 103 96 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM15)) (Extract 95 88 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM15)) (Extract 87 80 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM15)) (Extract 79 72 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM15)) (Extract 71 64 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM15)) (Extract 63 56 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM15)) (Extract 55 48 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM15)) (Extract 47 40 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM15)) (Extract 39 32 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM15)) (Extract 31 24 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM15)) (Extract 23 16 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM15)) (Extract 15 8 (Var R_YMM7)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM15)) (Extract 7 0 (Var R_YMM7)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM7 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029ef51: VPMOVMSKB EDX,YMM7 *)
(*    2748241: VPMOVMSKB EDX,YMM7 *)
| 0x29ef51 => Some (4,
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
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX)))
)

(* 0x0029ef55: TEST EDX,EDX *)
(*    2748245: TEST EDX,EDX *)
| 0x29ef55 => Some (2,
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

(* 0x0029ef57: JNZ 0x0029edc7 *)
(*    2748247: JNZ 0x0029edc7 *)
| 0x29ef57 => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29edc7 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029ef5d: SUB RDI,-0x80 *)
(*    2748253: SUB RDI,-0x80 *)
| 0x29ef5d => Some (4,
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

(* 0x0029ef61: SUB RSI,-0x80 *)
(*    2748257: SUB RSI,-0x80 *)
| 0x29ef61 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RSI) (Word 0xffffffffffffff80 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RSI) (Word 0xffffffffffffff80 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RSI) (Word 0xffffffffffffff80 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xffffffffffffff80 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSI (BinOp OP_MINUS (Var R_RSI) (Word 0xffffffffffffff80 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RSI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RSI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RSI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029ef65: ADD EAX,0xf00 *)
(*    2748261: ADD EAX,0xf00 *)
| 0x29ef65 => Some (5,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0xf00 32)) (Extract 31 0 (Var R_RAX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0xf00 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xf00 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0xf00 32))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029ef6a: JMP 0x0029ed61 *)
(*    2748266: JMP 0x0029ed61 *)
| 0x29ef6a => Some (5,
	Jmp (Word 0x29ed61 64)
)

(* 0x0029ef70: ADD EAX,-0x20 *)
(*    2748272: ADD EAX,-0x20 *)
| 0x29ef70 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0xffffffe0 32)) (Extract 31 0 (Var R_RAX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0xffffffe0 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xffffffe0 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0xffffffe0 32))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029ef73: TZCNT ECX,ECX *)
(*    2748275: TZCNT ECX,ECX *)
| 0x29ef73 => Some (4,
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

(* 0x0029ef77: ADD ECX,EAX *)
(*    2748279: ADD ECX,EAX *)
| 0x29ef77 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_RCX)) (Extract 31 0 (Var R_RAX))) (Extract 31 0 (Var R_RCX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RCX)) (Extract 31 0 (Var R_RAX))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RCX)) (Extract 31 0 (Var R_RAX)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029ef79: MOVZX EAX,byte ptr [RDI + RCX*0x1 + -0x20] *)
(*    2748281: MOVZX EAX,byte ptr [RDI + RCX*0x1 + -0x20] *)
| 0x29ef79 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffe0 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RCX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029ef7e: MOVZX ECX,byte ptr [RSI + RCX*0x1 + -0x20] *)
(*    2748286: MOVZX ECX,byte ptr [RSI + RCX*0x1 + -0x20] *)
| 0x29ef7e => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffffe0 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RCX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029ef83: SUB EAX,ECX *)
(*    2748291: SUB EAX,ECX *)
| 0x29ef83 => Some (2,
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

(* 0x0029ef85: XOR EAX,R8D *)
(*    2748293: XOR EAX,R8D *)
| 0x29ef85 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_XOR (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029ef88: SUB EAX,R8D *)
(*    2748296: SUB EAX,R8D *)
| 0x29ef88 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_R8)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029ef8b: VZEROUPPER *)
(*    2748299: VZEROUPPER *)
| 0x29ef8b => Some (3,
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

(* 0x0029ef8e: RET *)
(*    2748302: RET *)
| 0x29ef8e => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029ef90: TEST EAX,0x1f00000 *)
(*    2748304: TEST EAX,0x1f00000 *)
| 0x29ef90 => Some (5,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe4b00) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0x1f00000 32)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe4b00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe4b00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe4b00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029ef95: JZ 0x0029ec6b *)
(*    2748309: JZ 0x0029ec6b *)
| 0x29ef95 => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0x29ec6b 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029ef9b: MOV EAX,EDI *)
(*    2748315: MOV EAX,EDI *)
| 0x29ef9b => Some (2,
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Extract 31 0 (Var R_RDI))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029ef9d: MOV ECX,ESI *)
(*    2748317: MOV ECX,ESI *)
| 0x29ef9d => Some (2,
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Extract 31 0 (Var R_RSI))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029ef9f: AND EAX,0xfff *)
(*    2748319: AND EAX,0xfff *)
| 0x29ef9f => Some (5,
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

(* 0x0029efa4: AND ECX,0xfff *)
(*    2748324: AND ECX,0xfff *)
| 0x29efa4 => Some (6,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xfff 32))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029efaa: XOR EDX,EDX *)
(*    2748330: XOR EDX,EDX *)
| 0x29efaa => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (BinOp OP_XOR (Extract 31 0 (Var R_RDX)) (Extract 31 0 (Var R_RDX)))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RDX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029efac: CMP ECX,EAX *)
(*    2748332: CMP ECX,EAX *)
| 0x29efac => Some (2,
	Move (V_TEMP 0x7dd00) (Extract 31 0 (Var R_RCX)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7dd00)) (Extract 31 0 (Var R_RAX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7dd00)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7dd00)) (Extract 31 0 (Var R_RAX))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7dd00)) (Extract 31 0 (Var R_RAX))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x7df00) (BinOp OP_MINUS (Var (V_TEMP 0x7dd00)) (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7df00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7df00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7df00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029efae: JG 0x0029f030 *)
(*    2748334: JG 0x0029f030 *)
| 0x29efae => Some (6,
	Move (V_TEMP 0x26000) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	Move (V_TEMP 0x26100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Cast CAST_UNSIGNED 8 (Var R_OF)) (Cast CAST_UNSIGNED 8 (Var R_SF)))) $;
	Move (V_TEMP 0x26300) (BinOp OP_AND (Var (V_TEMP 0x26000)) (Var (V_TEMP 0x26100))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x26300))) (
		Jmp (Word 0x29f030 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029efb4: SUB EAX,0xf80 *)
(*    2748340: SUB EAX,0xf80 *)
| 0x29efb4 => Some (5,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RAX)) (Word 0xf80 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Word 0xf80 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Word 0xf80 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xf80 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Word 0xf80 32))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029efb9: JBE 0x0029ec6b *)
(*    2748345: JBE 0x0029ec6b *)
| 0x29efb9 => Some (6,
	Move (V_TEMP 0x25100) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25100))) (
		Jmp (Word 0x29ec6b 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029efbf: XOR R8D,R8D *)
(*    2748351: XOR R8D,R8D *)
| 0x29efbf => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_R8 (Concat (Extract 63 32 (Var R_R8)) (BinOp OP_XOR (Extract 31 0 (Var R_R8)) (Extract 31 0 (Var R_R8)))) $;
	Move R_R8 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R8))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_R8)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_R8)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_R8)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029efc2: SUB EAX,0x60 *)
(*    2748354: SUB EAX,0x60 *)
| 0x29efc2 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RAX)) (Word 0x60 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Word 0x60 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Word 0x60 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x60 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Word 0x60 32))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029efc5: JG 0x0029f058 *)
(*    2748357: JG 0x0029f058 *)
| 0x29efc5 => Some (6,
	Move (V_TEMP 0x26000) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	Move (V_TEMP 0x26100) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Cast CAST_UNSIGNED 8 (Var R_OF)) (Cast CAST_UNSIGNED 8 (Var R_SF)))) $;
	Move (V_TEMP 0x26300) (BinOp OP_AND (Var (V_TEMP 0x26000)) (Var (V_TEMP 0x26100))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x26300))) (
		Jmp (Word 0x29f058 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029efcb: NOP dword ptr [RAX + RAX*0x1] *)
(*    2748363: NOP dword ptr [RAX + RAX*0x1] *)
| 0x29efcb => Some (5,
	Move (V_TEMP 0xa200) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa400) (BinOp OP_PLUS (Var R_RAX) (Var (V_TEMP 0xa200)))
)

(* 0x0029efd0: VMOVDQU YMM0,ymmword ptr [RDI + RDX*0x1] *)
(*    2748368: VMOVDQU YMM0,ymmword ptr [RDI + RDX*0x1] *)
| 0x29efd0 => Some (5,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RDI) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 32) $;
	Move R_YMM0 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd800))))
)

(* 0x0029efd5: VPCMPEQB YMM1,YMM0,ymmword ptr [RSI + RDX*0x1] *)
(*    2748373: VPCMPEQB YMM1,YMM0,ymmword ptr [RSI + RDX*0x1] *)
| 0x29efd5 => Some (5,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RSI) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM0)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM0)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM0)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM0)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM0)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM0)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM0)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM0)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM0)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM0)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM0)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM0)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM0)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM0)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM0)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM0)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029efda: VPCMPEQB YMM2,YMM15,YMM0 *)
(*    2748378: VPCMPEQB YMM2,YMM15,YMM0 *)
| 0x29efda => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM15)) (Extract 255 248 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM15)) (Extract 247 240 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM15)) (Extract 239 232 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM15)) (Extract 231 224 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM15)) (Extract 223 216 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM15)) (Extract 215 208 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM15)) (Extract 207 200 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM15)) (Extract 199 192 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM15)) (Extract 191 184 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM15)) (Extract 183 176 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM15)) (Extract 175 168 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM15)) (Extract 167 160 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM15)) (Extract 159 152 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM15)) (Extract 151 144 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM15)) (Extract 143 136 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM15)) (Extract 135 128 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM15)) (Extract 127 120 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM15)) (Extract 119 112 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM15)) (Extract 111 104 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM15)) (Extract 103 96 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM15)) (Extract 95 88 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM15)) (Extract 87 80 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM15)) (Extract 79 72 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM15)) (Extract 71 64 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM15)) (Extract 63 56 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM15)) (Extract 55 48 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM15)) (Extract 47 40 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM15)) (Extract 39 32 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM15)) (Extract 31 24 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM15)) (Extract 23 16 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM15)) (Extract 15 8 (Var R_YMM0)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM15)) (Extract 7 0 (Var R_YMM0)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029efde: VPANDN YMM1,YMM2,YMM1 *)
(*    2748382: VPANDN YMM1,YMM2,YMM1 *)
| 0x29efde => Some (4,
	Move (V_TEMP 0x288800) (UnOp OP_NOT (Var R_YMM2)) $;
	Move (V_TEMP 0x288a00) (BinOp OP_AND (Var (V_TEMP 0x288800)) (Var R_YMM1)) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x288a00))))
)

(* 0x0029efe2: VPMOVMSKB ECX,YMM1 *)
(*    2748386: VPMOVMSKB ECX,YMM1 *)
| 0x29efe2 => Some (4,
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
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029efe6: INC ECX *)
(*    2748390: INC ECX *)
| 0x29efe6 => Some (2,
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

(* 0x0029efe8: JNZ 0x0029f012 *)
(*    2748392: JNZ 0x0029f012 *)
| 0x29efe8 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29f012 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029efea: ADD EDX,0x20 *)
(*    2748394: ADD EDX,0x20 *)
| 0x29efea => Some (3,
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

(* 0x0029efed: ADD EAX,0x20 *)
(*    2748397: ADD EAX,0x20 *)
| 0x29efed => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0x20 32)) (Extract 31 0 (Var R_RAX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0x20 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x20 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Word 0x20 32))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029eff0: JL 0x0029efd0 *)
(*    2748400: JL 0x0029efd0 *)
| 0x29eff0 => Some (2,
	Move (V_TEMP 0x25a00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Cast CAST_UNSIGNED 8 (Var R_OF)) (Cast CAST_UNSIGNED 8 (Var R_SF)))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25a00))) (
		Jmp (Word 0x29efd0 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029eff2: SUB EDX,EAX *)
(*    2748402: SUB EDX,EAX *)
| 0x29eff2 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RDX)) (Extract 31 0 (Var R_RAX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RDX)) (Extract 31 0 (Var R_RAX))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RDX)) (Extract 31 0 (Var R_RAX))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RDX)) (Extract 31 0 (Var R_RAX)))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RDX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029eff4: VMOVDQU YMM0,ymmword ptr [RDI + RDX*0x1] *)
(*    2748404: VMOVDQU YMM0,ymmword ptr [RDI + RDX*0x1] *)
| 0x29eff4 => Some (5,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RDI) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 32) $;
	Move R_YMM0 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd800))))
)

(* 0x0029eff9: VPCMPEQB YMM1,YMM0,ymmword ptr [RSI + RDX*0x1] *)
(*    2748409: VPCMPEQB YMM1,YMM0,ymmword ptr [RSI + RDX*0x1] *)
| 0x29eff9 => Some (5,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RSI) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 32) $;
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM0)) (Extract 255 248 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM0)) (Extract 247 240 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM0)) (Extract 239 232 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM0)) (Extract 231 224 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM0)) (Extract 223 216 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM0)) (Extract 215 208 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM0)) (Extract 207 200 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM0)) (Extract 199 192 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM0)) (Extract 191 184 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM0)) (Extract 183 176 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM0)) (Extract 175 168 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM0)) (Extract 167 160 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM0)) (Extract 159 152 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM0)) (Extract 151 144 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM0)) (Extract 143 136 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM0)) (Extract 135 128 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var (V_TEMP 0xd800))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var (V_TEMP 0xd800))))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029effe: VPCMPEQB YMM2,YMM15,YMM0 *)
(*    2748414: VPCMPEQB YMM2,YMM15,YMM0 *)
| 0x29effe => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM15)) (Extract 255 248 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM15)) (Extract 247 240 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM15)) (Extract 239 232 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM15)) (Extract 231 224 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM15)) (Extract 223 216 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM15)) (Extract 215 208 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM15)) (Extract 207 200 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM15)) (Extract 199 192 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM15)) (Extract 191 184 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM15)) (Extract 183 176 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM15)) (Extract 175 168 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM15)) (Extract 167 160 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM15)) (Extract 159 152 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM15)) (Extract 151 144 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM15)) (Extract 143 136 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM15)) (Extract 135 128 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM15)) (Extract 127 120 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM15)) (Extract 119 112 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM15)) (Extract 111 104 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM15)) (Extract 103 96 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM15)) (Extract 95 88 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM15)) (Extract 87 80 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM15)) (Extract 79 72 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM15)) (Extract 71 64 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM15)) (Extract 63 56 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM15)) (Extract 55 48 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM15)) (Extract 47 40 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM15)) (Extract 39 32 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM15)) (Extract 31 24 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM15)) (Extract 23 16 (Var R_YMM0)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM15)) (Extract 15 8 (Var R_YMM0)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM15)) (Extract 7 0 (Var R_YMM0)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029f002: VPANDN YMM1,YMM2,YMM1 *)
(*    2748418: VPANDN YMM1,YMM2,YMM1 *)
| 0x29f002 => Some (4,
	Move (V_TEMP 0x288800) (UnOp OP_NOT (Var R_YMM2)) $;
	Move (V_TEMP 0x288a00) (BinOp OP_AND (Var (V_TEMP 0x288800)) (Var R_YMM1)) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x288a00))))
)

(* 0x0029f006: VPMOVMSKB ECX,YMM1 *)
(*    2748422: VPMOVMSKB ECX,YMM1 *)
| 0x29f006 => Some (4,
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
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029f00a: INC ECX *)
(*    2748426: INC ECX *)
| 0x29f00a => Some (2,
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

(* 0x0029f00c: JZ 0x0029ed31 *)
(*    2748428: JZ 0x0029ed31 *)
| 0x29f00c => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0x29ed31 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029f012: TZCNT ECX,ECX *)
(*    2748434: TZCNT ECX,ECX *)
| 0x29f012 => Some (4,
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

(* 0x0029f016: ADD ECX,EDX *)
(*    2748438: ADD ECX,EDX *)
| 0x29f016 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_RCX)) (Extract 31 0 (Var R_RDX))) (Extract 31 0 (Var R_RCX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RCX)) (Extract 31 0 (Var R_RDX))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RCX)) (Extract 31 0 (Var R_RDX)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f018: MOVZX EAX,byte ptr [RDI + RCX*0x1] *)
(*    2748440: MOVZX EAX,byte ptr [RDI + RCX*0x1] *)
| 0x29f018 => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RCX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RDI) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 1) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029f01c: MOVZX ECX,byte ptr [RSI + RCX*0x1] *)
(*    2748444: MOVZX ECX,byte ptr [RSI + RCX*0x1] *)
| 0x29f01c => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RCX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RSI) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 1) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029f020: SUB EAX,ECX *)
(*    2748448: SUB EAX,ECX *)
| 0x29f020 => Some (2,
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

(* 0x0029f022: XOR EAX,R8D *)
(*    2748450: XOR EAX,R8D *)
| 0x29f022 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_XOR (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f025: SUB EAX,R8D *)
(*    2748453: SUB EAX,R8D *)
| 0x29f025 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_R8)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f028: VZEROUPPER *)
(*    2748456: VZEROUPPER *)
| 0x29f028 => Some (3,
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

(* 0x0029f02b: RET *)
(*    2748459: RET *)
| 0x29f02b => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029f030: SUB ECX,0xf80 *)
(*    2748464: SUB ECX,0xf80 *)
| 0x29f030 => Some (6,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RCX)) (Word 0xf80 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RCX)) (Word 0xf80 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RCX)) (Word 0xf80 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xf80 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RCX)) (Word 0xf80 32))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f036: JBE 0x0029ec6b *)
(*    2748470: JBE 0x0029ec6b *)
| 0x29f036 => Some (6,
	Move (V_TEMP 0x25100) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25100))) (
		Jmp (Word 0x29ec6b 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029f03c: MOV EAX,ECX *)
(*    2748476: MOV EAX,ECX *)
| 0x29f03c => Some (2,
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Extract 31 0 (Var R_RCX))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029f03e: MOV RCX,RDI *)
(*    2748478: MOV RCX,RDI *)
| 0x29f03e => Some (3,
	Move R_RCX (Var R_RDI)
)

(* 0x0029f041: MOV RDI,RSI *)
(*    2748481: MOV RDI,RSI *)
| 0x29f041 => Some (3,
	Move R_RDI (Var R_RSI)
)

(* 0x0029f044: MOV RSI,RCX *)
(*    2748484: MOV RSI,RCX *)
| 0x29f044 => Some (3,
	Move R_RSI (Var R_RCX)
)

(* 0x0029f047: MOV R8D,0xffffffff *)
(*    2748487: MOV R8D,0xffffffff *)
| 0x29f047 => Some (6,
	Move R_R8 (Word 0xffffffff 64)
)

(* 0x0029f04d: XOR EDX,EDX *)
(*    2748493: XOR EDX,EDX *)
| 0x29f04d => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (BinOp OP_XOR (Extract 31 0 (Var R_RDX)) (Extract 31 0 (Var R_RDX)))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RDX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f04f: SUB EAX,0x60 *)
(*    2748495: SUB EAX,0x60 *)
| 0x29f04f => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RAX)) (Word 0x60 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Word 0x60 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Word 0x60 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x60 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Word 0x60 32))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f052: JLE 0x0029efd0 *)
(*    2748498: JLE 0x0029efd0 *)
| 0x29f052 => Some (6,
	Move (V_TEMP 0x25d00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Cast CAST_UNSIGNED 8 (Var R_OF)) (Cast CAST_UNSIGNED 8 (Var R_SF)))) $;
	Move (V_TEMP 0x25f00) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Var (V_TEMP 0x25d00))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25f00))) (
		Jmp (Word 0x29efd0 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029f058: CMP EAX,0x10 *)
(*    2748504: CMP EAX,0x10 *)
| 0x29f058 => Some (3,
	Move (V_TEMP 0x7d100) (Extract 31 0 (Var R_RAX)) $;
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

(* 0x0029f05b: JA 0x0029f0b1 *)
(*    2748507: JA 0x0029f0b1 *)
| 0x29f05b => Some (2,
	Move (V_TEMP 0x25200) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x25400) (BinOp OP_XOR (Var (V_TEMP 0x25200)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25400))) (
		Jmp (Word 0x29f0b1 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029f05d: VMOVDQU XMM0,xmmword ptr [RDI] *)
(*    2748509: VMOVDQU XMM0,xmmword ptr [RDI] *)
| 0x29f05d => Some (4,
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var R_RDI) LittleE 16) $;
	Move R_YMM0 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd700))))
)

(* 0x0029f061: VPCMPEQB XMM1,XMM0,xmmword ptr [RSI] *)
(*    2748513: VPCMPEQB XMM1,XMM0,xmmword ptr [RSI] *)
| 0x29f061 => Some (4,
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var R_RSI) LittleE 16) $;
	Move (V_TEMP 0x1f6600) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Extract 127 0 (Var R_YMM0))) (Extract 127 120 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Extract 127 0 (Var R_YMM0))) (Extract 119 112 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Extract 127 0 (Var R_YMM0))) (Extract 111 104 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Extract 127 0 (Var R_YMM0))) (Extract 103 96 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Extract 127 0 (Var R_YMM0))) (Extract 95 88 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Extract 127 0 (Var R_YMM0))) (Extract 87 80 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Extract 127 0 (Var R_YMM0))) (Extract 79 72 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Extract 127 0 (Var R_YMM0))) (Extract 71 64 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Extract 127 0 (Var R_YMM0))) (Extract 63 56 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Extract 127 0 (Var R_YMM0))) (Extract 55 48 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Extract 127 0 (Var R_YMM0))) (Extract 47 40 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Extract 127 0 (Var R_YMM0))) (Extract 39 32 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Extract 127 0 (Var R_YMM0))) (Extract 31 24 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Extract 127 0 (Var R_YMM0))) (Extract 23 16 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Extract 127 0 (Var R_YMM0))) (Extract 15 8 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Extract 127 0 (Var R_YMM0))) (Extract 7 0 (Var (V_TEMP 0xd700))))) (Word 0xff 8))))))))))))))))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x1f6600))))
)

(* 0x0029f065: VPCMPEQB XMM2,XMM15,XMM0 *)
(*    2748517: VPCMPEQB XMM2,XMM15,XMM0 *)
| 0x29f065 => Some (4,
	Move (V_TEMP 0x1f6600) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Extract 127 0 (Var R_YMM15))) (Extract 127 120 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Extract 127 0 (Var R_YMM15))) (Extract 119 112 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Extract 127 0 (Var R_YMM15))) (Extract 111 104 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Extract 127 0 (Var R_YMM15))) (Extract 103 96 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Extract 127 0 (Var R_YMM15))) (Extract 95 88 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Extract 127 0 (Var R_YMM15))) (Extract 87 80 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Extract 127 0 (Var R_YMM15))) (Extract 79 72 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Extract 127 0 (Var R_YMM15))) (Extract 71 64 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Extract 127 0 (Var R_YMM15))) (Extract 63 56 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Extract 127 0 (Var R_YMM15))) (Extract 55 48 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Extract 127 0 (Var R_YMM15))) (Extract 47 40 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Extract 127 0 (Var R_YMM15))) (Extract 39 32 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Extract 127 0 (Var R_YMM15))) (Extract 31 24 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Extract 127 0 (Var R_YMM15))) (Extract 23 16 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Extract 127 0 (Var R_YMM15))) (Extract 15 8 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Extract 127 0 (Var R_YMM15))) (Extract 7 0 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x1f6600))))
)

(* 0x0029f069: VPANDN XMM1,XMM2,XMM1 *)
(*    2748521: VPANDN XMM1,XMM2,XMM1 *)
| 0x29f069 => Some (4,
	Move (V_TEMP 0x1f5500) (UnOp OP_NOT (Extract 127 0 (Var R_YMM2))) $;
	Move (V_TEMP 0x1f5700) (BinOp OP_AND (Var (V_TEMP 0x1f5500)) (Extract 127 0 (Var R_YMM1))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x1f5700))))
)

(* 0x0029f06d: VPMOVMSKB ECX,YMM1 *)
(*    2748525: VPMOVMSKB ECX,YMM1 *)
| 0x29f06d => Some (4,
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
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029f071: INC CX *)
(*    2748529: INC CX *)
| 0x29f071 => Some (3,
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 15 0 (Var R_RCX)) (Word 0x1 16)) (Word 15 16)) (Word 1 16)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 15 0 (Var R_RCX)) (Word 15 16)) (Word 1 16))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 15 0 (Var R_RCX)) (Word 15 16)) (Word 1 16)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 16) (Word 15 16)) (Word 1 16))) (Word 1 16))))) $;
	Move R_RCX (Concat (Extract 63 16 (Var R_RCX)) (BinOp OP_PLUS (Extract 15 0 (Var R_RCX)) (Word 0x1 16))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 15 0 (Var R_RCX)) (Word 0x0 16)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 0 (Var R_RCX)) (Word 0x0 16)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 15 0 (Var R_RCX)) (Word 0xff 16)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f074: JNZ 0x0029f012 *)
(*    2748532: JNZ 0x0029f012 *)
| 0x29f074 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29f012 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029f076: MOV EDX,0x10 *)
(*    2748534: MOV EDX,0x10 *)
| 0x29f076 => Some (5,
	Move R_RDX (Word 0x10 64)
)

(* 0x0029f07b: SUB EDX,EAX *)
(*    2748539: SUB EDX,EAX *)
| 0x29f07b => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RDX)) (Extract 31 0 (Var R_RAX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RDX)) (Extract 31 0 (Var R_RAX))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RDX)) (Extract 31 0 (Var R_RAX))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RDX)) (Extract 31 0 (Var R_RAX)))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RDX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f07d: JZ 0x0029ed31 *)
(*    2748541: JZ 0x0029ed31 *)
| 0x29f07d => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0x29ed31 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029f083: VMOVDQU XMM0,xmmword ptr [RDI + RDX*0x1] *)
(*    2748547: VMOVDQU XMM0,xmmword ptr [RDI + RDX*0x1] *)
| 0x29f083 => Some (5,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RDI) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 16) $;
	Move R_YMM0 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd700))))
)

(* 0x0029f088: VPCMPEQB XMM1,XMM0,xmmword ptr [RSI + RDX*0x1] *)
(*    2748552: VPCMPEQB XMM1,XMM0,xmmword ptr [RSI + RDX*0x1] *)
| 0x29f088 => Some (5,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RSI) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0xd700) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 16) $;
	Move (V_TEMP 0x1f6600) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Extract 127 0 (Var R_YMM0))) (Extract 127 120 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Extract 127 0 (Var R_YMM0))) (Extract 119 112 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Extract 127 0 (Var R_YMM0))) (Extract 111 104 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Extract 127 0 (Var R_YMM0))) (Extract 103 96 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Extract 127 0 (Var R_YMM0))) (Extract 95 88 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Extract 127 0 (Var R_YMM0))) (Extract 87 80 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Extract 127 0 (Var R_YMM0))) (Extract 79 72 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Extract 127 0 (Var R_YMM0))) (Extract 71 64 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Extract 127 0 (Var R_YMM0))) (Extract 63 56 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Extract 127 0 (Var R_YMM0))) (Extract 55 48 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Extract 127 0 (Var R_YMM0))) (Extract 47 40 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Extract 127 0 (Var R_YMM0))) (Extract 39 32 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Extract 127 0 (Var R_YMM0))) (Extract 31 24 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Extract 127 0 (Var R_YMM0))) (Extract 23 16 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Extract 127 0 (Var R_YMM0))) (Extract 15 8 (Var (V_TEMP 0xd700))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Extract 127 0 (Var R_YMM0))) (Extract 7 0 (Var (V_TEMP 0xd700))))) (Word 0xff 8))))))))))))))))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x1f6600))))
)

(* 0x0029f08d: VPCMPEQB XMM2,XMM15,XMM0 *)
(*    2748557: VPCMPEQB XMM2,XMM15,XMM0 *)
| 0x29f08d => Some (4,
	Move (V_TEMP 0x1f6600) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Extract 127 0 (Var R_YMM15))) (Extract 127 120 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Extract 127 0 (Var R_YMM15))) (Extract 119 112 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Extract 127 0 (Var R_YMM15))) (Extract 111 104 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Extract 127 0 (Var R_YMM15))) (Extract 103 96 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Extract 127 0 (Var R_YMM15))) (Extract 95 88 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Extract 127 0 (Var R_YMM15))) (Extract 87 80 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Extract 127 0 (Var R_YMM15))) (Extract 79 72 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Extract 127 0 (Var R_YMM15))) (Extract 71 64 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Extract 127 0 (Var R_YMM15))) (Extract 63 56 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Extract 127 0 (Var R_YMM15))) (Extract 55 48 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Extract 127 0 (Var R_YMM15))) (Extract 47 40 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Extract 127 0 (Var R_YMM15))) (Extract 39 32 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Extract 127 0 (Var R_YMM15))) (Extract 31 24 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Extract 127 0 (Var R_YMM15))) (Extract 23 16 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Extract 127 0 (Var R_YMM15))) (Extract 15 8 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Extract 127 0 (Var R_YMM15))) (Extract 7 0 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x1f6600))))
)

(* 0x0029f091: VPANDN XMM1,XMM2,XMM1 *)
(*    2748561: VPANDN XMM1,XMM2,XMM1 *)
| 0x29f091 => Some (4,
	Move (V_TEMP 0x1f5500) (UnOp OP_NOT (Extract 127 0 (Var R_YMM2))) $;
	Move (V_TEMP 0x1f5700) (BinOp OP_AND (Var (V_TEMP 0x1f5500)) (Extract 127 0 (Var R_YMM1))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x1f5700))))
)

(* 0x0029f095: VPMOVMSKB ECX,YMM1 *)
(*    2748565: VPMOVMSKB ECX,YMM1 *)
| 0x29f095 => Some (4,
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
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029f099: INC CX *)
(*    2748569: INC CX *)
| 0x29f099 => Some (3,
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 15 0 (Var R_RCX)) (Word 0x1 16)) (Word 15 16)) (Word 1 16)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 15 0 (Var R_RCX)) (Word 15 16)) (Word 1 16))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 15 0 (Var R_RCX)) (Word 15 16)) (Word 1 16)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 16) (Word 15 16)) (Word 1 16))) (Word 1 16))))) $;
	Move R_RCX (Concat (Extract 63 16 (Var R_RCX)) (BinOp OP_PLUS (Extract 15 0 (Var R_RCX)) (Word 0x1 16))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 15 0 (Var R_RCX)) (Word 0x0 16)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 0 (Var R_RCX)) (Word 0x0 16)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 15 0 (Var R_RCX)) (Word 0xff 16)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f09c: JNZ 0x0029f012 *)
(*    2748572: JNZ 0x0029f012 *)
| 0x29f09c => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29f012 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029f0a2: LEA RDI,[RDI + RDX*0x1 + -0x70] *)
(*    2748578: LEA RDI,[RDI + RDX*0x1 + -0x70] *)
| 0x29f0a2 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffff90 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move R_RDI (Var (V_TEMP 0xa100))
)

(* 0x0029f0a7: LEA RSI,[RSI + RDX*0x1 + -0x70] *)
(*    2748583: LEA RSI,[RSI + RDX*0x1 + -0x70] *)
| 0x29f0a7 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffff90 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move R_RSI (Var (V_TEMP 0xa100))
)

(* 0x0029f0ac: JMP 0x0029ed3b *)
(*    2748588: JMP 0x0029ed3b *)
| 0x29f0ac => Some (5,
	Jmp (Word 0x29ed3b 64)
)

(* 0x0029f0b1: CMP EAX,0x18 *)
(*    2748593: CMP EAX,0x18 *)
| 0x29f0b1 => Some (3,
	Move (V_TEMP 0x7d100) (Extract 31 0 (Var R_RAX)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d100)) (Word 0x18 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d100)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x18 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x18 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x18 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x7d300) (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x18 32)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d300)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f0b4: JA 0x0029f110 *)
(*    2748596: JA 0x0029f110 *)
| 0x29f0b4 => Some (2,
	Move (V_TEMP 0x25200) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x25400) (BinOp OP_XOR (Var (V_TEMP 0x25200)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25400))) (
		Jmp (Word 0x29f110 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029f0b6: VMOVQ XMM0,qword ptr [RDI] *)
(*    2748598: VMOVQ XMM0,qword ptr [RDI] *)
| 0x29f0b6 => Some (4,
	Move (V_TEMP 0xd500) (Load (Var V_MEM64) (Var R_RDI) LittleE 8) $;
	Move (V_TEMP 0x16000) (Cast CAST_UNSIGNED 128 (Var (V_TEMP 0xd500))) $;
	Move R_YMM0 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Extract 63 0 (Var (V_TEMP 0x16000)))))
)

(* 0x0029f0ba: VMOVQ XMM1,qword ptr [RSI] *)
(*    2748602: VMOVQ XMM1,qword ptr [RSI] *)
| 0x29f0ba => Some (4,
	Move (V_TEMP 0xd500) (Load (Var V_MEM64) (Var R_RSI) LittleE 8) $;
	Move (V_TEMP 0x16000) (Cast CAST_UNSIGNED 128 (Var (V_TEMP 0xd500))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Extract 63 0 (Var (V_TEMP 0x16000)))))
)

(* 0x0029f0be: VPCMPEQB XMM2,XMM15,XMM0 *)
(*    2748606: VPCMPEQB XMM2,XMM15,XMM0 *)
| 0x29f0be => Some (4,
	Move (V_TEMP 0x1f6600) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Extract 127 0 (Var R_YMM15))) (Extract 127 120 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Extract 127 0 (Var R_YMM15))) (Extract 119 112 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Extract 127 0 (Var R_YMM15))) (Extract 111 104 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Extract 127 0 (Var R_YMM15))) (Extract 103 96 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Extract 127 0 (Var R_YMM15))) (Extract 95 88 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Extract 127 0 (Var R_YMM15))) (Extract 87 80 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Extract 127 0 (Var R_YMM15))) (Extract 79 72 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Extract 127 0 (Var R_YMM15))) (Extract 71 64 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Extract 127 0 (Var R_YMM15))) (Extract 63 56 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Extract 127 0 (Var R_YMM15))) (Extract 55 48 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Extract 127 0 (Var R_YMM15))) (Extract 47 40 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Extract 127 0 (Var R_YMM15))) (Extract 39 32 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Extract 127 0 (Var R_YMM15))) (Extract 31 24 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Extract 127 0 (Var R_YMM15))) (Extract 23 16 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Extract 127 0 (Var R_YMM15))) (Extract 15 8 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Extract 127 0 (Var R_YMM15))) (Extract 7 0 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x1f6600))))
)

(* 0x0029f0c2: VPCMPEQB XMM1,XMM0,XMM1 *)
(*    2748610: VPCMPEQB XMM1,XMM0,XMM1 *)
| 0x29f0c2 => Some (4,
	Move (V_TEMP 0x1f6600) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Extract 127 0 (Var R_YMM0))) (Extract 127 120 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Extract 127 0 (Var R_YMM0))) (Extract 119 112 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Extract 127 0 (Var R_YMM0))) (Extract 111 104 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Extract 127 0 (Var R_YMM0))) (Extract 103 96 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Extract 127 0 (Var R_YMM0))) (Extract 95 88 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Extract 127 0 (Var R_YMM0))) (Extract 87 80 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Extract 127 0 (Var R_YMM0))) (Extract 79 72 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Extract 127 0 (Var R_YMM0))) (Extract 71 64 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Extract 127 0 (Var R_YMM0))) (Extract 63 56 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Extract 127 0 (Var R_YMM0))) (Extract 55 48 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Extract 127 0 (Var R_YMM0))) (Extract 47 40 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Extract 127 0 (Var R_YMM0))) (Extract 39 32 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Extract 127 0 (Var R_YMM0))) (Extract 31 24 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Extract 127 0 (Var R_YMM0))) (Extract 23 16 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Extract 127 0 (Var R_YMM0))) (Extract 15 8 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Extract 127 0 (Var R_YMM0))) (Extract 7 0 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8))))))))))))))))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x1f6600))))
)

(* 0x0029f0c6: VPANDN XMM1,XMM2,XMM1 *)
(*    2748614: VPANDN XMM1,XMM2,XMM1 *)
| 0x29f0c6 => Some (4,
	Move (V_TEMP 0x1f5500) (UnOp OP_NOT (Extract 127 0 (Var R_YMM2))) $;
	Move (V_TEMP 0x1f5700) (BinOp OP_AND (Var (V_TEMP 0x1f5500)) (Extract 127 0 (Var R_YMM1))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x1f5700))))
)

(* 0x0029f0ca: VPMOVMSKB ECX,YMM1 *)
(*    2748618: VPMOVMSKB ECX,YMM1 *)
| 0x29f0ca => Some (4,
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
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029f0ce: INC CL *)
(*    2748622: INC CL *)
| 0x29f0ce => Some (2,
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 7 0 (Var R_RCX)) (Word 0x1 8)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 7 0 (Var R_RCX)) (Word 7 8)) (Word 1 8))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 7 0 (Var R_RCX)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 8) (Word 7 8)) (Word 1 8))) (Word 1 8))))) $;
	Move R_RCX (Concat (Extract 63 8 (Var R_RCX)) (BinOp OP_PLUS (Extract 7 0 (Var R_RCX)) (Word 0x1 8))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 7 0 (Var R_RCX)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_RCX)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 7 0 (Var R_RCX)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f0d0: JNZ 0x0029f012 *)
(*    2748624: JNZ 0x0029f012 *)
| 0x29f0d0 => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29f012 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029f0d6: MOV EDX,0x18 *)
(*    2748630: MOV EDX,0x18 *)
| 0x29f0d6 => Some (5,
	Move R_RDX (Word 0x18 64)
)

(* 0x0029f0db: SUB EDX,EAX *)
(*    2748635: SUB EDX,EAX *)
| 0x29f0db => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RDX)) (Extract 31 0 (Var R_RAX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RDX)) (Extract 31 0 (Var R_RAX))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RDX)) (Extract 31 0 (Var R_RAX))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RDX)) (Extract 31 0 (Var R_RAX)))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RDX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f0dd: VMOVQ XMM0,qword ptr [RDI + RDX*0x1] *)
(*    2748637: VMOVQ XMM0,qword ptr [RDI + RDX*0x1] *)
| 0x29f0dd => Some (5,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RDI) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0xd500) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 8) $;
	Move (V_TEMP 0x16000) (Cast CAST_UNSIGNED 128 (Var (V_TEMP 0xd500))) $;
	Move R_YMM0 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Extract 63 0 (Var (V_TEMP 0x16000)))))
)

(* 0x0029f0e2: VMOVQ XMM1,qword ptr [RSI + RDX*0x1] *)
(*    2748642: VMOVQ XMM1,qword ptr [RSI + RDX*0x1] *)
| 0x29f0e2 => Some (5,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RSI) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0xd500) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 8) $;
	Move (V_TEMP 0x16000) (Cast CAST_UNSIGNED 128 (Var (V_TEMP 0xd500))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Extract 63 0 (Var (V_TEMP 0x16000)))))
)

(* 0x0029f0e7: VPCMPEQB XMM2,XMM15,XMM0 *)
(*    2748647: VPCMPEQB XMM2,XMM15,XMM0 *)
| 0x29f0e7 => Some (4,
	Move (V_TEMP 0x1f6600) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Extract 127 0 (Var R_YMM15))) (Extract 127 120 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Extract 127 0 (Var R_YMM15))) (Extract 119 112 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Extract 127 0 (Var R_YMM15))) (Extract 111 104 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Extract 127 0 (Var R_YMM15))) (Extract 103 96 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Extract 127 0 (Var R_YMM15))) (Extract 95 88 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Extract 127 0 (Var R_YMM15))) (Extract 87 80 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Extract 127 0 (Var R_YMM15))) (Extract 79 72 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Extract 127 0 (Var R_YMM15))) (Extract 71 64 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Extract 127 0 (Var R_YMM15))) (Extract 63 56 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Extract 127 0 (Var R_YMM15))) (Extract 55 48 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Extract 127 0 (Var R_YMM15))) (Extract 47 40 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Extract 127 0 (Var R_YMM15))) (Extract 39 32 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Extract 127 0 (Var R_YMM15))) (Extract 31 24 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Extract 127 0 (Var R_YMM15))) (Extract 23 16 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Extract 127 0 (Var R_YMM15))) (Extract 15 8 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Extract 127 0 (Var R_YMM15))) (Extract 7 0 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x1f6600))))
)

(* 0x0029f0eb: VPCMPEQB XMM1,XMM0,XMM1 *)
(*    2748651: VPCMPEQB XMM1,XMM0,XMM1 *)
| 0x29f0eb => Some (4,
	Move (V_TEMP 0x1f6600) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Extract 127 0 (Var R_YMM0))) (Extract 127 120 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Extract 127 0 (Var R_YMM0))) (Extract 119 112 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Extract 127 0 (Var R_YMM0))) (Extract 111 104 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Extract 127 0 (Var R_YMM0))) (Extract 103 96 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Extract 127 0 (Var R_YMM0))) (Extract 95 88 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Extract 127 0 (Var R_YMM0))) (Extract 87 80 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Extract 127 0 (Var R_YMM0))) (Extract 79 72 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Extract 127 0 (Var R_YMM0))) (Extract 71 64 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Extract 127 0 (Var R_YMM0))) (Extract 63 56 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Extract 127 0 (Var R_YMM0))) (Extract 55 48 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Extract 127 0 (Var R_YMM0))) (Extract 47 40 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Extract 127 0 (Var R_YMM0))) (Extract 39 32 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Extract 127 0 (Var R_YMM0))) (Extract 31 24 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Extract 127 0 (Var R_YMM0))) (Extract 23 16 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Extract 127 0 (Var R_YMM0))) (Extract 15 8 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Extract 127 0 (Var R_YMM0))) (Extract 7 0 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8))))))))))))))))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x1f6600))))
)

(* 0x0029f0ef: VPANDN XMM1,XMM2,XMM1 *)
(*    2748655: VPANDN XMM1,XMM2,XMM1 *)
| 0x29f0ef => Some (4,
	Move (V_TEMP 0x1f5500) (UnOp OP_NOT (Extract 127 0 (Var R_YMM2))) $;
	Move (V_TEMP 0x1f5700) (BinOp OP_AND (Var (V_TEMP 0x1f5500)) (Extract 127 0 (Var R_YMM1))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x1f5700))))
)

(* 0x0029f0f3: VPMOVMSKB ECX,YMM1 *)
(*    2748659: VPMOVMSKB ECX,YMM1 *)
| 0x29f0f3 => Some (4,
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
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029f0f7: INC CL *)
(*    2748663: INC CL *)
| 0x29f0f7 => Some (2,
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 7 0 (Var R_RCX)) (Word 0x1 8)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 7 0 (Var R_RCX)) (Word 7 8)) (Word 1 8))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 7 0 (Var R_RCX)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 8) (Word 7 8)) (Word 1 8))) (Word 1 8))))) $;
	Move R_RCX (Concat (Extract 63 8 (Var R_RCX)) (BinOp OP_PLUS (Extract 7 0 (Var R_RCX)) (Word 0x1 8))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 7 0 (Var R_RCX)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_RCX)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 7 0 (Var R_RCX)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f0f9: JNZ 0x0029f012 *)
(*    2748665: JNZ 0x0029f012 *)
| 0x29f0f9 => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29f012 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029f0ff: LEA RDI,[RDI + RDX*0x1 + -0x78] *)
(*    2748671: LEA RDI,[RDI + RDX*0x1 + -0x78] *)
| 0x29f0ff => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffff88 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move R_RDI (Var (V_TEMP 0xa100))
)

(* 0x0029f104: LEA RSI,[RSI + RDX*0x1 + -0x78] *)
(*    2748676: LEA RSI,[RSI + RDX*0x1 + -0x78] *)
| 0x29f104 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffff88 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move R_RSI (Var (V_TEMP 0xa100))
)

(* 0x0029f109: JMP 0x0029ed3b *)
(*    2748681: JMP 0x0029ed3b *)
| 0x29f109 => Some (5,
	Jmp (Word 0x29ed3b 64)
)

(* 0x0029f110: CMP EAX,0x1c *)
(*    2748688: CMP EAX,0x1c *)
| 0x29f110 => Some (3,
	Move (V_TEMP 0x7d100) (Extract 31 0 (Var R_RAX)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d100)) (Word 0x1c 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d100)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x1c 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x1c 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1c 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x7d300) (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x1c 32)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d300)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f113: JA 0x0029f170 *)
(*    2748691: JA 0x0029f170 *)
| 0x29f113 => Some (2,
	Move (V_TEMP 0x25200) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x25400) (BinOp OP_XOR (Var (V_TEMP 0x25200)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25400))) (
		Jmp (Word 0x29f170 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029f115: VMOVD XMM0,dword ptr [RDI] *)
(*    2748693: VMOVD XMM0,dword ptr [RDI] *)
| 0x29f115 => Some (4,
	Move (V_TEMP 0x23d00) (Load (Var V_MEM64) (Var R_RDI) LittleE 4) $;
	Move R_YMM0 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x23d00))))
)

(* 0x0029f119: VMOVD XMM1,dword ptr [RSI] *)
(*    2748697: VMOVD XMM1,dword ptr [RSI] *)
| 0x29f119 => Some (4,
	Move (V_TEMP 0x23d00) (Load (Var V_MEM64) (Var R_RSI) LittleE 4) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x23d00))))
)

(* 0x0029f11d: VPCMPEQB XMM2,XMM15,XMM0 *)
(*    2748701: VPCMPEQB XMM2,XMM15,XMM0 *)
| 0x29f11d => Some (4,
	Move (V_TEMP 0x1f6600) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Extract 127 0 (Var R_YMM15))) (Extract 127 120 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Extract 127 0 (Var R_YMM15))) (Extract 119 112 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Extract 127 0 (Var R_YMM15))) (Extract 111 104 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Extract 127 0 (Var R_YMM15))) (Extract 103 96 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Extract 127 0 (Var R_YMM15))) (Extract 95 88 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Extract 127 0 (Var R_YMM15))) (Extract 87 80 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Extract 127 0 (Var R_YMM15))) (Extract 79 72 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Extract 127 0 (Var R_YMM15))) (Extract 71 64 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Extract 127 0 (Var R_YMM15))) (Extract 63 56 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Extract 127 0 (Var R_YMM15))) (Extract 55 48 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Extract 127 0 (Var R_YMM15))) (Extract 47 40 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Extract 127 0 (Var R_YMM15))) (Extract 39 32 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Extract 127 0 (Var R_YMM15))) (Extract 31 24 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Extract 127 0 (Var R_YMM15))) (Extract 23 16 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Extract 127 0 (Var R_YMM15))) (Extract 15 8 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Extract 127 0 (Var R_YMM15))) (Extract 7 0 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x1f6600))))
)

(* 0x0029f121: VPCMPEQB XMM1,XMM0,XMM1 *)
(*    2748705: VPCMPEQB XMM1,XMM0,XMM1 *)
| 0x29f121 => Some (4,
	Move (V_TEMP 0x1f6600) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Extract 127 0 (Var R_YMM0))) (Extract 127 120 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Extract 127 0 (Var R_YMM0))) (Extract 119 112 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Extract 127 0 (Var R_YMM0))) (Extract 111 104 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Extract 127 0 (Var R_YMM0))) (Extract 103 96 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Extract 127 0 (Var R_YMM0))) (Extract 95 88 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Extract 127 0 (Var R_YMM0))) (Extract 87 80 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Extract 127 0 (Var R_YMM0))) (Extract 79 72 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Extract 127 0 (Var R_YMM0))) (Extract 71 64 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Extract 127 0 (Var R_YMM0))) (Extract 63 56 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Extract 127 0 (Var R_YMM0))) (Extract 55 48 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Extract 127 0 (Var R_YMM0))) (Extract 47 40 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Extract 127 0 (Var R_YMM0))) (Extract 39 32 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Extract 127 0 (Var R_YMM0))) (Extract 31 24 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Extract 127 0 (Var R_YMM0))) (Extract 23 16 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Extract 127 0 (Var R_YMM0))) (Extract 15 8 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Extract 127 0 (Var R_YMM0))) (Extract 7 0 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8))))))))))))))))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x1f6600))))
)

(* 0x0029f125: VPANDN XMM1,XMM2,XMM1 *)
(*    2748709: VPANDN XMM1,XMM2,XMM1 *)
| 0x29f125 => Some (4,
	Move (V_TEMP 0x1f5500) (UnOp OP_NOT (Extract 127 0 (Var R_YMM2))) $;
	Move (V_TEMP 0x1f5700) (BinOp OP_AND (Var (V_TEMP 0x1f5500)) (Extract 127 0 (Var R_YMM1))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x1f5700))))
)

(* 0x0029f129: VPMOVMSKB ECX,YMM1 *)
(*    2748713: VPMOVMSKB ECX,YMM1 *)
| 0x29f129 => Some (4,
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
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029f12d: SUB ECX,0xf *)
(*    2748717: SUB ECX,0xf *)
| 0x29f12d => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RCX)) (Word 0xf 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RCX)) (Word 0xf 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RCX)) (Word 0xf 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xf 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RCX)) (Word 0xf 32))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f130: JNZ 0x0029f012 *)
(*    2748720: JNZ 0x0029f012 *)
| 0x29f130 => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29f012 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029f136: MOV EDX,0x1c *)
(*    2748726: MOV EDX,0x1c *)
| 0x29f136 => Some (5,
	Move R_RDX (Word 0x1c 64)
)

(* 0x0029f13b: SUB EDX,EAX *)
(*    2748731: SUB EDX,EAX *)
| 0x29f13b => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RDX)) (Extract 31 0 (Var R_RAX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RDX)) (Extract 31 0 (Var R_RAX))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RDX)) (Extract 31 0 (Var R_RAX))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RDX)) (Extract 31 0 (Var R_RAX)))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RDX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f13d: VMOVD XMM0,dword ptr [RDI + RDX*0x1] *)
(*    2748733: VMOVD XMM0,dword ptr [RDI + RDX*0x1] *)
| 0x29f13d => Some (5,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RDI) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0x23d00) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 4) $;
	Move R_YMM0 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x23d00))))
)

(* 0x0029f142: VMOVD XMM1,dword ptr [RSI + RDX*0x1] *)
(*    2748738: VMOVD XMM1,dword ptr [RSI + RDX*0x1] *)
| 0x29f142 => Some (5,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RSI) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0x23d00) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 4) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x23d00))))
)

(* 0x0029f147: VPCMPEQB XMM2,XMM15,XMM0 *)
(*    2748743: VPCMPEQB XMM2,XMM15,XMM0 *)
| 0x29f147 => Some (4,
	Move (V_TEMP 0x1f6600) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Extract 127 0 (Var R_YMM15))) (Extract 127 120 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Extract 127 0 (Var R_YMM15))) (Extract 119 112 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Extract 127 0 (Var R_YMM15))) (Extract 111 104 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Extract 127 0 (Var R_YMM15))) (Extract 103 96 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Extract 127 0 (Var R_YMM15))) (Extract 95 88 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Extract 127 0 (Var R_YMM15))) (Extract 87 80 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Extract 127 0 (Var R_YMM15))) (Extract 79 72 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Extract 127 0 (Var R_YMM15))) (Extract 71 64 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Extract 127 0 (Var R_YMM15))) (Extract 63 56 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Extract 127 0 (Var R_YMM15))) (Extract 55 48 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Extract 127 0 (Var R_YMM15))) (Extract 47 40 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Extract 127 0 (Var R_YMM15))) (Extract 39 32 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Extract 127 0 (Var R_YMM15))) (Extract 31 24 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Extract 127 0 (Var R_YMM15))) (Extract 23 16 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Extract 127 0 (Var R_YMM15))) (Extract 15 8 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Extract 127 0 (Var R_YMM15))) (Extract 7 0 (Extract 127 0 (Var R_YMM0))))) (Word 0xff 8))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x1f6600))))
)

(* 0x0029f14b: VPCMPEQB XMM1,XMM0,XMM1 *)
(*    2748747: VPCMPEQB XMM1,XMM0,XMM1 *)
| 0x29f14b => Some (4,
	Move (V_TEMP 0x1f6600) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Extract 127 0 (Var R_YMM0))) (Extract 127 120 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Extract 127 0 (Var R_YMM0))) (Extract 119 112 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Extract 127 0 (Var R_YMM0))) (Extract 111 104 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Extract 127 0 (Var R_YMM0))) (Extract 103 96 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Extract 127 0 (Var R_YMM0))) (Extract 95 88 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Extract 127 0 (Var R_YMM0))) (Extract 87 80 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Extract 127 0 (Var R_YMM0))) (Extract 79 72 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Extract 127 0 (Var R_YMM0))) (Extract 71 64 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Extract 127 0 (Var R_YMM0))) (Extract 63 56 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Extract 127 0 (Var R_YMM0))) (Extract 55 48 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Extract 127 0 (Var R_YMM0))) (Extract 47 40 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Extract 127 0 (Var R_YMM0))) (Extract 39 32 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Extract 127 0 (Var R_YMM0))) (Extract 31 24 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Extract 127 0 (Var R_YMM0))) (Extract 23 16 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Extract 127 0 (Var R_YMM0))) (Extract 15 8 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Extract 127 0 (Var R_YMM0))) (Extract 7 0 (Extract 127 0 (Var R_YMM1))))) (Word 0xff 8))))))))))))))))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x1f6600))))
)

(* 0x0029f14f: VPANDN XMM1,XMM2,XMM1 *)
(*    2748751: VPANDN XMM1,XMM2,XMM1 *)
| 0x29f14f => Some (4,
	Move (V_TEMP 0x1f5500) (UnOp OP_NOT (Extract 127 0 (Var R_YMM2))) $;
	Move (V_TEMP 0x1f5700) (BinOp OP_AND (Var (V_TEMP 0x1f5500)) (Extract 127 0 (Var R_YMM1))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x1f5700))))
)

(* 0x0029f153: VPMOVMSKB ECX,YMM1 *)
(*    2748755: VPMOVMSKB ECX,YMM1 *)
| 0x29f153 => Some (4,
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
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Var (V_TEMP 0x351f00))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029f157: SUB ECX,0xf *)
(*    2748759: SUB ECX,0xf *)
| 0x29f157 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RCX)) (Word 0xf 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RCX)) (Word 0xf 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RCX)) (Word 0xf 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xf 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RCX)) (Word 0xf 32))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f15a: JNZ 0x0029f012 *)
(*    2748762: JNZ 0x0029f012 *)
| 0x29f15a => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29f012 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029f160: LEA RDI,[RDI + RDX*0x1 + -0x7c] *)
(*    2748768: LEA RDI,[RDI + RDX*0x1 + -0x7c] *)
| 0x29f160 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffff84 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move R_RDI (Var (V_TEMP 0xa100))
)

(* 0x0029f165: LEA RSI,[RSI + RDX*0x1 + -0x7c] *)
(*    2748773: LEA RSI,[RSI + RDX*0x1 + -0x7c] *)
| 0x29f165 => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffff84 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move R_RSI (Var (V_TEMP 0xa100))
)

(* 0x0029f16a: JMP 0x0029ed3b *)
(*    2748778: JMP 0x0029ed3b *)
| 0x29f16a => Some (5,
	Jmp (Word 0x29ed3b 64)
)

(* 0x0029f170: SUB RSI,RDI *)
(*    2748784: SUB RSI,RDI *)
| 0x29f170 => Some (3,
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

(* 0x0029f173: MOVZX EAX,byte ptr [RDI] *)
(*    2748787: MOVZX EAX,byte ptr [RDI] *)
| 0x29f173 => Some (3,
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var R_RDI) LittleE 1) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029f176: MOVZX ECX,byte ptr [RSI + RDI*0x1] *)
(*    2748790: MOVZX ECX,byte ptr [RSI + RDI*0x1] *)
| 0x29f176 => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RDI) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RSI) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 1) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0029f17a: SUB EAX,ECX *)
(*    2748794: SUB EAX,ECX *)
| 0x29f17a => Some (2,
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

(* 0x0029f17c: JNZ 0x0029f19e *)
(*    2748796: JNZ 0x0029f19e *)
| 0x29f17c => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29f19e 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029f17e: TEST ECX,ECX *)
(*    2748798: TEST ECX,ECX *)
| 0x29f17e => Some (2,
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

(* 0x0029f180: JZ 0x0029f19b *)
(*    2748800: JZ 0x0029f19b *)
| 0x29f180 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x29f19b 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029f182: INC RDI *)
(*    2748802: INC RDI *)
| 0x29f182 => Some (3,
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDI) (Word 0x1 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_PLUS (Var R_RDI) (Word 0x1 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f185: TEST EDI,0x1f *)
(*    2748805: TEST EDI,0x1f *)
| 0x29f185 => Some (6,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5300) (BinOp OP_AND (Extract 31 0 (Var R_RDI)) (Word 0x1f 32)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5300)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5300)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5300)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f18b: JNZ 0x0029f173 *)
(*    2748811: JNZ 0x0029f173 *)
| 0x29f18b => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29f173 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029f18d: LEA RSI,[RDI + RSI*0x1 + -0x80] *)
(*    2748813: LEA RSI,[RDI + RSI*0x1 + -0x80] *)
| 0x29f18d => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0xffffffffffffff80 64) (Var R_RDI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RSI) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move R_RSI (Var (V_TEMP 0xa100))
)

(* 0x0029f192: ADD RDI,-0x80 *)
(*    2748818: ADD RDI,-0x80 *)
| 0x29f192 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDI) (Word 0xffffffffffffff80 64)) (Var R_RDI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDI) (Word 0xffffffffffffff80 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xffffffffffffff80 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_PLUS (Var R_RDI) (Word 0xffffffffffffff80 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f196: JMP 0x0029ed3b *)
(*    2748822: JMP 0x0029ed3b *)
| 0x29f196 => Some (5,
	Jmp (Word 0x29ed3b 64)
)

(* 0x0029f19b: XOR EAX,EAX *)
(*    2748827: XOR EAX,EAX *)
| 0x29f19b => Some (2,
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

(* 0x0029f19d: RET *)
(*    2748829: RET *)
| 0x29f19d => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029f19e: XOR EAX,R8D *)
(*    2748830: XOR EAX,R8D *)
| 0x29f19e => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_XOR (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f1a1: SUB EAX,R8D *)
(*    2748833: SUB EAX,R8D *)
| 0x29f1a1 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_R8)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_MINUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_R8)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029f1a4: RET *)
(*    2748836: RET *)
| 0x29f1a4 => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx strcmp_avx2_amd64.
Proof. Picinae_typecheck. Qed.
