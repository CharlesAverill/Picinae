(* Automatically generated with pcode2coq
arch: amd64
file: libc.so.6
SHA256: 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
function: FUN_0029e820
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition strchr_avx2_amd64 : program := fun _ a => match a with

(* 0x0029e820: ENDBR64 *)
(*    2746400: ENDBR64 *)
| 0x29e820 => Some (4,
	Nop
)

(* 0x0029e824: VMOVD XMM0,ESI *)
(*    2746404: VMOVD XMM0,ESI *)
| 0x29e824 => Some (4,
	Move R_YMM0 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Extract 31 0 (Var R_RSI))))
)

(* 0x0029e828: MOV EAX,EDI *)
(*    2746408: MOV EAX,EDI *)
| 0x29e828 => Some (2,
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Extract 31 0 (Var R_RDI))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029e82a: AND EAX,0xfff *)
(*    2746410: AND EAX,0xfff *)
| 0x29e82a => Some (5,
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

(* 0x0029e82f: VPBROADCASTB YMM0,XMM0 *)
(*    2746415: VPBROADCASTB YMM0,XMM0 *)
| 0x29e82f => Some (5,
	Move (V_TEMP 0x348c00) (Extract 7 0 (Var R_YMM0)) $;
	Move R_YMM0 (Concat (Concat (Concat (Concat (Concat (Concat (Concat (Concat (Concat (Concat (Concat (Concat (Concat (Concat (Concat (Concat (Concat (Concat (Concat (Concat (Concat (Concat (Concat (Concat (Concat (Concat (Concat (Concat (Concat (Concat (Concat (Var (V_TEMP 0x348c00)) (Var (V_TEMP 0x348c00))) (Var (V_TEMP 0x348c00))) (Var (V_TEMP 0x348c00))) (Var (V_TEMP 0x348c00))) (Var (V_TEMP 0x348c00))) (Var (V_TEMP 0x348c00))) (Var (V_TEMP 0x348c00))) (Var (V_TEMP 0x348c00))) (Var (V_TEMP 0x348c00))) (Var (V_TEMP 0x348c00))) (Var (V_TEMP 0x348c00))) (Var (V_TEMP 0x348c00))) (Var (V_TEMP 0x348c00))) (Var (V_TEMP 0x348c00))) (Var (V_TEMP 0x348c00))) (Var (V_TEMP 0x348c00))) (Var (V_TEMP 0x348c00))) (Var (V_TEMP 0x348c00))) (Var (V_TEMP 0x348c00))) (Var (V_TEMP 0x348c00))) (Var (V_TEMP 0x348c00))) (Var (V_TEMP 0x348c00))) (Var (V_TEMP 0x348c00))) (Var (V_TEMP 0x348c00))) (Var (V_TEMP 0x348c00))) (Var (V_TEMP 0x348c00))) (Var (V_TEMP 0x348c00))) (Var (V_TEMP 0x348c00))) (Var (V_TEMP 0x348c00))) (Var (V_TEMP 0x348c00))) (Var (V_TEMP 0x348c00))) $;
	Move R_YMM0 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var R_YMM0)))
)

(* 0x0029e834: VPXOR XMM1,XMM1,XMM1 *)
(*    2746420: VPXOR XMM1,XMM1,XMM1 *)
| 0x29e834 => Some (4,
	Move (V_TEMP 0x265100) (BinOp OP_XOR (Extract 127 0 (Var R_YMM1)) (Extract 127 0 (Var R_YMM1))) $;
	Move R_YMM1 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x265100))))
)

(* 0x0029e838: CMP EAX,0xfe0 *)
(*    2746424: CMP EAX,0xfe0 *)
| 0x29e838 => Some (5,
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

(* 0x0029e83d: JA 0x0029ea20 *)
(*    2746429: JA 0x0029ea20 *)
| 0x29e83d => Some (6,
	Move (V_TEMP 0x25200) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x25400) (BinOp OP_XOR (Var (V_TEMP 0x25200)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25400))) (
		Jmp (Word 0x29ea20 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029e843: VMOVDQU YMM2,ymmword ptr [RDI] *)
(*    2746435: VMOVDQU YMM2,ymmword ptr [RDI] *)
| 0x29e843 => Some (4,
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var R_RDI) LittleE 32) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0xd800))))
)

(* 0x0029e847: VPCMPEQB YMM3,YMM0,YMM2 *)
(*    2746439: VPCMPEQB YMM3,YMM0,YMM2 *)
| 0x29e847 => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM0)) (Extract 255 248 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM0)) (Extract 247 240 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM0)) (Extract 239 232 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM0)) (Extract 231 224 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM0)) (Extract 223 216 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM0)) (Extract 215 208 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM0)) (Extract 207 200 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM0)) (Extract 199 192 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM0)) (Extract 191 184 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM0)) (Extract 183 176 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM0)) (Extract 175 168 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM0)) (Extract 167 160 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM0)) (Extract 159 152 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM0)) (Extract 151 144 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM0)) (Extract 143 136 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM0)) (Extract 135 128 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var R_YMM2)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var R_YMM2)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM3 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029e84b: VPCMPEQB YMM2,YMM1,YMM2 *)
(*    2746443: VPCMPEQB YMM2,YMM1,YMM2 *)
| 0x29e84b => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM1)) (Extract 255 248 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM1)) (Extract 247 240 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM1)) (Extract 239 232 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM1)) (Extract 231 224 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM1)) (Extract 223 216 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM1)) (Extract 215 208 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM1)) (Extract 207 200 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM1)) (Extract 199 192 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM1)) (Extract 191 184 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM1)) (Extract 183 176 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM1)) (Extract 175 168 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM1)) (Extract 167 160 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM1)) (Extract 159 152 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM1)) (Extract 151 144 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM1)) (Extract 143 136 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM1)) (Extract 135 128 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM1)) (Extract 127 120 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM1)) (Extract 119 112 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM1)) (Extract 111 104 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM1)) (Extract 103 96 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM1)) (Extract 95 88 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM1)) (Extract 87 80 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM1)) (Extract 79 72 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM1)) (Extract 71 64 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM1)) (Extract 63 56 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM1)) (Extract 55 48 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM1)) (Extract 47 40 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM1)) (Extract 39 32 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM1)) (Extract 31 24 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM1)) (Extract 23 16 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM1)) (Extract 15 8 (Var R_YMM2)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM1)) (Extract 7 0 (Var R_YMM2)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029e84f: VPOR YMM3,YMM2,YMM3 *)
(*    2746447: VPOR YMM3,YMM2,YMM3 *)
| 0x29e84f => Some (4,
	Move (V_TEMP 0x31a000) (BinOp OP_OR (Var R_YMM2) (Var R_YMM3)) $;
	Move R_YMM3 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x31a000))))
)

(* 0x0029e853: VPMOVMSKB EAX,YMM3 *)
(*    2746451: VPMOVMSKB EAX,YMM3 *)
| 0x29e853 => Some (4,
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

(* 0x0029e857: TEST EAX,EAX *)
(*    2746455: TEST EAX,EAX *)
| 0x29e857 => Some (2,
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

(* 0x0029e859: JZ 0x0029e8e0 *)
(*    2746457: JZ 0x0029e8e0 *)
| 0x29e859 => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0x29e8e0 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029e85f: TZCNT EAX,EAX *)
(*    2746463: TZCNT EAX,EAX *)
| 0x29e85f => Some (4,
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

(* 0x0029e863: CMP SIL,byte ptr [RDI + RAX*0x1] *)
(*    2746467: CMP SIL,byte ptr [RDI + RAX*0x1] *)
| 0x29e863 => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RDI) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 1) $;
	Move (V_TEMP 0x7e300) (Var (V_TEMP 0x23b00)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 7 0 (Var R_RSI)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))) (Word 7 8)) (Word 1 8))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e300)) (Word 7 8)) (Word 1 8))) (Word 1 8))))) $;
	Move (V_TEMP 0x7e500) (BinOp OP_MINUS (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e500)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e500)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e500)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029e867: JNZ 0x0029e870 *)
(*    2746471: JNZ 0x0029e870 *)
| 0x29e867 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29e870 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029e869: ADD RAX,RDI *)
(*    2746473: ADD RAX,RDI *)
| 0x29e869 => Some (3,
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

(* 0x0029e86c: VZEROUPPER *)
(*    2746476: VZEROUPPER *)
| 0x29e86c => Some (3,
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

(* 0x0029e86f: RET *)
(*    2746479: RET *)
| 0x29e86f => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029e870: XOR EAX,EAX *)
(*    2746480: XOR EAX,EAX *)
| 0x29e870 => Some (2,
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

(* 0x0029e872: VZEROUPPER *)
(*    2746482: VZEROUPPER *)
| 0x29e872 => Some (3,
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

(* 0x0029e875: RET *)
(*    2746485: RET *)
| 0x29e875 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029e880: BSF EAX,EAX *)
(*    2746496: BSF EAX,EAX *)
| 0x29e880 => Some (3,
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

(* 0x0029e883: INC RDI *)
(*    2746499: INC RDI *)
| 0x29e883 => Some (3,
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDI) (Word 0x1 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_PLUS (Var R_RDI) (Word 0x1 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029e886: CMP SIL,byte ptr [RDI + RAX*0x1] *)
(*    2746502: CMP SIL,byte ptr [RDI + RAX*0x1] *)
| 0x29e886 => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RDI) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 1) $;
	Move (V_TEMP 0x7e300) (Var (V_TEMP 0x23b00)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 7 0 (Var R_RSI)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))) (Word 7 8)) (Word 1 8))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e300)) (Word 7 8)) (Word 1 8))) (Word 1 8))))) $;
	Move (V_TEMP 0x7e500) (BinOp OP_MINUS (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e500)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e500)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e500)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029e88a: JNZ 0x0029e870 *)
(*    2746506: JNZ 0x0029e870 *)
| 0x29e88a => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29e870 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029e88c: ADD RAX,RDI *)
(*    2746508: ADD RAX,RDI *)
| 0x29e88c => Some (3,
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

(* 0x0029e88f: VZEROUPPER *)
(*    2746511: VZEROUPPER *)
| 0x29e88f => Some (3,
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

(* 0x0029e892: RET *)
(*    2746514: RET *)
| 0x29e892 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029e893: BSF EAX,EAX *)
(*    2746515: BSF EAX,EAX *)
| 0x29e893 => Some (3,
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

(* 0x0029e896: ADD RDI,0x21 *)
(*    2746518: ADD RDI,0x21 *)
| 0x29e896 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDI) (Word 0x21 64)) (Var R_RDI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDI) (Word 0x21 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x21 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_PLUS (Var R_RDI) (Word 0x21 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029e89a: CMP SIL,byte ptr [RDI + RAX*0x1] *)
(*    2746522: CMP SIL,byte ptr [RDI + RAX*0x1] *)
| 0x29e89a => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RDI) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 1) $;
	Move (V_TEMP 0x7e300) (Var (V_TEMP 0x23b00)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 7 0 (Var R_RSI)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))) (Word 7 8)) (Word 1 8))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e300)) (Word 7 8)) (Word 1 8))) (Word 1 8))))) $;
	Move (V_TEMP 0x7e500) (BinOp OP_MINUS (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e500)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e500)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e500)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029e89e: JNZ 0x0029e870 *)
(*    2746526: JNZ 0x0029e870 *)
| 0x29e89e => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29e870 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029e8a0: ADD RAX,RDI *)
(*    2746528: ADD RAX,RDI *)
| 0x29e8a0 => Some (3,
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

(* 0x0029e8a3: VZEROUPPER *)
(*    2746531: VZEROUPPER *)
| 0x29e8a3 => Some (3,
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

(* 0x0029e8a6: RET *)
(*    2746534: RET *)
| 0x29e8a6 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029e8a7: BSF EAX,EAX *)
(*    2746535: BSF EAX,EAX *)
| 0x29e8a7 => Some (3,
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

(* 0x0029e8aa: ADD RDI,0x41 *)
(*    2746538: ADD RDI,0x41 *)
| 0x29e8aa => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDI) (Word 0x41 64)) (Var R_RDI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDI) (Word 0x41 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x41 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_PLUS (Var R_RDI) (Word 0x41 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029e8ae: CMP SIL,byte ptr [RDI + RAX*0x1] *)
(*    2746542: CMP SIL,byte ptr [RDI + RAX*0x1] *)
| 0x29e8ae => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RDI) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 1) $;
	Move (V_TEMP 0x7e300) (Var (V_TEMP 0x23b00)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 7 0 (Var R_RSI)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))) (Word 7 8)) (Word 1 8))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e300)) (Word 7 8)) (Word 1 8))) (Word 1 8))))) $;
	Move (V_TEMP 0x7e500) (BinOp OP_MINUS (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e500)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e500)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e500)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029e8b2: JNZ 0x0029e870 *)
(*    2746546: JNZ 0x0029e870 *)
| 0x29e8b2 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29e870 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029e8b4: ADD RAX,RDI *)
(*    2746548: ADD RAX,RDI *)
| 0x29e8b4 => Some (3,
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

(* 0x0029e8b7: VZEROUPPER *)
(*    2746551: VZEROUPPER *)
| 0x29e8b7 => Some (3,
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

(* 0x0029e8ba: RET *)
(*    2746554: RET *)
| 0x29e8ba => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029e8c0: BSF EAX,EAX *)
(*    2746560: BSF EAX,EAX *)
| 0x29e8c0 => Some (3,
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

(* 0x0029e8c3: ADD RDI,0x61 *)
(*    2746563: ADD RDI,0x61 *)
| 0x29e8c3 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDI) (Word 0x61 64)) (Var R_RDI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDI) (Word 0x61 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x61 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_PLUS (Var R_RDI) (Word 0x61 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029e8c7: CMP SIL,byte ptr [RDI + RAX*0x1] *)
(*    2746567: CMP SIL,byte ptr [RDI + RAX*0x1] *)
| 0x29e8c7 => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RDI) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 1) $;
	Move (V_TEMP 0x7e300) (Var (V_TEMP 0x23b00)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 7 0 (Var R_RSI)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))) (Word 7 8)) (Word 1 8))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e300)) (Word 7 8)) (Word 1 8))) (Word 1 8))))) $;
	Move (V_TEMP 0x7e500) (BinOp OP_MINUS (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e500)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e500)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e500)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029e8cb: JNZ 0x0029e870 *)
(*    2746571: JNZ 0x0029e870 *)
| 0x29e8cb => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29e870 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029e8cd: ADD RAX,RDI *)
(*    2746573: ADD RAX,RDI *)
| 0x29e8cd => Some (3,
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

(* 0x0029e8d0: VZEROUPPER *)
(*    2746576: VZEROUPPER *)
| 0x29e8d0 => Some (3,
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

(* 0x0029e8d3: RET *)
(*    2746579: RET *)
| 0x29e8d3 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029e8e0: OR RDI,0x1f *)
(*    2746592: OR RDI,0x1f *)
| 0x29e8e0 => Some (4,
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

(* 0x0029e8e4: VMOVDQA YMM2,ymmword ptr [RDI + 0x1] *)
(*    2746596: VMOVDQA YMM2,ymmword ptr [RDI + 0x1] *)
| 0x29e8e4 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x1 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move R_YMM2 (Var (V_TEMP 0xd800)) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var R_YMM2)))
)

(* 0x0029e8e9: VPCMPEQB YMM3,YMM0,YMM2 *)
(*    2746601: VPCMPEQB YMM3,YMM0,YMM2 *)
| 0x29e8e9 => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM0)) (Extract 255 248 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM0)) (Extract 247 240 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM0)) (Extract 239 232 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM0)) (Extract 231 224 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM0)) (Extract 223 216 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM0)) (Extract 215 208 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM0)) (Extract 207 200 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM0)) (Extract 199 192 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM0)) (Extract 191 184 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM0)) (Extract 183 176 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM0)) (Extract 175 168 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM0)) (Extract 167 160 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM0)) (Extract 159 152 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM0)) (Extract 151 144 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM0)) (Extract 143 136 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM0)) (Extract 135 128 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var R_YMM2)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var R_YMM2)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM3 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029e8ed: VPCMPEQB YMM2,YMM1,YMM2 *)
(*    2746605: VPCMPEQB YMM2,YMM1,YMM2 *)
| 0x29e8ed => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM1)) (Extract 255 248 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM1)) (Extract 247 240 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM1)) (Extract 239 232 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM1)) (Extract 231 224 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM1)) (Extract 223 216 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM1)) (Extract 215 208 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM1)) (Extract 207 200 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM1)) (Extract 199 192 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM1)) (Extract 191 184 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM1)) (Extract 183 176 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM1)) (Extract 175 168 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM1)) (Extract 167 160 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM1)) (Extract 159 152 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM1)) (Extract 151 144 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM1)) (Extract 143 136 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM1)) (Extract 135 128 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM1)) (Extract 127 120 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM1)) (Extract 119 112 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM1)) (Extract 111 104 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM1)) (Extract 103 96 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM1)) (Extract 95 88 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM1)) (Extract 87 80 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM1)) (Extract 79 72 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM1)) (Extract 71 64 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM1)) (Extract 63 56 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM1)) (Extract 55 48 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM1)) (Extract 47 40 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM1)) (Extract 39 32 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM1)) (Extract 31 24 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM1)) (Extract 23 16 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM1)) (Extract 15 8 (Var R_YMM2)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM1)) (Extract 7 0 (Var R_YMM2)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029e8f1: VPOR YMM3,YMM2,YMM3 *)
(*    2746609: VPOR YMM3,YMM2,YMM3 *)
| 0x29e8f1 => Some (4,
	Move (V_TEMP 0x31a000) (BinOp OP_OR (Var R_YMM2) (Var R_YMM3)) $;
	Move R_YMM3 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x31a000))))
)

(* 0x0029e8f5: VPMOVMSKB EAX,YMM3 *)
(*    2746613: VPMOVMSKB EAX,YMM3 *)
| 0x29e8f5 => Some (4,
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

(* 0x0029e8f9: TEST EAX,EAX *)
(*    2746617: TEST EAX,EAX *)
| 0x29e8f9 => Some (2,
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

(* 0x0029e8fb: JNZ 0x0029e880 *)
(*    2746619: JNZ 0x0029e880 *)
| 0x29e8fb => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29e880 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029e8fd: VMOVDQA YMM2,ymmword ptr [RDI + 0x21] *)
(*    2746621: VMOVDQA YMM2,ymmword ptr [RDI + 0x21] *)
| 0x29e8fd => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x21 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move R_YMM2 (Var (V_TEMP 0xd800)) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var R_YMM2)))
)

(* 0x0029e902: VPCMPEQB YMM3,YMM0,YMM2 *)
(*    2746626: VPCMPEQB YMM3,YMM0,YMM2 *)
| 0x29e902 => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM0)) (Extract 255 248 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM0)) (Extract 247 240 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM0)) (Extract 239 232 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM0)) (Extract 231 224 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM0)) (Extract 223 216 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM0)) (Extract 215 208 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM0)) (Extract 207 200 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM0)) (Extract 199 192 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM0)) (Extract 191 184 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM0)) (Extract 183 176 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM0)) (Extract 175 168 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM0)) (Extract 167 160 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM0)) (Extract 159 152 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM0)) (Extract 151 144 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM0)) (Extract 143 136 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM0)) (Extract 135 128 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var R_YMM2)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var R_YMM2)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM3 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029e906: VPCMPEQB YMM2,YMM1,YMM2 *)
(*    2746630: VPCMPEQB YMM2,YMM1,YMM2 *)
| 0x29e906 => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM1)) (Extract 255 248 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM1)) (Extract 247 240 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM1)) (Extract 239 232 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM1)) (Extract 231 224 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM1)) (Extract 223 216 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM1)) (Extract 215 208 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM1)) (Extract 207 200 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM1)) (Extract 199 192 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM1)) (Extract 191 184 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM1)) (Extract 183 176 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM1)) (Extract 175 168 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM1)) (Extract 167 160 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM1)) (Extract 159 152 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM1)) (Extract 151 144 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM1)) (Extract 143 136 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM1)) (Extract 135 128 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM1)) (Extract 127 120 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM1)) (Extract 119 112 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM1)) (Extract 111 104 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM1)) (Extract 103 96 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM1)) (Extract 95 88 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM1)) (Extract 87 80 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM1)) (Extract 79 72 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM1)) (Extract 71 64 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM1)) (Extract 63 56 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM1)) (Extract 55 48 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM1)) (Extract 47 40 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM1)) (Extract 39 32 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM1)) (Extract 31 24 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM1)) (Extract 23 16 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM1)) (Extract 15 8 (Var R_YMM2)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM1)) (Extract 7 0 (Var R_YMM2)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029e90a: VPOR YMM3,YMM2,YMM3 *)
(*    2746634: VPOR YMM3,YMM2,YMM3 *)
| 0x29e90a => Some (4,
	Move (V_TEMP 0x31a000) (BinOp OP_OR (Var R_YMM2) (Var R_YMM3)) $;
	Move R_YMM3 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x31a000))))
)

(* 0x0029e90e: VPMOVMSKB EAX,YMM3 *)
(*    2746638: VPMOVMSKB EAX,YMM3 *)
| 0x29e90e => Some (4,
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

(* 0x0029e912: TEST EAX,EAX *)
(*    2746642: TEST EAX,EAX *)
| 0x29e912 => Some (2,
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

(* 0x0029e914: JNZ 0x0029e893 *)
(*    2746644: JNZ 0x0029e893 *)
| 0x29e914 => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29e893 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029e91a: VMOVDQA YMM2,ymmword ptr [RDI + 0x41] *)
(*    2746650: VMOVDQA YMM2,ymmword ptr [RDI + 0x41] *)
| 0x29e91a => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x41 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move R_YMM2 (Var (V_TEMP 0xd800)) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var R_YMM2)))
)

(* 0x0029e91f: VPCMPEQB YMM3,YMM0,YMM2 *)
(*    2746655: VPCMPEQB YMM3,YMM0,YMM2 *)
| 0x29e91f => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM0)) (Extract 255 248 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM0)) (Extract 247 240 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM0)) (Extract 239 232 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM0)) (Extract 231 224 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM0)) (Extract 223 216 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM0)) (Extract 215 208 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM0)) (Extract 207 200 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM0)) (Extract 199 192 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM0)) (Extract 191 184 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM0)) (Extract 183 176 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM0)) (Extract 175 168 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM0)) (Extract 167 160 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM0)) (Extract 159 152 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM0)) (Extract 151 144 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM0)) (Extract 143 136 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM0)) (Extract 135 128 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var R_YMM2)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var R_YMM2)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM3 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029e923: VPCMPEQB YMM2,YMM1,YMM2 *)
(*    2746659: VPCMPEQB YMM2,YMM1,YMM2 *)
| 0x29e923 => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM1)) (Extract 255 248 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM1)) (Extract 247 240 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM1)) (Extract 239 232 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM1)) (Extract 231 224 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM1)) (Extract 223 216 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM1)) (Extract 215 208 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM1)) (Extract 207 200 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM1)) (Extract 199 192 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM1)) (Extract 191 184 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM1)) (Extract 183 176 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM1)) (Extract 175 168 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM1)) (Extract 167 160 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM1)) (Extract 159 152 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM1)) (Extract 151 144 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM1)) (Extract 143 136 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM1)) (Extract 135 128 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM1)) (Extract 127 120 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM1)) (Extract 119 112 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM1)) (Extract 111 104 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM1)) (Extract 103 96 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM1)) (Extract 95 88 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM1)) (Extract 87 80 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM1)) (Extract 79 72 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM1)) (Extract 71 64 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM1)) (Extract 63 56 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM1)) (Extract 55 48 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM1)) (Extract 47 40 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM1)) (Extract 39 32 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM1)) (Extract 31 24 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM1)) (Extract 23 16 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM1)) (Extract 15 8 (Var R_YMM2)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM1)) (Extract 7 0 (Var R_YMM2)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029e927: VPOR YMM3,YMM2,YMM3 *)
(*    2746663: VPOR YMM3,YMM2,YMM3 *)
| 0x29e927 => Some (4,
	Move (V_TEMP 0x31a000) (BinOp OP_OR (Var R_YMM2) (Var R_YMM3)) $;
	Move R_YMM3 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x31a000))))
)

(* 0x0029e92b: VPMOVMSKB EAX,YMM3 *)
(*    2746667: VPMOVMSKB EAX,YMM3 *)
| 0x29e92b => Some (4,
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

(* 0x0029e92f: TEST EAX,EAX *)
(*    2746671: TEST EAX,EAX *)
| 0x29e92f => Some (2,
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

(* 0x0029e931: JNZ 0x0029e8a7 *)
(*    2746673: JNZ 0x0029e8a7 *)
| 0x29e931 => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29e8a7 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029e937: VMOVDQA YMM2,ymmword ptr [RDI + 0x61] *)
(*    2746679: VMOVDQA YMM2,ymmword ptr [RDI + 0x61] *)
| 0x29e937 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x61 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move R_YMM2 (Var (V_TEMP 0xd800)) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var R_YMM2)))
)

(* 0x0029e93c: VPCMPEQB YMM3,YMM0,YMM2 *)
(*    2746684: VPCMPEQB YMM3,YMM0,YMM2 *)
| 0x29e93c => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM0)) (Extract 255 248 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM0)) (Extract 247 240 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM0)) (Extract 239 232 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM0)) (Extract 231 224 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM0)) (Extract 223 216 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM0)) (Extract 215 208 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM0)) (Extract 207 200 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM0)) (Extract 199 192 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM0)) (Extract 191 184 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM0)) (Extract 183 176 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM0)) (Extract 175 168 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM0)) (Extract 167 160 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM0)) (Extract 159 152 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM0)) (Extract 151 144 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM0)) (Extract 143 136 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM0)) (Extract 135 128 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var R_YMM2)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var R_YMM2)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM3 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029e940: VPCMPEQB YMM2,YMM1,YMM2 *)
(*    2746688: VPCMPEQB YMM2,YMM1,YMM2 *)
| 0x29e940 => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM1)) (Extract 255 248 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM1)) (Extract 247 240 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM1)) (Extract 239 232 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM1)) (Extract 231 224 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM1)) (Extract 223 216 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM1)) (Extract 215 208 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM1)) (Extract 207 200 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM1)) (Extract 199 192 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM1)) (Extract 191 184 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM1)) (Extract 183 176 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM1)) (Extract 175 168 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM1)) (Extract 167 160 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM1)) (Extract 159 152 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM1)) (Extract 151 144 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM1)) (Extract 143 136 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM1)) (Extract 135 128 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM1)) (Extract 127 120 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM1)) (Extract 119 112 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM1)) (Extract 111 104 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM1)) (Extract 103 96 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM1)) (Extract 95 88 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM1)) (Extract 87 80 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM1)) (Extract 79 72 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM1)) (Extract 71 64 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM1)) (Extract 63 56 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM1)) (Extract 55 48 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM1)) (Extract 47 40 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM1)) (Extract 39 32 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM1)) (Extract 31 24 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM1)) (Extract 23 16 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM1)) (Extract 15 8 (Var R_YMM2)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM1)) (Extract 7 0 (Var R_YMM2)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029e944: VPOR YMM3,YMM2,YMM3 *)
(*    2746692: VPOR YMM3,YMM2,YMM3 *)
| 0x29e944 => Some (4,
	Move (V_TEMP 0x31a000) (BinOp OP_OR (Var R_YMM2) (Var R_YMM3)) $;
	Move R_YMM3 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x31a000))))
)

(* 0x0029e948: VPMOVMSKB EAX,YMM3 *)
(*    2746696: VPMOVMSKB EAX,YMM3 *)
| 0x29e948 => Some (4,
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

(* 0x0029e94c: TEST EAX,EAX *)
(*    2746700: TEST EAX,EAX *)
| 0x29e94c => Some (2,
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

(* 0x0029e94e: JNZ 0x0029e8c0 *)
(*    2746702: JNZ 0x0029e8c0 *)
| 0x29e94e => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29e8c0 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029e954: INC RDI *)
(*    2746708: INC RDI *)
| 0x29e954 => Some (3,
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDI) (Word 0x1 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_PLUS (Var R_RDI) (Word 0x1 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029e957: OR RDI,0x7f *)
(*    2746711: OR RDI,0x7f *)
| 0x29e957 => Some (4,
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

(* 0x0029e95b: NOP dword ptr [RAX + RAX*0x1] *)
(*    2746715: NOP dword ptr [RAX + RAX*0x1] *)
| 0x29e95b => Some (5,
	Move (V_TEMP 0xa200) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa400) (BinOp OP_PLUS (Var R_RAX) (Var (V_TEMP 0xa200)))
)

(* 0x0029e960: VMOVDQA YMM6,ymmword ptr [RDI + 0x1] *)
(*    2746720: VMOVDQA YMM6,ymmword ptr [RDI + 0x1] *)
| 0x29e960 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x1 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move R_YMM6 (Var (V_TEMP 0xd800)) $;
	Move R_YMM6 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var R_YMM6)))
)

(* 0x0029e965: VMOVDQA YMM7,ymmword ptr [RDI + 0x21] *)
(*    2746725: VMOVDQA YMM7,ymmword ptr [RDI + 0x21] *)
| 0x29e965 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x21 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move R_YMM7 (Var (V_TEMP 0xd800)) $;
	Move R_YMM7 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var R_YMM7)))
)

(* 0x0029e96a: VPXOR YMM2,YMM0,YMM6 *)
(*    2746730: VPXOR YMM2,YMM0,YMM6 *)
| 0x29e96a => Some (4,
	Move (V_TEMP 0x347d00) (BinOp OP_XOR (Var R_YMM0) (Var R_YMM6)) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x347d00))))
)

(* 0x0029e96e: VPXOR YMM3,YMM0,YMM7 *)
(*    2746734: VPXOR YMM3,YMM0,YMM7 *)
| 0x29e96e => Some (4,
	Move (V_TEMP 0x347d00) (BinOp OP_XOR (Var R_YMM0) (Var R_YMM7)) $;
	Move R_YMM3 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x347d00))))
)

(* 0x0029e972: VPMINUB YMM2,YMM6,YMM2 *)
(*    2746738: VPMINUB YMM2,YMM6,YMM2 *)
| 0x29e972 => Some (4,
	Move (V_TEMP 0x306c00) (Concat (Ite (BinOp OP_LT (Extract 255 248 (Var R_YMM6)) (Extract 255 248 (Var R_YMM2))) (Extract 255 248 (Var R_YMM6)) (Extract 255 248 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 247 240 (Var R_YMM6)) (Extract 247 240 (Var R_YMM2))) (Extract 247 240 (Var R_YMM6)) (Extract 247 240 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 239 232 (Var R_YMM6)) (Extract 239 232 (Var R_YMM2))) (Extract 239 232 (Var R_YMM6)) (Extract 239 232 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 231 224 (Var R_YMM6)) (Extract 231 224 (Var R_YMM2))) (Extract 231 224 (Var R_YMM6)) (Extract 231 224 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 223 216 (Var R_YMM6)) (Extract 223 216 (Var R_YMM2))) (Extract 223 216 (Var R_YMM6)) (Extract 223 216 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 215 208 (Var R_YMM6)) (Extract 215 208 (Var R_YMM2))) (Extract 215 208 (Var R_YMM6)) (Extract 215 208 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 207 200 (Var R_YMM6)) (Extract 207 200 (Var R_YMM2))) (Extract 207 200 (Var R_YMM6)) (Extract 207 200 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 199 192 (Var R_YMM6)) (Extract 199 192 (Var R_YMM2))) (Extract 199 192 (Var R_YMM6)) (Extract 199 192 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 191 184 (Var R_YMM6)) (Extract 191 184 (Var R_YMM2))) (Extract 191 184 (Var R_YMM6)) (Extract 191 184 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 183 176 (Var R_YMM6)) (Extract 183 176 (Var R_YMM2))) (Extract 183 176 (Var R_YMM6)) (Extract 183 176 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 175 168 (Var R_YMM6)) (Extract 175 168 (Var R_YMM2))) (Extract 175 168 (Var R_YMM6)) (Extract 175 168 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 167 160 (Var R_YMM6)) (Extract 167 160 (Var R_YMM2))) (Extract 167 160 (Var R_YMM6)) (Extract 167 160 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 159 152 (Var R_YMM6)) (Extract 159 152 (Var R_YMM2))) (Extract 159 152 (Var R_YMM6)) (Extract 159 152 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 151 144 (Var R_YMM6)) (Extract 151 144 (Var R_YMM2))) (Extract 151 144 (Var R_YMM6)) (Extract 151 144 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 143 136 (Var R_YMM6)) (Extract 143 136 (Var R_YMM2))) (Extract 143 136 (Var R_YMM6)) (Extract 143 136 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 135 128 (Var R_YMM6)) (Extract 135 128 (Var R_YMM2))) (Extract 135 128 (Var R_YMM6)) (Extract 135 128 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 127 120 (Var R_YMM6)) (Extract 127 120 (Var R_YMM2))) (Extract 127 120 (Var R_YMM6)) (Extract 127 120 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 119 112 (Var R_YMM6)) (Extract 119 112 (Var R_YMM2))) (Extract 119 112 (Var R_YMM6)) (Extract 119 112 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 111 104 (Var R_YMM6)) (Extract 111 104 (Var R_YMM2))) (Extract 111 104 (Var R_YMM6)) (Extract 111 104 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 103 96 (Var R_YMM6)) (Extract 103 96 (Var R_YMM2))) (Extract 103 96 (Var R_YMM6)) (Extract 103 96 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 95 88 (Var R_YMM6)) (Extract 95 88 (Var R_YMM2))) (Extract 95 88 (Var R_YMM6)) (Extract 95 88 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 87 80 (Var R_YMM6)) (Extract 87 80 (Var R_YMM2))) (Extract 87 80 (Var R_YMM6)) (Extract 87 80 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 79 72 (Var R_YMM6)) (Extract 79 72 (Var R_YMM2))) (Extract 79 72 (Var R_YMM6)) (Extract 79 72 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 71 64 (Var R_YMM6)) (Extract 71 64 (Var R_YMM2))) (Extract 71 64 (Var R_YMM6)) (Extract 71 64 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 63 56 (Var R_YMM6)) (Extract 63 56 (Var R_YMM2))) (Extract 63 56 (Var R_YMM6)) (Extract 63 56 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 55 48 (Var R_YMM6)) (Extract 55 48 (Var R_YMM2))) (Extract 55 48 (Var R_YMM6)) (Extract 55 48 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 47 40 (Var R_YMM6)) (Extract 47 40 (Var R_YMM2))) (Extract 47 40 (Var R_YMM6)) (Extract 47 40 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 39 32 (Var R_YMM6)) (Extract 39 32 (Var R_YMM2))) (Extract 39 32 (Var R_YMM6)) (Extract 39 32 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 31 24 (Var R_YMM6)) (Extract 31 24 (Var R_YMM2))) (Extract 31 24 (Var R_YMM6)) (Extract 31 24 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 23 16 (Var R_YMM6)) (Extract 23 16 (Var R_YMM2))) (Extract 23 16 (Var R_YMM6)) (Extract 23 16 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 15 8 (Var R_YMM6)) (Extract 15 8 (Var R_YMM2))) (Extract 15 8 (Var R_YMM6)) (Extract 15 8 (Var R_YMM2))) (Ite (BinOp OP_LT (Extract 7 0 (Var R_YMM6)) (Extract 7 0 (Var R_YMM2))) (Extract 7 0 (Var R_YMM6)) (Extract 7 0 (Var R_YMM2)))))))))))))))))))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x306c00))))
)

(* 0x0029e976: VPMINUB YMM3,YMM7,YMM3 *)
(*    2746742: VPMINUB YMM3,YMM7,YMM3 *)
| 0x29e976 => Some (4,
	Move (V_TEMP 0x306c00) (Concat (Ite (BinOp OP_LT (Extract 255 248 (Var R_YMM7)) (Extract 255 248 (Var R_YMM3))) (Extract 255 248 (Var R_YMM7)) (Extract 255 248 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 247 240 (Var R_YMM7)) (Extract 247 240 (Var R_YMM3))) (Extract 247 240 (Var R_YMM7)) (Extract 247 240 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 239 232 (Var R_YMM7)) (Extract 239 232 (Var R_YMM3))) (Extract 239 232 (Var R_YMM7)) (Extract 239 232 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 231 224 (Var R_YMM7)) (Extract 231 224 (Var R_YMM3))) (Extract 231 224 (Var R_YMM7)) (Extract 231 224 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 223 216 (Var R_YMM7)) (Extract 223 216 (Var R_YMM3))) (Extract 223 216 (Var R_YMM7)) (Extract 223 216 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 215 208 (Var R_YMM7)) (Extract 215 208 (Var R_YMM3))) (Extract 215 208 (Var R_YMM7)) (Extract 215 208 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 207 200 (Var R_YMM7)) (Extract 207 200 (Var R_YMM3))) (Extract 207 200 (Var R_YMM7)) (Extract 207 200 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 199 192 (Var R_YMM7)) (Extract 199 192 (Var R_YMM3))) (Extract 199 192 (Var R_YMM7)) (Extract 199 192 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 191 184 (Var R_YMM7)) (Extract 191 184 (Var R_YMM3))) (Extract 191 184 (Var R_YMM7)) (Extract 191 184 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 183 176 (Var R_YMM7)) (Extract 183 176 (Var R_YMM3))) (Extract 183 176 (Var R_YMM7)) (Extract 183 176 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 175 168 (Var R_YMM7)) (Extract 175 168 (Var R_YMM3))) (Extract 175 168 (Var R_YMM7)) (Extract 175 168 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 167 160 (Var R_YMM7)) (Extract 167 160 (Var R_YMM3))) (Extract 167 160 (Var R_YMM7)) (Extract 167 160 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 159 152 (Var R_YMM7)) (Extract 159 152 (Var R_YMM3))) (Extract 159 152 (Var R_YMM7)) (Extract 159 152 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 151 144 (Var R_YMM7)) (Extract 151 144 (Var R_YMM3))) (Extract 151 144 (Var R_YMM7)) (Extract 151 144 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 143 136 (Var R_YMM7)) (Extract 143 136 (Var R_YMM3))) (Extract 143 136 (Var R_YMM7)) (Extract 143 136 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 135 128 (Var R_YMM7)) (Extract 135 128 (Var R_YMM3))) (Extract 135 128 (Var R_YMM7)) (Extract 135 128 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 127 120 (Var R_YMM7)) (Extract 127 120 (Var R_YMM3))) (Extract 127 120 (Var R_YMM7)) (Extract 127 120 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 119 112 (Var R_YMM7)) (Extract 119 112 (Var R_YMM3))) (Extract 119 112 (Var R_YMM7)) (Extract 119 112 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 111 104 (Var R_YMM7)) (Extract 111 104 (Var R_YMM3))) (Extract 111 104 (Var R_YMM7)) (Extract 111 104 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 103 96 (Var R_YMM7)) (Extract 103 96 (Var R_YMM3))) (Extract 103 96 (Var R_YMM7)) (Extract 103 96 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 95 88 (Var R_YMM7)) (Extract 95 88 (Var R_YMM3))) (Extract 95 88 (Var R_YMM7)) (Extract 95 88 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 87 80 (Var R_YMM7)) (Extract 87 80 (Var R_YMM3))) (Extract 87 80 (Var R_YMM7)) (Extract 87 80 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 79 72 (Var R_YMM7)) (Extract 79 72 (Var R_YMM3))) (Extract 79 72 (Var R_YMM7)) (Extract 79 72 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 71 64 (Var R_YMM7)) (Extract 71 64 (Var R_YMM3))) (Extract 71 64 (Var R_YMM7)) (Extract 71 64 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 63 56 (Var R_YMM7)) (Extract 63 56 (Var R_YMM3))) (Extract 63 56 (Var R_YMM7)) (Extract 63 56 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 55 48 (Var R_YMM7)) (Extract 55 48 (Var R_YMM3))) (Extract 55 48 (Var R_YMM7)) (Extract 55 48 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 47 40 (Var R_YMM7)) (Extract 47 40 (Var R_YMM3))) (Extract 47 40 (Var R_YMM7)) (Extract 47 40 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 39 32 (Var R_YMM7)) (Extract 39 32 (Var R_YMM3))) (Extract 39 32 (Var R_YMM7)) (Extract 39 32 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 31 24 (Var R_YMM7)) (Extract 31 24 (Var R_YMM3))) (Extract 31 24 (Var R_YMM7)) (Extract 31 24 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 23 16 (Var R_YMM7)) (Extract 23 16 (Var R_YMM3))) (Extract 23 16 (Var R_YMM7)) (Extract 23 16 (Var R_YMM3))) (Concat (Ite (BinOp OP_LT (Extract 15 8 (Var R_YMM7)) (Extract 15 8 (Var R_YMM3))) (Extract 15 8 (Var R_YMM7)) (Extract 15 8 (Var R_YMM3))) (Ite (BinOp OP_LT (Extract 7 0 (Var R_YMM7)) (Extract 7 0 (Var R_YMM3))) (Extract 7 0 (Var R_YMM7)) (Extract 7 0 (Var R_YMM3)))))))))))))))))))))))))))))))))) $;
	Move R_YMM3 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x306c00))))
)

(* 0x0029e97a: VMOVDQA YMM6,ymmword ptr [RDI + 0x41] *)
(*    2746746: VMOVDQA YMM6,ymmword ptr [RDI + 0x41] *)
| 0x29e97a => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x41 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move R_YMM6 (Var (V_TEMP 0xd800)) $;
	Move R_YMM6 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var R_YMM6)))
)

(* 0x0029e97f: VMOVDQA YMM7,ymmword ptr [RDI + 0x61] *)
(*    2746751: VMOVDQA YMM7,ymmword ptr [RDI + 0x61] *)
| 0x29e97f => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x61 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move R_YMM7 (Var (V_TEMP 0xd800)) $;
	Move R_YMM7 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var R_YMM7)))
)

(* 0x0029e984: VPXOR YMM4,YMM0,YMM6 *)
(*    2746756: VPXOR YMM4,YMM0,YMM6 *)
| 0x29e984 => Some (4,
	Move (V_TEMP 0x347d00) (BinOp OP_XOR (Var R_YMM0) (Var R_YMM6)) $;
	Move R_YMM4 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x347d00))))
)

(* 0x0029e988: VPXOR YMM5,YMM0,YMM7 *)
(*    2746760: VPXOR YMM5,YMM0,YMM7 *)
| 0x29e988 => Some (4,
	Move (V_TEMP 0x347d00) (BinOp OP_XOR (Var R_YMM0) (Var R_YMM7)) $;
	Move R_YMM5 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x347d00))))
)

(* 0x0029e98c: VPMINUB YMM4,YMM6,YMM4 *)
(*    2746764: VPMINUB YMM4,YMM6,YMM4 *)
| 0x29e98c => Some (4,
	Move (V_TEMP 0x306c00) (Concat (Ite (BinOp OP_LT (Extract 255 248 (Var R_YMM6)) (Extract 255 248 (Var R_YMM4))) (Extract 255 248 (Var R_YMM6)) (Extract 255 248 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 247 240 (Var R_YMM6)) (Extract 247 240 (Var R_YMM4))) (Extract 247 240 (Var R_YMM6)) (Extract 247 240 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 239 232 (Var R_YMM6)) (Extract 239 232 (Var R_YMM4))) (Extract 239 232 (Var R_YMM6)) (Extract 239 232 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 231 224 (Var R_YMM6)) (Extract 231 224 (Var R_YMM4))) (Extract 231 224 (Var R_YMM6)) (Extract 231 224 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 223 216 (Var R_YMM6)) (Extract 223 216 (Var R_YMM4))) (Extract 223 216 (Var R_YMM6)) (Extract 223 216 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 215 208 (Var R_YMM6)) (Extract 215 208 (Var R_YMM4))) (Extract 215 208 (Var R_YMM6)) (Extract 215 208 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 207 200 (Var R_YMM6)) (Extract 207 200 (Var R_YMM4))) (Extract 207 200 (Var R_YMM6)) (Extract 207 200 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 199 192 (Var R_YMM6)) (Extract 199 192 (Var R_YMM4))) (Extract 199 192 (Var R_YMM6)) (Extract 199 192 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 191 184 (Var R_YMM6)) (Extract 191 184 (Var R_YMM4))) (Extract 191 184 (Var R_YMM6)) (Extract 191 184 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 183 176 (Var R_YMM6)) (Extract 183 176 (Var R_YMM4))) (Extract 183 176 (Var R_YMM6)) (Extract 183 176 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 175 168 (Var R_YMM6)) (Extract 175 168 (Var R_YMM4))) (Extract 175 168 (Var R_YMM6)) (Extract 175 168 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 167 160 (Var R_YMM6)) (Extract 167 160 (Var R_YMM4))) (Extract 167 160 (Var R_YMM6)) (Extract 167 160 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 159 152 (Var R_YMM6)) (Extract 159 152 (Var R_YMM4))) (Extract 159 152 (Var R_YMM6)) (Extract 159 152 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 151 144 (Var R_YMM6)) (Extract 151 144 (Var R_YMM4))) (Extract 151 144 (Var R_YMM6)) (Extract 151 144 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 143 136 (Var R_YMM6)) (Extract 143 136 (Var R_YMM4))) (Extract 143 136 (Var R_YMM6)) (Extract 143 136 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 135 128 (Var R_YMM6)) (Extract 135 128 (Var R_YMM4))) (Extract 135 128 (Var R_YMM6)) (Extract 135 128 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 127 120 (Var R_YMM6)) (Extract 127 120 (Var R_YMM4))) (Extract 127 120 (Var R_YMM6)) (Extract 127 120 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 119 112 (Var R_YMM6)) (Extract 119 112 (Var R_YMM4))) (Extract 119 112 (Var R_YMM6)) (Extract 119 112 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 111 104 (Var R_YMM6)) (Extract 111 104 (Var R_YMM4))) (Extract 111 104 (Var R_YMM6)) (Extract 111 104 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 103 96 (Var R_YMM6)) (Extract 103 96 (Var R_YMM4))) (Extract 103 96 (Var R_YMM6)) (Extract 103 96 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 95 88 (Var R_YMM6)) (Extract 95 88 (Var R_YMM4))) (Extract 95 88 (Var R_YMM6)) (Extract 95 88 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 87 80 (Var R_YMM6)) (Extract 87 80 (Var R_YMM4))) (Extract 87 80 (Var R_YMM6)) (Extract 87 80 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 79 72 (Var R_YMM6)) (Extract 79 72 (Var R_YMM4))) (Extract 79 72 (Var R_YMM6)) (Extract 79 72 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 71 64 (Var R_YMM6)) (Extract 71 64 (Var R_YMM4))) (Extract 71 64 (Var R_YMM6)) (Extract 71 64 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 63 56 (Var R_YMM6)) (Extract 63 56 (Var R_YMM4))) (Extract 63 56 (Var R_YMM6)) (Extract 63 56 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 55 48 (Var R_YMM6)) (Extract 55 48 (Var R_YMM4))) (Extract 55 48 (Var R_YMM6)) (Extract 55 48 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 47 40 (Var R_YMM6)) (Extract 47 40 (Var R_YMM4))) (Extract 47 40 (Var R_YMM6)) (Extract 47 40 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 39 32 (Var R_YMM6)) (Extract 39 32 (Var R_YMM4))) (Extract 39 32 (Var R_YMM6)) (Extract 39 32 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 31 24 (Var R_YMM6)) (Extract 31 24 (Var R_YMM4))) (Extract 31 24 (Var R_YMM6)) (Extract 31 24 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 23 16 (Var R_YMM6)) (Extract 23 16 (Var R_YMM4))) (Extract 23 16 (Var R_YMM6)) (Extract 23 16 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 15 8 (Var R_YMM6)) (Extract 15 8 (Var R_YMM4))) (Extract 15 8 (Var R_YMM6)) (Extract 15 8 (Var R_YMM4))) (Ite (BinOp OP_LT (Extract 7 0 (Var R_YMM6)) (Extract 7 0 (Var R_YMM4))) (Extract 7 0 (Var R_YMM6)) (Extract 7 0 (Var R_YMM4)))))))))))))))))))))))))))))))))) $;
	Move R_YMM4 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x306c00))))
)

(* 0x0029e990: VPMINUB YMM5,YMM7,YMM5 *)
(*    2746768: VPMINUB YMM5,YMM7,YMM5 *)
| 0x29e990 => Some (4,
	Move (V_TEMP 0x306c00) (Concat (Ite (BinOp OP_LT (Extract 255 248 (Var R_YMM7)) (Extract 255 248 (Var R_YMM5))) (Extract 255 248 (Var R_YMM7)) (Extract 255 248 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 247 240 (Var R_YMM7)) (Extract 247 240 (Var R_YMM5))) (Extract 247 240 (Var R_YMM7)) (Extract 247 240 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 239 232 (Var R_YMM7)) (Extract 239 232 (Var R_YMM5))) (Extract 239 232 (Var R_YMM7)) (Extract 239 232 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 231 224 (Var R_YMM7)) (Extract 231 224 (Var R_YMM5))) (Extract 231 224 (Var R_YMM7)) (Extract 231 224 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 223 216 (Var R_YMM7)) (Extract 223 216 (Var R_YMM5))) (Extract 223 216 (Var R_YMM7)) (Extract 223 216 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 215 208 (Var R_YMM7)) (Extract 215 208 (Var R_YMM5))) (Extract 215 208 (Var R_YMM7)) (Extract 215 208 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 207 200 (Var R_YMM7)) (Extract 207 200 (Var R_YMM5))) (Extract 207 200 (Var R_YMM7)) (Extract 207 200 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 199 192 (Var R_YMM7)) (Extract 199 192 (Var R_YMM5))) (Extract 199 192 (Var R_YMM7)) (Extract 199 192 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 191 184 (Var R_YMM7)) (Extract 191 184 (Var R_YMM5))) (Extract 191 184 (Var R_YMM7)) (Extract 191 184 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 183 176 (Var R_YMM7)) (Extract 183 176 (Var R_YMM5))) (Extract 183 176 (Var R_YMM7)) (Extract 183 176 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 175 168 (Var R_YMM7)) (Extract 175 168 (Var R_YMM5))) (Extract 175 168 (Var R_YMM7)) (Extract 175 168 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 167 160 (Var R_YMM7)) (Extract 167 160 (Var R_YMM5))) (Extract 167 160 (Var R_YMM7)) (Extract 167 160 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 159 152 (Var R_YMM7)) (Extract 159 152 (Var R_YMM5))) (Extract 159 152 (Var R_YMM7)) (Extract 159 152 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 151 144 (Var R_YMM7)) (Extract 151 144 (Var R_YMM5))) (Extract 151 144 (Var R_YMM7)) (Extract 151 144 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 143 136 (Var R_YMM7)) (Extract 143 136 (Var R_YMM5))) (Extract 143 136 (Var R_YMM7)) (Extract 143 136 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 135 128 (Var R_YMM7)) (Extract 135 128 (Var R_YMM5))) (Extract 135 128 (Var R_YMM7)) (Extract 135 128 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 127 120 (Var R_YMM7)) (Extract 127 120 (Var R_YMM5))) (Extract 127 120 (Var R_YMM7)) (Extract 127 120 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 119 112 (Var R_YMM7)) (Extract 119 112 (Var R_YMM5))) (Extract 119 112 (Var R_YMM7)) (Extract 119 112 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 111 104 (Var R_YMM7)) (Extract 111 104 (Var R_YMM5))) (Extract 111 104 (Var R_YMM7)) (Extract 111 104 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 103 96 (Var R_YMM7)) (Extract 103 96 (Var R_YMM5))) (Extract 103 96 (Var R_YMM7)) (Extract 103 96 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 95 88 (Var R_YMM7)) (Extract 95 88 (Var R_YMM5))) (Extract 95 88 (Var R_YMM7)) (Extract 95 88 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 87 80 (Var R_YMM7)) (Extract 87 80 (Var R_YMM5))) (Extract 87 80 (Var R_YMM7)) (Extract 87 80 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 79 72 (Var R_YMM7)) (Extract 79 72 (Var R_YMM5))) (Extract 79 72 (Var R_YMM7)) (Extract 79 72 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 71 64 (Var R_YMM7)) (Extract 71 64 (Var R_YMM5))) (Extract 71 64 (Var R_YMM7)) (Extract 71 64 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 63 56 (Var R_YMM7)) (Extract 63 56 (Var R_YMM5))) (Extract 63 56 (Var R_YMM7)) (Extract 63 56 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 55 48 (Var R_YMM7)) (Extract 55 48 (Var R_YMM5))) (Extract 55 48 (Var R_YMM7)) (Extract 55 48 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 47 40 (Var R_YMM7)) (Extract 47 40 (Var R_YMM5))) (Extract 47 40 (Var R_YMM7)) (Extract 47 40 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 39 32 (Var R_YMM7)) (Extract 39 32 (Var R_YMM5))) (Extract 39 32 (Var R_YMM7)) (Extract 39 32 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 31 24 (Var R_YMM7)) (Extract 31 24 (Var R_YMM5))) (Extract 31 24 (Var R_YMM7)) (Extract 31 24 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 23 16 (Var R_YMM7)) (Extract 23 16 (Var R_YMM5))) (Extract 23 16 (Var R_YMM7)) (Extract 23 16 (Var R_YMM5))) (Concat (Ite (BinOp OP_LT (Extract 15 8 (Var R_YMM7)) (Extract 15 8 (Var R_YMM5))) (Extract 15 8 (Var R_YMM7)) (Extract 15 8 (Var R_YMM5))) (Ite (BinOp OP_LT (Extract 7 0 (Var R_YMM7)) (Extract 7 0 (Var R_YMM5))) (Extract 7 0 (Var R_YMM7)) (Extract 7 0 (Var R_YMM5)))))))))))))))))))))))))))))))))) $;
	Move R_YMM5 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x306c00))))
)

(* 0x0029e994: VPMINUB YMM6,YMM3,YMM2 *)
(*    2746772: VPMINUB YMM6,YMM3,YMM2 *)
| 0x29e994 => Some (4,
	Move (V_TEMP 0x306c00) (Concat (Ite (BinOp OP_LT (Extract 255 248 (Var R_YMM3)) (Extract 255 248 (Var R_YMM2))) (Extract 255 248 (Var R_YMM3)) (Extract 255 248 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 247 240 (Var R_YMM3)) (Extract 247 240 (Var R_YMM2))) (Extract 247 240 (Var R_YMM3)) (Extract 247 240 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 239 232 (Var R_YMM3)) (Extract 239 232 (Var R_YMM2))) (Extract 239 232 (Var R_YMM3)) (Extract 239 232 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 231 224 (Var R_YMM3)) (Extract 231 224 (Var R_YMM2))) (Extract 231 224 (Var R_YMM3)) (Extract 231 224 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 223 216 (Var R_YMM3)) (Extract 223 216 (Var R_YMM2))) (Extract 223 216 (Var R_YMM3)) (Extract 223 216 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 215 208 (Var R_YMM3)) (Extract 215 208 (Var R_YMM2))) (Extract 215 208 (Var R_YMM3)) (Extract 215 208 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 207 200 (Var R_YMM3)) (Extract 207 200 (Var R_YMM2))) (Extract 207 200 (Var R_YMM3)) (Extract 207 200 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 199 192 (Var R_YMM3)) (Extract 199 192 (Var R_YMM2))) (Extract 199 192 (Var R_YMM3)) (Extract 199 192 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 191 184 (Var R_YMM3)) (Extract 191 184 (Var R_YMM2))) (Extract 191 184 (Var R_YMM3)) (Extract 191 184 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 183 176 (Var R_YMM3)) (Extract 183 176 (Var R_YMM2))) (Extract 183 176 (Var R_YMM3)) (Extract 183 176 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 175 168 (Var R_YMM3)) (Extract 175 168 (Var R_YMM2))) (Extract 175 168 (Var R_YMM3)) (Extract 175 168 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 167 160 (Var R_YMM3)) (Extract 167 160 (Var R_YMM2))) (Extract 167 160 (Var R_YMM3)) (Extract 167 160 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 159 152 (Var R_YMM3)) (Extract 159 152 (Var R_YMM2))) (Extract 159 152 (Var R_YMM3)) (Extract 159 152 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 151 144 (Var R_YMM3)) (Extract 151 144 (Var R_YMM2))) (Extract 151 144 (Var R_YMM3)) (Extract 151 144 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 143 136 (Var R_YMM3)) (Extract 143 136 (Var R_YMM2))) (Extract 143 136 (Var R_YMM3)) (Extract 143 136 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 135 128 (Var R_YMM3)) (Extract 135 128 (Var R_YMM2))) (Extract 135 128 (Var R_YMM3)) (Extract 135 128 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 127 120 (Var R_YMM3)) (Extract 127 120 (Var R_YMM2))) (Extract 127 120 (Var R_YMM3)) (Extract 127 120 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 119 112 (Var R_YMM3)) (Extract 119 112 (Var R_YMM2))) (Extract 119 112 (Var R_YMM3)) (Extract 119 112 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 111 104 (Var R_YMM3)) (Extract 111 104 (Var R_YMM2))) (Extract 111 104 (Var R_YMM3)) (Extract 111 104 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 103 96 (Var R_YMM3)) (Extract 103 96 (Var R_YMM2))) (Extract 103 96 (Var R_YMM3)) (Extract 103 96 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 95 88 (Var R_YMM3)) (Extract 95 88 (Var R_YMM2))) (Extract 95 88 (Var R_YMM3)) (Extract 95 88 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 87 80 (Var R_YMM3)) (Extract 87 80 (Var R_YMM2))) (Extract 87 80 (Var R_YMM3)) (Extract 87 80 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 79 72 (Var R_YMM3)) (Extract 79 72 (Var R_YMM2))) (Extract 79 72 (Var R_YMM3)) (Extract 79 72 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 71 64 (Var R_YMM3)) (Extract 71 64 (Var R_YMM2))) (Extract 71 64 (Var R_YMM3)) (Extract 71 64 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 63 56 (Var R_YMM3)) (Extract 63 56 (Var R_YMM2))) (Extract 63 56 (Var R_YMM3)) (Extract 63 56 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 55 48 (Var R_YMM3)) (Extract 55 48 (Var R_YMM2))) (Extract 55 48 (Var R_YMM3)) (Extract 55 48 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 47 40 (Var R_YMM3)) (Extract 47 40 (Var R_YMM2))) (Extract 47 40 (Var R_YMM3)) (Extract 47 40 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 39 32 (Var R_YMM3)) (Extract 39 32 (Var R_YMM2))) (Extract 39 32 (Var R_YMM3)) (Extract 39 32 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 31 24 (Var R_YMM3)) (Extract 31 24 (Var R_YMM2))) (Extract 31 24 (Var R_YMM3)) (Extract 31 24 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 23 16 (Var R_YMM3)) (Extract 23 16 (Var R_YMM2))) (Extract 23 16 (Var R_YMM3)) (Extract 23 16 (Var R_YMM2))) (Concat (Ite (BinOp OP_LT (Extract 15 8 (Var R_YMM3)) (Extract 15 8 (Var R_YMM2))) (Extract 15 8 (Var R_YMM3)) (Extract 15 8 (Var R_YMM2))) (Ite (BinOp OP_LT (Extract 7 0 (Var R_YMM3)) (Extract 7 0 (Var R_YMM2))) (Extract 7 0 (Var R_YMM3)) (Extract 7 0 (Var R_YMM2)))))))))))))))))))))))))))))))))) $;
	Move R_YMM6 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x306c00))))
)

(* 0x0029e998: VPMINUB YMM7,YMM5,YMM4 *)
(*    2746776: VPMINUB YMM7,YMM5,YMM4 *)
| 0x29e998 => Some (4,
	Move (V_TEMP 0x306c00) (Concat (Ite (BinOp OP_LT (Extract 255 248 (Var R_YMM5)) (Extract 255 248 (Var R_YMM4))) (Extract 255 248 (Var R_YMM5)) (Extract 255 248 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 247 240 (Var R_YMM5)) (Extract 247 240 (Var R_YMM4))) (Extract 247 240 (Var R_YMM5)) (Extract 247 240 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 239 232 (Var R_YMM5)) (Extract 239 232 (Var R_YMM4))) (Extract 239 232 (Var R_YMM5)) (Extract 239 232 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 231 224 (Var R_YMM5)) (Extract 231 224 (Var R_YMM4))) (Extract 231 224 (Var R_YMM5)) (Extract 231 224 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 223 216 (Var R_YMM5)) (Extract 223 216 (Var R_YMM4))) (Extract 223 216 (Var R_YMM5)) (Extract 223 216 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 215 208 (Var R_YMM5)) (Extract 215 208 (Var R_YMM4))) (Extract 215 208 (Var R_YMM5)) (Extract 215 208 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 207 200 (Var R_YMM5)) (Extract 207 200 (Var R_YMM4))) (Extract 207 200 (Var R_YMM5)) (Extract 207 200 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 199 192 (Var R_YMM5)) (Extract 199 192 (Var R_YMM4))) (Extract 199 192 (Var R_YMM5)) (Extract 199 192 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 191 184 (Var R_YMM5)) (Extract 191 184 (Var R_YMM4))) (Extract 191 184 (Var R_YMM5)) (Extract 191 184 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 183 176 (Var R_YMM5)) (Extract 183 176 (Var R_YMM4))) (Extract 183 176 (Var R_YMM5)) (Extract 183 176 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 175 168 (Var R_YMM5)) (Extract 175 168 (Var R_YMM4))) (Extract 175 168 (Var R_YMM5)) (Extract 175 168 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 167 160 (Var R_YMM5)) (Extract 167 160 (Var R_YMM4))) (Extract 167 160 (Var R_YMM5)) (Extract 167 160 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 159 152 (Var R_YMM5)) (Extract 159 152 (Var R_YMM4))) (Extract 159 152 (Var R_YMM5)) (Extract 159 152 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 151 144 (Var R_YMM5)) (Extract 151 144 (Var R_YMM4))) (Extract 151 144 (Var R_YMM5)) (Extract 151 144 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 143 136 (Var R_YMM5)) (Extract 143 136 (Var R_YMM4))) (Extract 143 136 (Var R_YMM5)) (Extract 143 136 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 135 128 (Var R_YMM5)) (Extract 135 128 (Var R_YMM4))) (Extract 135 128 (Var R_YMM5)) (Extract 135 128 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 127 120 (Var R_YMM5)) (Extract 127 120 (Var R_YMM4))) (Extract 127 120 (Var R_YMM5)) (Extract 127 120 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 119 112 (Var R_YMM5)) (Extract 119 112 (Var R_YMM4))) (Extract 119 112 (Var R_YMM5)) (Extract 119 112 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 111 104 (Var R_YMM5)) (Extract 111 104 (Var R_YMM4))) (Extract 111 104 (Var R_YMM5)) (Extract 111 104 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 103 96 (Var R_YMM5)) (Extract 103 96 (Var R_YMM4))) (Extract 103 96 (Var R_YMM5)) (Extract 103 96 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 95 88 (Var R_YMM5)) (Extract 95 88 (Var R_YMM4))) (Extract 95 88 (Var R_YMM5)) (Extract 95 88 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 87 80 (Var R_YMM5)) (Extract 87 80 (Var R_YMM4))) (Extract 87 80 (Var R_YMM5)) (Extract 87 80 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 79 72 (Var R_YMM5)) (Extract 79 72 (Var R_YMM4))) (Extract 79 72 (Var R_YMM5)) (Extract 79 72 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 71 64 (Var R_YMM5)) (Extract 71 64 (Var R_YMM4))) (Extract 71 64 (Var R_YMM5)) (Extract 71 64 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 63 56 (Var R_YMM5)) (Extract 63 56 (Var R_YMM4))) (Extract 63 56 (Var R_YMM5)) (Extract 63 56 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 55 48 (Var R_YMM5)) (Extract 55 48 (Var R_YMM4))) (Extract 55 48 (Var R_YMM5)) (Extract 55 48 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 47 40 (Var R_YMM5)) (Extract 47 40 (Var R_YMM4))) (Extract 47 40 (Var R_YMM5)) (Extract 47 40 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 39 32 (Var R_YMM5)) (Extract 39 32 (Var R_YMM4))) (Extract 39 32 (Var R_YMM5)) (Extract 39 32 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 31 24 (Var R_YMM5)) (Extract 31 24 (Var R_YMM4))) (Extract 31 24 (Var R_YMM5)) (Extract 31 24 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 23 16 (Var R_YMM5)) (Extract 23 16 (Var R_YMM4))) (Extract 23 16 (Var R_YMM5)) (Extract 23 16 (Var R_YMM4))) (Concat (Ite (BinOp OP_LT (Extract 15 8 (Var R_YMM5)) (Extract 15 8 (Var R_YMM4))) (Extract 15 8 (Var R_YMM5)) (Extract 15 8 (Var R_YMM4))) (Ite (BinOp OP_LT (Extract 7 0 (Var R_YMM5)) (Extract 7 0 (Var R_YMM4))) (Extract 7 0 (Var R_YMM5)) (Extract 7 0 (Var R_YMM4)))))))))))))))))))))))))))))))))) $;
	Move R_YMM7 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x306c00))))
)

(* 0x0029e99c: VPMINUB YMM7,YMM7,YMM6 *)
(*    2746780: VPMINUB YMM7,YMM7,YMM6 *)
| 0x29e99c => Some (4,
	Move (V_TEMP 0x306c00) (Concat (Ite (BinOp OP_LT (Extract 255 248 (Var R_YMM7)) (Extract 255 248 (Var R_YMM6))) (Extract 255 248 (Var R_YMM7)) (Extract 255 248 (Var R_YMM6))) (Concat (Ite (BinOp OP_LT (Extract 247 240 (Var R_YMM7)) (Extract 247 240 (Var R_YMM6))) (Extract 247 240 (Var R_YMM7)) (Extract 247 240 (Var R_YMM6))) (Concat (Ite (BinOp OP_LT (Extract 239 232 (Var R_YMM7)) (Extract 239 232 (Var R_YMM6))) (Extract 239 232 (Var R_YMM7)) (Extract 239 232 (Var R_YMM6))) (Concat (Ite (BinOp OP_LT (Extract 231 224 (Var R_YMM7)) (Extract 231 224 (Var R_YMM6))) (Extract 231 224 (Var R_YMM7)) (Extract 231 224 (Var R_YMM6))) (Concat (Ite (BinOp OP_LT (Extract 223 216 (Var R_YMM7)) (Extract 223 216 (Var R_YMM6))) (Extract 223 216 (Var R_YMM7)) (Extract 223 216 (Var R_YMM6))) (Concat (Ite (BinOp OP_LT (Extract 215 208 (Var R_YMM7)) (Extract 215 208 (Var R_YMM6))) (Extract 215 208 (Var R_YMM7)) (Extract 215 208 (Var R_YMM6))) (Concat (Ite (BinOp OP_LT (Extract 207 200 (Var R_YMM7)) (Extract 207 200 (Var R_YMM6))) (Extract 207 200 (Var R_YMM7)) (Extract 207 200 (Var R_YMM6))) (Concat (Ite (BinOp OP_LT (Extract 199 192 (Var R_YMM7)) (Extract 199 192 (Var R_YMM6))) (Extract 199 192 (Var R_YMM7)) (Extract 199 192 (Var R_YMM6))) (Concat (Ite (BinOp OP_LT (Extract 191 184 (Var R_YMM7)) (Extract 191 184 (Var R_YMM6))) (Extract 191 184 (Var R_YMM7)) (Extract 191 184 (Var R_YMM6))) (Concat (Ite (BinOp OP_LT (Extract 183 176 (Var R_YMM7)) (Extract 183 176 (Var R_YMM6))) (Extract 183 176 (Var R_YMM7)) (Extract 183 176 (Var R_YMM6))) (Concat (Ite (BinOp OP_LT (Extract 175 168 (Var R_YMM7)) (Extract 175 168 (Var R_YMM6))) (Extract 175 168 (Var R_YMM7)) (Extract 175 168 (Var R_YMM6))) (Concat (Ite (BinOp OP_LT (Extract 167 160 (Var R_YMM7)) (Extract 167 160 (Var R_YMM6))) (Extract 167 160 (Var R_YMM7)) (Extract 167 160 (Var R_YMM6))) (Concat (Ite (BinOp OP_LT (Extract 159 152 (Var R_YMM7)) (Extract 159 152 (Var R_YMM6))) (Extract 159 152 (Var R_YMM7)) (Extract 159 152 (Var R_YMM6))) (Concat (Ite (BinOp OP_LT (Extract 151 144 (Var R_YMM7)) (Extract 151 144 (Var R_YMM6))) (Extract 151 144 (Var R_YMM7)) (Extract 151 144 (Var R_YMM6))) (Concat (Ite (BinOp OP_LT (Extract 143 136 (Var R_YMM7)) (Extract 143 136 (Var R_YMM6))) (Extract 143 136 (Var R_YMM7)) (Extract 143 136 (Var R_YMM6))) (Concat (Ite (BinOp OP_LT (Extract 135 128 (Var R_YMM7)) (Extract 135 128 (Var R_YMM6))) (Extract 135 128 (Var R_YMM7)) (Extract 135 128 (Var R_YMM6))) (Concat (Ite (BinOp OP_LT (Extract 127 120 (Var R_YMM7)) (Extract 127 120 (Var R_YMM6))) (Extract 127 120 (Var R_YMM7)) (Extract 127 120 (Var R_YMM6))) (Concat (Ite (BinOp OP_LT (Extract 119 112 (Var R_YMM7)) (Extract 119 112 (Var R_YMM6))) (Extract 119 112 (Var R_YMM7)) (Extract 119 112 (Var R_YMM6))) (Concat (Ite (BinOp OP_LT (Extract 111 104 (Var R_YMM7)) (Extract 111 104 (Var R_YMM6))) (Extract 111 104 (Var R_YMM7)) (Extract 111 104 (Var R_YMM6))) (Concat (Ite (BinOp OP_LT (Extract 103 96 (Var R_YMM7)) (Extract 103 96 (Var R_YMM6))) (Extract 103 96 (Var R_YMM7)) (Extract 103 96 (Var R_YMM6))) (Concat (Ite (BinOp OP_LT (Extract 95 88 (Var R_YMM7)) (Extract 95 88 (Var R_YMM6))) (Extract 95 88 (Var R_YMM7)) (Extract 95 88 (Var R_YMM6))) (Concat (Ite (BinOp OP_LT (Extract 87 80 (Var R_YMM7)) (Extract 87 80 (Var R_YMM6))) (Extract 87 80 (Var R_YMM7)) (Extract 87 80 (Var R_YMM6))) (Concat (Ite (BinOp OP_LT (Extract 79 72 (Var R_YMM7)) (Extract 79 72 (Var R_YMM6))) (Extract 79 72 (Var R_YMM7)) (Extract 79 72 (Var R_YMM6))) (Concat (Ite (BinOp OP_LT (Extract 71 64 (Var R_YMM7)) (Extract 71 64 (Var R_YMM6))) (Extract 71 64 (Var R_YMM7)) (Extract 71 64 (Var R_YMM6))) (Concat (Ite (BinOp OP_LT (Extract 63 56 (Var R_YMM7)) (Extract 63 56 (Var R_YMM6))) (Extract 63 56 (Var R_YMM7)) (Extract 63 56 (Var R_YMM6))) (Concat (Ite (BinOp OP_LT (Extract 55 48 (Var R_YMM7)) (Extract 55 48 (Var R_YMM6))) (Extract 55 48 (Var R_YMM7)) (Extract 55 48 (Var R_YMM6))) (Concat (Ite (BinOp OP_LT (Extract 47 40 (Var R_YMM7)) (Extract 47 40 (Var R_YMM6))) (Extract 47 40 (Var R_YMM7)) (Extract 47 40 (Var R_YMM6))) (Concat (Ite (BinOp OP_LT (Extract 39 32 (Var R_YMM7)) (Extract 39 32 (Var R_YMM6))) (Extract 39 32 (Var R_YMM7)) (Extract 39 32 (Var R_YMM6))) (Concat (Ite (BinOp OP_LT (Extract 31 24 (Var R_YMM7)) (Extract 31 24 (Var R_YMM6))) (Extract 31 24 (Var R_YMM7)) (Extract 31 24 (Var R_YMM6))) (Concat (Ite (BinOp OP_LT (Extract 23 16 (Var R_YMM7)) (Extract 23 16 (Var R_YMM6))) (Extract 23 16 (Var R_YMM7)) (Extract 23 16 (Var R_YMM6))) (Concat (Ite (BinOp OP_LT (Extract 15 8 (Var R_YMM7)) (Extract 15 8 (Var R_YMM6))) (Extract 15 8 (Var R_YMM7)) (Extract 15 8 (Var R_YMM6))) (Ite (BinOp OP_LT (Extract 7 0 (Var R_YMM7)) (Extract 7 0 (Var R_YMM6))) (Extract 7 0 (Var R_YMM7)) (Extract 7 0 (Var R_YMM6)))))))))))))))))))))))))))))))))) $;
	Move R_YMM7 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x306c00))))
)

(* 0x0029e9a0: VPCMPEQB YMM7,YMM1,YMM7 *)
(*    2746784: VPCMPEQB YMM7,YMM1,YMM7 *)
| 0x29e9a0 => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM1)) (Extract 255 248 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM1)) (Extract 247 240 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM1)) (Extract 239 232 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM1)) (Extract 231 224 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM1)) (Extract 223 216 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM1)) (Extract 215 208 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM1)) (Extract 207 200 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM1)) (Extract 199 192 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM1)) (Extract 191 184 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM1)) (Extract 183 176 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM1)) (Extract 175 168 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM1)) (Extract 167 160 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM1)) (Extract 159 152 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM1)) (Extract 151 144 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM1)) (Extract 143 136 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM1)) (Extract 135 128 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM1)) (Extract 127 120 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM1)) (Extract 119 112 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM1)) (Extract 111 104 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM1)) (Extract 103 96 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM1)) (Extract 95 88 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM1)) (Extract 87 80 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM1)) (Extract 79 72 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM1)) (Extract 71 64 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM1)) (Extract 63 56 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM1)) (Extract 55 48 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM1)) (Extract 47 40 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM1)) (Extract 39 32 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM1)) (Extract 31 24 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM1)) (Extract 23 16 (Var R_YMM7)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM1)) (Extract 15 8 (Var R_YMM7)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM1)) (Extract 7 0 (Var R_YMM7)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM7 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029e9a4: VPMOVMSKB ECX,YMM7 *)
(*    2746788: VPMOVMSKB ECX,YMM7 *)
| 0x29e9a4 => Some (4,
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

(* 0x0029e9a8: SUB RDI,-0x80 *)
(*    2746792: SUB RDI,-0x80 *)
| 0x29e9a8 => Some (4,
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

(* 0x0029e9ac: TEST ECX,ECX *)
(*    2746796: TEST ECX,ECX *)
| 0x29e9ac => Some (2,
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

(* 0x0029e9ae: JZ 0x0029e960 *)
(*    2746798: JZ 0x0029e960 *)
| 0x29e9ae => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x29e960 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029e9b0: VPCMPEQB YMM2,YMM1,YMM2 *)
(*    2746800: VPCMPEQB YMM2,YMM1,YMM2 *)
| 0x29e9b0 => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM1)) (Extract 255 248 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM1)) (Extract 247 240 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM1)) (Extract 239 232 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM1)) (Extract 231 224 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM1)) (Extract 223 216 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM1)) (Extract 215 208 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM1)) (Extract 207 200 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM1)) (Extract 199 192 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM1)) (Extract 191 184 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM1)) (Extract 183 176 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM1)) (Extract 175 168 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM1)) (Extract 167 160 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM1)) (Extract 159 152 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM1)) (Extract 151 144 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM1)) (Extract 143 136 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM1)) (Extract 135 128 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM1)) (Extract 127 120 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM1)) (Extract 119 112 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM1)) (Extract 111 104 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM1)) (Extract 103 96 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM1)) (Extract 95 88 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM1)) (Extract 87 80 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM1)) (Extract 79 72 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM1)) (Extract 71 64 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM1)) (Extract 63 56 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM1)) (Extract 55 48 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM1)) (Extract 47 40 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM1)) (Extract 39 32 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM1)) (Extract 31 24 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM1)) (Extract 23 16 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM1)) (Extract 15 8 (Var R_YMM2)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM1)) (Extract 7 0 (Var R_YMM2)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029e9b4: VPMOVMSKB EAX,YMM2 *)
(*    2746804: VPMOVMSKB EAX,YMM2 *)
| 0x29e9b4 => Some (4,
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

(* 0x0029e9b8: TEST EAX,EAX *)
(*    2746808: TEST EAX,EAX *)
| 0x29e9b8 => Some (2,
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

(* 0x0029e9ba: JNZ 0x0029e9f0 *)
(*    2746810: JNZ 0x0029e9f0 *)
| 0x29e9ba => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29e9f0 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029e9bc: VPCMPEQB YMM3,YMM1,YMM3 *)
(*    2746812: VPCMPEQB YMM3,YMM1,YMM3 *)
| 0x29e9bc => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM1)) (Extract 255 248 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM1)) (Extract 247 240 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM1)) (Extract 239 232 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM1)) (Extract 231 224 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM1)) (Extract 223 216 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM1)) (Extract 215 208 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM1)) (Extract 207 200 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM1)) (Extract 199 192 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM1)) (Extract 191 184 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM1)) (Extract 183 176 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM1)) (Extract 175 168 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM1)) (Extract 167 160 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM1)) (Extract 159 152 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM1)) (Extract 151 144 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM1)) (Extract 143 136 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM1)) (Extract 135 128 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM1)) (Extract 127 120 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM1)) (Extract 119 112 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM1)) (Extract 111 104 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM1)) (Extract 103 96 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM1)) (Extract 95 88 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM1)) (Extract 87 80 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM1)) (Extract 79 72 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM1)) (Extract 71 64 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM1)) (Extract 63 56 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM1)) (Extract 55 48 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM1)) (Extract 47 40 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM1)) (Extract 39 32 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM1)) (Extract 31 24 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM1)) (Extract 23 16 (Var R_YMM3)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM1)) (Extract 15 8 (Var R_YMM3)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM1)) (Extract 7 0 (Var R_YMM3)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM3 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029e9c0: VPMOVMSKB EAX,YMM3 *)
(*    2746816: VPMOVMSKB EAX,YMM3 *)
| 0x29e9c0 => Some (4,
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

(* 0x0029e9c4: TEST EAX,EAX *)
(*    2746820: TEST EAX,EAX *)
| 0x29e9c4 => Some (2,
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

(* 0x0029e9c6: JNZ 0x0029ea04 *)
(*    2746822: JNZ 0x0029ea04 *)
| 0x29e9c6 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29ea04 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029e9c8: VPCMPEQB YMM4,YMM1,YMM4 *)
(*    2746824: VPCMPEQB YMM4,YMM1,YMM4 *)
| 0x29e9c8 => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM1)) (Extract 255 248 (Var R_YMM4)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM1)) (Extract 247 240 (Var R_YMM4)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM1)) (Extract 239 232 (Var R_YMM4)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM1)) (Extract 231 224 (Var R_YMM4)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM1)) (Extract 223 216 (Var R_YMM4)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM1)) (Extract 215 208 (Var R_YMM4)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM1)) (Extract 207 200 (Var R_YMM4)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM1)) (Extract 199 192 (Var R_YMM4)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM1)) (Extract 191 184 (Var R_YMM4)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM1)) (Extract 183 176 (Var R_YMM4)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM1)) (Extract 175 168 (Var R_YMM4)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM1)) (Extract 167 160 (Var R_YMM4)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM1)) (Extract 159 152 (Var R_YMM4)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM1)) (Extract 151 144 (Var R_YMM4)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM1)) (Extract 143 136 (Var R_YMM4)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM1)) (Extract 135 128 (Var R_YMM4)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM1)) (Extract 127 120 (Var R_YMM4)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM1)) (Extract 119 112 (Var R_YMM4)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM1)) (Extract 111 104 (Var R_YMM4)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM1)) (Extract 103 96 (Var R_YMM4)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM1)) (Extract 95 88 (Var R_YMM4)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM1)) (Extract 87 80 (Var R_YMM4)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM1)) (Extract 79 72 (Var R_YMM4)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM1)) (Extract 71 64 (Var R_YMM4)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM1)) (Extract 63 56 (Var R_YMM4)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM1)) (Extract 55 48 (Var R_YMM4)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM1)) (Extract 47 40 (Var R_YMM4)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM1)) (Extract 39 32 (Var R_YMM4)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM1)) (Extract 31 24 (Var R_YMM4)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM1)) (Extract 23 16 (Var R_YMM4)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM1)) (Extract 15 8 (Var R_YMM4)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM1)) (Extract 7 0 (Var R_YMM4)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM4 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029e9cc: VPMOVMSKB EAX,YMM4 *)
(*    2746828: VPMOVMSKB EAX,YMM4 *)
| 0x29e9cc => Some (4,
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

(* 0x0029e9d0: SHL RCX,0x20 *)
(*    2746832: SHL RCX,0x20 *)
| 0x29e9d0 => Some (4,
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

(* 0x0029e9d4: OR RAX,RCX *)
(*    2746836: OR RAX,RCX *)
| 0x29e9d4 => Some (3,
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

(* 0x0029e9d7: TZCNT RAX,RAX *)
(*    2746839: TZCNT RAX,RAX *)
| 0x29e9d7 => Some (5,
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

(* 0x0029e9dc: SUB RDI,0x3f *)
(*    2746844: SUB RDI,0x3f *)
| 0x29e9dc => Some (4,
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

(* 0x0029e9e0: CMP SIL,byte ptr [RDI + RAX*0x1] *)
(*    2746848: CMP SIL,byte ptr [RDI + RAX*0x1] *)
| 0x29e9e0 => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RDI) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 1) $;
	Move (V_TEMP 0x7e300) (Var (V_TEMP 0x23b00)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 7 0 (Var R_RSI)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))) (Word 7 8)) (Word 1 8))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e300)) (Word 7 8)) (Word 1 8))) (Word 1 8))))) $;
	Move (V_TEMP 0x7e500) (BinOp OP_MINUS (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e500)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e500)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e500)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029e9e4: JNZ 0x0029ea19 *)
(*    2746852: JNZ 0x0029ea19 *)
| 0x29e9e4 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29ea19 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029e9e6: ADD RAX,RDI *)
(*    2746854: ADD RAX,RDI *)
| 0x29e9e6 => Some (3,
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

(* 0x0029e9e9: VZEROUPPER *)
(*    2746857: VZEROUPPER *)
| 0x29e9e9 => Some (3,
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

(* 0x0029e9ec: RET *)
(*    2746860: RET *)
| 0x29e9ec => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029e9f0: BSF EAX,EAX *)
(*    2746864: BSF EAX,EAX *)
| 0x29e9f0 => Some (3,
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

(* 0x0029e9f3: ADD RDI,-0x7f *)
(*    2746867: ADD RDI,-0x7f *)
| 0x29e9f3 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDI) (Word 0xffffffffffffff81 64)) (Var R_RDI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDI) (Word 0xffffffffffffff81 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xffffffffffffff81 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_PLUS (Var R_RDI) (Word 0xffffffffffffff81 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029e9f7: CMP SIL,byte ptr [RDI + RAX*0x1] *)
(*    2746871: CMP SIL,byte ptr [RDI + RAX*0x1] *)
| 0x29e9f7 => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RDI) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 1) $;
	Move (V_TEMP 0x7e300) (Var (V_TEMP 0x23b00)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 7 0 (Var R_RSI)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))) (Word 7 8)) (Word 1 8))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e300)) (Word 7 8)) (Word 1 8))) (Word 1 8))))) $;
	Move (V_TEMP 0x7e500) (BinOp OP_MINUS (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e500)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e500)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e500)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029e9fb: JNZ 0x0029ea19 *)
(*    2746875: JNZ 0x0029ea19 *)
| 0x29e9fb => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29ea19 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029e9fd: ADD RAX,RDI *)
(*    2746877: ADD RAX,RDI *)
| 0x29e9fd => Some (3,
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

(* 0x0029ea00: VZEROUPPER *)
(*    2746880: VZEROUPPER *)
| 0x29ea00 => Some (3,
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

(* 0x0029ea03: RET *)
(*    2746883: RET *)
| 0x29ea03 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029ea04: TZCNT EAX,EAX *)
(*    2746884: TZCNT EAX,EAX *)
| 0x29ea04 => Some (4,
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

(* 0x0029ea08: SUB RDI,0x5f *)
(*    2746888: SUB RDI,0x5f *)
| 0x29ea08 => Some (4,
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

(* 0x0029ea0c: CMP SIL,byte ptr [RDI + RAX*0x1] *)
(*    2746892: CMP SIL,byte ptr [RDI + RAX*0x1] *)
| 0x29ea0c => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RDI) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 1) $;
	Move (V_TEMP 0x7e300) (Var (V_TEMP 0x23b00)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 7 0 (Var R_RSI)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))) (Word 7 8)) (Word 1 8))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e300)) (Word 7 8)) (Word 1 8))) (Word 1 8))))) $;
	Move (V_TEMP 0x7e500) (BinOp OP_MINUS (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e500)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e500)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e500)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029ea10: JNZ 0x0029ea19 *)
(*    2746896: JNZ 0x0029ea19 *)
| 0x29ea10 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29ea19 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029ea12: ADD RAX,RDI *)
(*    2746898: ADD RAX,RDI *)
| 0x29ea12 => Some (3,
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

(* 0x0029ea15: VZEROUPPER *)
(*    2746901: VZEROUPPER *)
| 0x29ea15 => Some (3,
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

(* 0x0029ea18: RET *)
(*    2746904: RET *)
| 0x29ea18 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029ea19: XOR EAX,EAX *)
(*    2746905: XOR EAX,EAX *)
| 0x29ea19 => Some (2,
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

(* 0x0029ea1b: VZEROUPPER *)
(*    2746907: VZEROUPPER *)
| 0x29ea1b => Some (3,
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

(* 0x0029ea1e: RET *)
(*    2746910: RET *)
| 0x29ea1e => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029ea20: MOV RDX,RDI *)
(*    2746912: MOV RDX,RDI *)
| 0x29ea20 => Some (3,
	Move R_RDX (Var R_RDI)
)

(* 0x0029ea23: OR RDI,0x1f *)
(*    2746915: OR RDI,0x1f *)
| 0x29ea23 => Some (4,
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

(* 0x0029ea27: VMOVDQA YMM2,ymmword ptr [RDI + -0x1f] *)
(*    2746919: VMOVDQA YMM2,ymmword ptr [RDI + -0x1f] *)
| 0x29ea27 => Some (5,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0xffffffffffffffe1 64)) $;
	Move (V_TEMP 0xd800) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 32) $;
	Move R_YMM2 (Var (V_TEMP 0xd800)) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var R_YMM2)))
)

(* 0x0029ea2c: VPCMPEQB YMM3,YMM0,YMM2 *)
(*    2746924: VPCMPEQB YMM3,YMM0,YMM2 *)
| 0x29ea2c => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM0)) (Extract 255 248 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM0)) (Extract 247 240 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM0)) (Extract 239 232 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM0)) (Extract 231 224 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM0)) (Extract 223 216 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM0)) (Extract 215 208 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM0)) (Extract 207 200 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM0)) (Extract 199 192 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM0)) (Extract 191 184 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM0)) (Extract 183 176 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM0)) (Extract 175 168 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM0)) (Extract 167 160 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM0)) (Extract 159 152 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM0)) (Extract 151 144 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM0)) (Extract 143 136 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM0)) (Extract 135 128 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM0)) (Extract 127 120 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM0)) (Extract 119 112 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM0)) (Extract 111 104 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM0)) (Extract 103 96 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM0)) (Extract 95 88 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM0)) (Extract 87 80 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM0)) (Extract 79 72 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM0)) (Extract 71 64 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM0)) (Extract 63 56 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM0)) (Extract 55 48 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM0)) (Extract 47 40 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM0)) (Extract 39 32 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM0)) (Extract 31 24 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM0)) (Extract 23 16 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM0)) (Extract 15 8 (Var R_YMM2)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM0)) (Extract 7 0 (Var R_YMM2)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM3 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029ea30: VPCMPEQB YMM2,YMM1,YMM2 *)
(*    2746928: VPCMPEQB YMM2,YMM1,YMM2 *)
| 0x29ea30 => Some (4,
	Move (V_TEMP 0x289900) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 255 248 (Var R_YMM1)) (Extract 255 248 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 247 240 (Var R_YMM1)) (Extract 247 240 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 239 232 (Var R_YMM1)) (Extract 239 232 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 231 224 (Var R_YMM1)) (Extract 231 224 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 223 216 (Var R_YMM1)) (Extract 223 216 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 215 208 (Var R_YMM1)) (Extract 215 208 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 207 200 (Var R_YMM1)) (Extract 207 200 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 199 192 (Var R_YMM1)) (Extract 199 192 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 191 184 (Var R_YMM1)) (Extract 191 184 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 183 176 (Var R_YMM1)) (Extract 183 176 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 175 168 (Var R_YMM1)) (Extract 175 168 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 167 160 (Var R_YMM1)) (Extract 167 160 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 159 152 (Var R_YMM1)) (Extract 159 152 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 151 144 (Var R_YMM1)) (Extract 151 144 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 143 136 (Var R_YMM1)) (Extract 143 136 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 135 128 (Var R_YMM1)) (Extract 135 128 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 127 120 (Var R_YMM1)) (Extract 127 120 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 119 112 (Var R_YMM1)) (Extract 119 112 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 111 104 (Var R_YMM1)) (Extract 111 104 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 103 96 (Var R_YMM1)) (Extract 103 96 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 95 88 (Var R_YMM1)) (Extract 95 88 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 87 80 (Var R_YMM1)) (Extract 87 80 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 79 72 (Var R_YMM1)) (Extract 79 72 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 71 64 (Var R_YMM1)) (Extract 71 64 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 63 56 (Var R_YMM1)) (Extract 63 56 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 55 48 (Var R_YMM1)) (Extract 55 48 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 47 40 (Var R_YMM1)) (Extract 47 40 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 39 32 (Var R_YMM1)) (Extract 39 32 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 24 (Var R_YMM1)) (Extract 31 24 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 23 16 (Var R_YMM1)) (Extract 23 16 (Var R_YMM2)))) (Word 0xff 8)) (Concat (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 15 8 (Var R_YMM1)) (Extract 15 8 (Var R_YMM2)))) (Word 0xff 8)) (BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 7 0 (Var R_YMM1)) (Extract 7 0 (Var R_YMM2)))) (Word 0xff 8))))))))))))))))))))))))))))))))) $;
	Move R_YMM2 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x289900))))
)

(* 0x0029ea34: VPOR YMM3,YMM2,YMM3 *)
(*    2746932: VPOR YMM3,YMM2,YMM3 *)
| 0x29ea34 => Some (4,
	Move (V_TEMP 0x31a000) (BinOp OP_OR (Var R_YMM2) (Var R_YMM3)) $;
	Move R_YMM3 (Cast CAST_LOW 256 (Cast CAST_UNSIGNED 512 (Var (V_TEMP 0x31a000))))
)

(* 0x0029ea38: VPMOVMSKB EAX,YMM3 *)
(*    2746936: VPMOVMSKB EAX,YMM3 *)
| 0x29ea38 => Some (4,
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

(* 0x0029ea3c: SARX EAX,EAX,EDX *)
(*    2746940: SARX EAX,EAX,EDX *)
| 0x29ea3c => Some (5,
	Move (V_TEMP 0x486a00) (BinOp OP_AND (Extract 31 0 (Var R_RDX)) (Word 0x1f 32)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_ARSHIFT (Extract 31 0 (Var R_RAX)) (Var (V_TEMP 0x486a00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029ea41: TEST EAX,EAX *)
(*    2746945: TEST EAX,EAX *)
| 0x29ea41 => Some (2,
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

(* 0x0029ea43: JZ 0x0029e8e4 *)
(*    2746947: JZ 0x0029e8e4 *)
| 0x29ea43 => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0x29e8e4 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029ea49: TZCNT EAX,EAX *)
(*    2746953: TZCNT EAX,EAX *)
| 0x29ea49 => Some (4,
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

(* 0x0029ea4d: XOR ECX,ECX *)
(*    2746957: XOR ECX,ECX *)
| 0x29ea4d => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_XOR (Extract 31 0 (Var R_RCX)) (Extract 31 0 (Var R_RCX)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029ea4f: CMP SIL,byte ptr [RDX + RAX*0x1] *)
(*    2746959: CMP SIL,byte ptr [RDX + RAX*0x1] *)
| 0x29ea4f => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RDX) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 1) $;
	Move (V_TEMP 0x7e300) (Var (V_TEMP 0x23b00)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 7 0 (Var R_RSI)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))) (Word 7 8)) (Word 1 8))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e300)) (Word 7 8)) (Word 1 8))) (Word 1 8))))) $;
	Move (V_TEMP 0x7e500) (BinOp OP_MINUS (Extract 7 0 (Var R_RSI)) (Var (V_TEMP 0x7e300))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e500)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e500)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e500)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029ea53: JNZ 0x0029ea19 *)
(*    2746963: JNZ 0x0029ea19 *)
| 0x29ea53 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29ea19 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029ea55: ADD RAX,RDX *)
(*    2746965: ADD RAX,RDX *)
| 0x29ea55 => Some (3,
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

(* 0x0029ea58: VZEROUPPER *)
(*    2746968: VZEROUPPER *)
| 0x29ea58 => Some (3,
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

(* 0x0029ea5b: RET *)
(*    2746971: RET *)
| 0x29ea5b => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx strchr_avx2_amd64.
Proof. Picinae_typecheck. Qed.
