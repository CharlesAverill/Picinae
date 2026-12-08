(* Automatically generated with pcode2coq
arch: amd64
file: libc.so.6
SHA256: 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
function: cfsetispeed
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition cfsetispeed_compat_amd64 : program := fun _ a => match a with

(* 0x0029b9c0: ENDBR64 *)
(*    2734528: ENDBR64 *)
| 0x29b9c0 => Some (4,
	Nop
)

(* 0x0029b9c4: TEST ESI,0xffffeff0 *)
(*    2734532: TEST ESI,0xffffeff0 *)
| 0x29b9c4 => Some (6,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5300) (BinOp OP_AND (Extract 31 0 (Var R_RSI)) (Word 0xffffeff0 32)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5300)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5300)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5300)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029b9ca: JNZ 0x0029ba00 *)
(*    2734538: JNZ 0x0029ba00 *)
| 0x29b9ca => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0x29ba00 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029b9cc: MOV EAX,ESI *)
(*    2734540: MOV EAX,ESI *)
| 0x29b9cc => Some (2,
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Extract 31 0 (Var R_RSI))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029b9ce: MOV EDX,ESI *)
(*    2734542: MOV EDX,ESI *)
| 0x29b9ce => Some (2,
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (Extract 31 0 (Var R_RSI))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX)))
)

(* 0x0029b9d0: SHR EAX,0xc *)
(*    2734544: SHR EAX,0xc *)
| 0x29b9d0 => Some (3,
	Move (V_TEMP 0xe1700) (BinOp OP_AND (Word 0xc 32) (Word 0x1f 32)) $;
	Move (V_TEMP 0xe1800) (Extract 31 0 (Var R_RAX)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Var (V_TEMP 0xe1700)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move (V_TEMP 0x5ed00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xe1700)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5ee00) (BinOp OP_MINUS (Var (V_TEMP 0xe1700)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5ef00) (BinOp OP_RSHIFT (Var (V_TEMP 0xe1800)) (Var (V_TEMP 0x5ee00))) $;
	Move (V_TEMP 0x5f000) (BinOp OP_AND (Var (V_TEMP 0x5ef00)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5f200) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5f000)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5f300) (BinOp OP_XOR (Var (V_TEMP 0x5ed00)) (Word 1 8)) $;
	Move (V_TEMP 0x5f400) (BinOp OP_AND (Var (V_TEMP 0x5f300)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5f500) (BinOp OP_AND (Var (V_TEMP 0x5ed00)) (Var (V_TEMP 0x5f200))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5f400)) (Var (V_TEMP 0x5f500)))) $;
	Move (V_TEMP 0x5f800) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe1700)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5fa00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe1800)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5fb00) (BinOp OP_XOR (Var (V_TEMP 0x5f800)) (Word 1 8)) $;
	Move (V_TEMP 0x5fc00) (BinOp OP_AND (Var (V_TEMP 0x5fb00)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5fd00) (BinOp OP_AND (Var (V_TEMP 0x5f800)) (Var (V_TEMP 0x5fa00))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5fc00)) (Var (V_TEMP 0x5fd00)))) $;
	Move (V_TEMP 0x58800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xe1700)) (Word 0x0 32))) $;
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

(* 0x0029b9d3: AND EDX,0xf *)
(*    2734547: AND EDX,0xf *)
| 0x29b9d3 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (BinOp OP_AND (Extract 31 0 (Var R_RDX)) (Word 0xf 32))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RDX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029b9d6: SHL EAX,0x4 *)
(*    2734550: SHL EAX,0x4 *)
| 0x29b9d6 => Some (3,
	Move (V_TEMP 0xd9700) (BinOp OP_AND (Word 0x4 32) (Word 0x1f 32)) $;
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

(* 0x0029b9d9: OR EAX,EDX *)
(*    2734553: OR EAX,EDX *)
| 0x29b9d9 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_OR (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RDX)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029b9db: LEA RDX,[0x2dde00] *)
(*    2734555: LEA RDX,[0x2dde00] *)
| 0x29b9db => Some (7,
	Move R_RDX (Word 0x2dde00 64)
)

(* 0x0029b9e2: MOV EAX,dword ptr [RDX + RAX*0x4] *)
(*    2734562: MOV EAX,dword ptr [RDX + RAX*0x4] *)
| 0x29b9e2 => Some (3,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RAX) (Word 0x4 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RDX) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0x23d00) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 4) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x23d00))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029b9e5: CMP EAX,-0x1 *)
(*    2734565: CMP EAX,-0x1 *)
| 0x29b9e5 => Some (3,
	Move (V_TEMP 0x7d100) (Extract 31 0 (Var R_RAX)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d100)) (Word 0xffffffff 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d100)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0xffffffff 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0xffffffff 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xffffffff 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x7d300) (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0xffffffff 32)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d300)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029b9e8: JZ 0x0029ba00 *)
(*    2734568: JZ 0x0029ba00 *)
| 0x29b9e8 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x29ba00 64)
	) (* else *) (
		Nop
	)
)

(* 0x0029b9ea: MOV dword ptr [RDI + 0x34],EAX *)
(*    2734570: MOV dword ptr [RDI + 0x34],EAX *)
| 0x29b9ea => Some (3,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x34 64)) $;
	Move (V_TEMP 0xd400) (Extract 31 0 (Var R_RAX)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd400)) LittleE 4)
)

(* 0x0029b9ed: MOV EAX,dword ptr [RDI + 0x8] *)
(*    2734573: MOV EAX,dword ptr [RDI + 0x8] *)
| 0x29b9ed => Some (3,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x8 64)) $;
	Move (V_TEMP 0x23d00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 4) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x23d00))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0029b9f0: SHL ESI,0x10 *)
(*    2734576: SHL ESI,0x10 *)
| 0x29b9f0 => Some (3,
	Move (V_TEMP 0xd9700) (BinOp OP_AND (Word 0x10 32) (Word 0x1f 32)) $;
	Move (V_TEMP 0xd9800) (Extract 31 0 (Var R_RSI)) $;
	Move R_RSI (Concat (Extract 63 32 (Var R_RSI)) (BinOp OP_LSHIFT (Extract 31 0 (Var R_RSI)) (Var (V_TEMP 0xd9700)))) $;
	Move R_RSI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RSI))) $;
	Move (V_TEMP 0x5cb00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xd9700)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5cc00) (BinOp OP_MINUS (Var (V_TEMP 0xd9700)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5cd00) (BinOp OP_LSHIFT (Var (V_TEMP 0xd9800)) (Var (V_TEMP 0x5cc00))) $;
	Move (V_TEMP 0x5cf00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x5cd00)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5d000) (BinOp OP_XOR (Var (V_TEMP 0x5cb00)) (Word 1 8)) $;
	Move (V_TEMP 0x5d100) (BinOp OP_AND (Var (V_TEMP 0x5d000)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5d200) (BinOp OP_AND (Var (V_TEMP 0x5cb00)) (Var (V_TEMP 0x5cf00))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5d100)) (Var (V_TEMP 0x5d200)))) $;
	Move (V_TEMP 0x5d500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xd9700)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5d600) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RSI)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5d800) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Var (V_TEMP 0x5d600))) $;
	Move (V_TEMP 0x5d900) (BinOp OP_XOR (Var (V_TEMP 0x5d500)) (Word 1 8)) $;
	Move (V_TEMP 0x5da00) (BinOp OP_AND (Var (V_TEMP 0x5d900)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5db00) (BinOp OP_AND (Var (V_TEMP 0x5d500)) (Var (V_TEMP 0x5d800))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5da00)) (Var (V_TEMP 0x5db00)))) $;
	Move (V_TEMP 0x58800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xd9700)) (Word 0x0 32))) $;
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RSI)) (Word 0x0 32))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RSI)) (Word 0x0 32))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Extract 31 0 (Var R_RSI)) (Word 0xff 32)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0x0029b9f3: AND EAX,0xeff0ffff *)
(*    2734579: AND EAX,0xeff0ffff *)
| 0x29b9f3 => Some (5,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xeff0ffff 32))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0029b9f8: OR EAX,ESI *)
(*    2734584: OR EAX,ESI *)
| 0x29b9f8 => Some (2,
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

(* 0x0029b9fa: MOV dword ptr [RDI + 0x8],EAX *)
(*    2734586: MOV dword ptr [RDI + 0x8],EAX *)
| 0x29b9fa => Some (3,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x8 64)) $;
	Move (V_TEMP 0xd400) (Extract 31 0 (Var R_RAX)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd400)) LittleE 4)
)

(* 0x0029b9fd: XOR EAX,EAX *)
(*    2734589: XOR EAX,EAX *)
| 0x29b9fd => Some (2,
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

(* 0x0029b9ff: RET *)
(*    2734591: RET *)
| 0x29b9ff => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x0029ba00: MOV RAX,qword ptr [0x00317de8] *)
(*    2734592: MOV RAX,qword ptr [0x00317de8] *)
| 0x29ba00 => Some (7,
	Move R_RAX (Load (Var V_MEM64) (Word 0x317de8 64) LittleE 8)
)

(* 0x0029ba07: MOV dword ptr FS:[RAX],0x16 *)
(*    2734599: MOV dword ptr FS:[RAX],0x16 *)
| 0x29ba07 => Some (7,
	Move (V_TEMP 0xc900) (BinOp OP_PLUS (Var R_FS_BASE) (Var R_RAX)) $;
	Move (V_TEMP 0xd400) (Word 0x16 32) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0xc900)) (Var (V_TEMP 0xd400)) LittleE 4)
)

(* 0x0029ba0e: MOV EAX,0xffffffff *)
(*    2734606: MOV EAX,0xffffffff *)
| 0x29ba0e => Some (5,
	Move R_RAX (Word 0xffffffff 64)
)

(* 0x0029ba13: RET *)
(*    2734611: RET *)
| 0x29ba13 => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx cfsetispeed_compat_amd64.
Proof. Picinae_typecheck. Qed.
