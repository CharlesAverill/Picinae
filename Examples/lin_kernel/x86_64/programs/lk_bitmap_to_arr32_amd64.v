(* Automatically generated with pcode2coq
arch: amd64
file: vmlinux-6.18.67
SHA256: 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
function: bitmap_to_arr32
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition lk_bitmap_to_arr32_amd64 : program := fun _ a => match a with

(* 0xffffffff81618870: LEA R9D,[RDX + 0x1f] *)
(* 18446744071585237104: LEA R9D,[RDX + 0x1f] *)
| 0xffffffff81618870 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x1f 64)) $;
	Move R_R9 (Concat (Extract 63 32 (Var R_R9)) (Extract 31 0 (Var (V_TEMP 0x8f00)))) $;
	Move R_R9 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R9)))
)

(* 0xffffffff81618874: MOV R10,RDI *)
(* 18446744071585237108: MOV R10,RDI *)
| 0xffffffff81618874 => Some (3,
	Move R_R10 (Var R_RDI)
)

(* 0xffffffff81618877: SHR R9D,0x5 *)
(* 18446744071585237111: SHR R9D,0x5 *)
| 0xffffffff81618877 => Some (4,
	Move (V_TEMP 0xe1700) (BinOp OP_AND (Word 0x5 32) (Word 0x1f 32)) $;
	Move (V_TEMP 0xe1800) (Extract 31 0 (Var R_R9)) $;
	Move R_R9 (Concat (Extract 63 32 (Var R_R9)) (BinOp OP_RSHIFT (Extract 31 0 (Var R_R9)) (Var (V_TEMP 0xe1700)))) $;
	Move R_R9 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R9))) $;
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
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_R9)) (Word 0x0 32))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_R9)) (Word 0x0 32))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Extract 31 0 (Var R_R9)) (Word 0xff 32)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0xffffffff8161887b: JZ 0xffffffff816188b1 *)
(* 18446744071585237115: JZ 0xffffffff816188b1 *)
| 0xffffffff8161887b => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff816188b1 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff8161887d: MOV R8D,0x1 *)
(* 18446744071585237117: MOV R8D,0x1 *)
| 0xffffffff8161887d => Some (6,
	Move R_R8 (Word 0x1 64)
)

(* 0xffffffff81618883: XOR EAX,EAX *)
(* 18446744071585237123: XOR EAX,EAX *)
| 0xffffffff81618883 => Some (2,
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

(* 0xffffffff81618885: MOV EDI,EAX *)
(* 18446744071585237125: MOV EDI,EAX *)
| 0xffffffff81618885 => Some (2,
	Move R_RDI (Concat (Extract 63 32 (Var R_RDI)) (Extract 31 0 (Var R_RAX))) $;
	Move R_RDI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDI)))
)

(* 0xffffffff81618887: SHR EDI,0x1 *)
(* 18446744071585237127: SHR EDI,0x1 *)
| 0xffffffff81618887 => Some (2,
	Move (V_TEMP 0xe0f00) (BinOp OP_AND (Extract 31 0 (Var R_RDI)) (Word 0x1 32)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xe0f00)) (Word 0x0 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RDI (Concat (Extract 63 32 (Var R_RDI)) (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDI)) (Word 0x1 32))) $;
	Move R_RDI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDI))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDI)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDI)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RDI)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81618889: MOV RDI,qword ptr [RSI + RDI*0x8] *)
(* 18446744071585237129: MOV RDI,qword ptr [RSI + RDI*0x8] *)
| 0xffffffff81618889 => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RDI) (Word 0x8 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RSI) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 8) $;
	Move R_RDI (Var (V_TEMP 0x23e00))
)

(* 0xffffffff8161888d: MOV dword ptr [R10 + RAX*0x4],EDI *)
(* 18446744071585237133: MOV dword ptr [R10 + RAX*0x4],EDI *)
| 0xffffffff8161888d => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RAX) (Word 0x4 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_R10) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0xd400) (Extract 31 0 (Var R_RDI)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x9500)) (Var (V_TEMP 0xd400)) LittleE 4)
)

(* 0xffffffff81618891: CMP R9D,R8D *)
(* 18446744071585237137: CMP R9D,R8D *)
| 0xffffffff81618891 => Some (3,
	Move (V_TEMP 0x7dd00) (Extract 31 0 (Var R_R9)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7dd00)) (Extract 31 0 (Var R_R8))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7dd00)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7dd00)) (Extract 31 0 (Var R_R8))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7dd00)) (Extract 31 0 (Var R_R8))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_R8)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x7df00) (BinOp OP_MINUS (Var (V_TEMP 0x7dd00)) (Extract 31 0 (Var R_R8))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7df00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7df00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7df00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81618894: JBE 0xffffffff816188a4 *)
(* 18446744071585237140: JBE 0xffffffff816188a4 *)
| 0xffffffff81618894 => Some (2,
	Move (V_TEMP 0x25100) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25100))) (
		Jmp (Word 0xffffffff816188a4 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81618896: MOV EDI,R8D *)
(* 18446744071585237142: MOV EDI,R8D *)
| 0xffffffff81618896 => Some (3,
	Move R_RDI (Concat (Extract 63 32 (Var R_RDI)) (Extract 31 0 (Var R_R8))) $;
	Move R_RDI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDI)))
)

(* 0xffffffff81618899: SHR EDI,0x1 *)
(* 18446744071585237145: SHR EDI,0x1 *)
| 0xffffffff81618899 => Some (2,
	Move (V_TEMP 0xe0f00) (BinOp OP_AND (Extract 31 0 (Var R_RDI)) (Word 0x1 32)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xe0f00)) (Word 0x0 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RDI (Concat (Extract 63 32 (Var R_RDI)) (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDI)) (Word 0x1 32))) $;
	Move R_RDI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDI))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDI)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDI)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RDI)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff8161889b: MOV EDI,dword ptr [RSI + RDI*0x8 + 0x4] *)
(* 18446744071585237147: MOV EDI,dword ptr [RSI + RDI*0x8 + 0x4] *)
| 0xffffffff8161889b => Some (4,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x4 64) (Var R_RSI)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RDI) (Word 0x8 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23d00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 4) $;
	Move R_RDI (Concat (Extract 63 32 (Var R_RDI)) (Var (V_TEMP 0x23d00))) $;
	Move R_RDI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDI)))
)

(* 0xffffffff8161889f: MOV dword ptr [R10 + RAX*0x4 + 0x4],EDI *)
(* 18446744071585237151: MOV dword ptr [R10 + RAX*0x4 + 0x4],EDI *)
| 0xffffffff8161889f => Some (5,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x4 64) (Var R_R10)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_RAX) (Word 0x4 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0xd400) (Extract 31 0 (Var R_RDI)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0xa100)) (Var (V_TEMP 0xd400)) LittleE 4)
)

(* 0xffffffff816188a4: ADD RAX,0x2 *)
(* 18446744071585237156: ADD RAX,0x2 *)
| 0xffffffff816188a4 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RAX) (Word 0x2 64)) (Var R_RAX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RAX) (Word 0x2 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x2 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_PLUS (Var R_RAX) (Word 0x2 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff816188a8: ADD R8D,0x2 *)
(* 18446744071585237160: ADD R8D,0x2 *)
| 0xffffffff816188a8 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_R8)) (Word 0x2 32)) (Extract 31 0 (Var R_R8))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_R8)) (Word 0x2 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_R8)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_R8)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x2 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R8 (Concat (Extract 63 32 (Var R_R8)) (BinOp OP_PLUS (Extract 31 0 (Var R_R8)) (Word 0x2 32))) $;
	Move R_R8 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R8))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_R8)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_R8)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_R8)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff816188ac: CMP R9D,EAX *)
(* 18446744071585237164: CMP R9D,EAX *)
| 0xffffffff816188ac => Some (3,
	Move (V_TEMP 0x7dd00) (Extract 31 0 (Var R_R9)) $;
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

(* 0xffffffff816188af: JA 0xffffffff81618885 *)
(* 18446744071585237167: JA 0xffffffff81618885 *)
| 0xffffffff816188af => Some (2,
	Move (V_TEMP 0x25200) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x25400) (BinOp OP_XOR (Var (V_TEMP 0x25200)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25400))) (
		Jmp (Word 0xffffffff81618885 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff816188b1: TEST DL,0x3f *)
(* 18446744071585237169: TEST DL,0x3f *)
| 0xffffffff816188b1 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe4f00) (BinOp OP_AND (Extract 7 0 (Var R_RDX)) (Word 0x3f 8)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe4f00)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe4f00)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe4f00)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff816188b4: JZ 0xffffffff816188c9 *)
(* 18446744071585237172: JZ 0xffffffff816188c9 *)
| 0xffffffff816188b4 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff816188c9 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff816188b6: NEG EDX *)
(* 18446744071585237174: NEG EDX *)
| 0xffffffff816188b6 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x0 32) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Word 0x0 32) (Extract 31 0 (Var R_RDX))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Word 0x0 32) (Extract 31 0 (Var R_RDX))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (UnOp OP_NEG (Extract 31 0 (Var R_RDX)))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RDX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8)))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX)))
)

(* 0xffffffff816188b8: LEA ESI,[R9 + -0x1] *)
(* 18446744071585237176: LEA ESI,[R9 + -0x1] *)
| 0xffffffff816188b8 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_R9) (Word 0xffffffffffffffff 64)) $;
	Move R_RSI (Concat (Extract 63 32 (Var R_RSI)) (Extract 31 0 (Var (V_TEMP 0x8f00)))) $;
	Move R_RSI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RSI)))
)

(* 0xffffffff816188bc: MOV EAX,0xffffffff *)
(* 18446744071585237180: MOV EAX,0xffffffff *)
| 0xffffffff816188bc => Some (5,
	Move R_RAX (Word 0xffffffff 64)
)

(* 0xffffffff816188c1: MOV ECX,EDX *)
(* 18446744071585237185: MOV ECX,EDX *)
| 0xffffffff816188c1 => Some (2,
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Extract 31 0 (Var R_RDX))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0xffffffff816188c3: SHR EAX,CL *)
(* 18446744071585237187: SHR EAX,CL *)
| 0xffffffff816188c3 => Some (2,
	Move (V_TEMP 0xe1300) (BinOp OP_AND (Extract 7 0 (Var R_RCX)) (Word 0x1f 8)) $;
	Move (V_TEMP 0xe1400) (Extract 31 0 (Var R_RAX)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xe1300))))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move (V_TEMP 0x5ed00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xe1300)) (Word 0x0 8))) $;
	Move (V_TEMP 0x5ee00) (BinOp OP_MINUS (Var (V_TEMP 0xe1300)) (Word 0x1 8)) $;
	Move (V_TEMP 0x5ef00) (BinOp OP_RSHIFT (Var (V_TEMP 0xe1400)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x5ee00)))) $;
	Move (V_TEMP 0x5f000) (BinOp OP_AND (Var (V_TEMP 0x5ef00)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5f200) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5f000)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5f300) (BinOp OP_XOR (Var (V_TEMP 0x5ed00)) (Word 1 8)) $;
	Move (V_TEMP 0x5f400) (BinOp OP_AND (Var (V_TEMP 0x5f300)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5f500) (BinOp OP_AND (Var (V_TEMP 0x5ed00)) (Var (V_TEMP 0x5f200))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5f400)) (Var (V_TEMP 0x5f500)))) $;
	Move (V_TEMP 0x5f800) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe1300)) (Word 0x1 8))) $;
	Move (V_TEMP 0x5fa00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe1400)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5fb00) (BinOp OP_XOR (Var (V_TEMP 0x5f800)) (Word 1 8)) $;
	Move (V_TEMP 0x5fc00) (BinOp OP_AND (Var (V_TEMP 0x5fb00)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5fd00) (BinOp OP_AND (Var (V_TEMP 0x5f800)) (Var (V_TEMP 0x5fa00))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5fc00)) (Var (V_TEMP 0x5fd00)))) $;
	Move (V_TEMP 0x58800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xe1300)) (Word 0x0 8))) $;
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

(* 0xffffffff816188c5: AND dword ptr [R10 + RSI*0x4],EAX *)
(* 18446744071585237189: AND dword ptr [R10 + RSI*0x4],EAX *)
| 0xffffffff816188c5 => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RSI) (Word 0x4 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_R10) (Var (V_TEMP 0x9300))) $;
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xd400) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 4) $;
	Move (V_TEMP 0xd400) (BinOp OP_AND (Var (V_TEMP 0xd400)) (Extract 31 0 (Var R_RAX))) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x9500)) (Var (V_TEMP 0xd400)) LittleE 4) $;
	Move (V_TEMP 0xd400) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 4) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xd400)) (Word 0x0 32)))) $;
	Move (V_TEMP 0xd400) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 4) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xd400)) (Word 0x0 32)))) $;
	Move (V_TEMP 0xd400) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 4) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xd400)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff816188c9: RET *)
(* 18446744071585237193: RET *)
| 0xffffffff816188c9 => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx lk_bitmap_to_arr32_amd64.
Proof. Picinae_typecheck. Qed.
