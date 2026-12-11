(* Automatically generated with pcode2coq
arch: amd64
file: vmlinux-6.18.67
SHA256: 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
function: __uuid_parse.part.0
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition lk___uuid_parse_part_0_amd64 : program := fun _ a => match a with

(* 0xffffffff8161ae50: PUSH R15 *)
(* 18446744071585246800: PUSH R15 *)
| 0xffffffff8161ae50 => Some (2,
	Move (V_TEMP 0x4f900) (Var R_R15) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0xffffffff8161ae52: XOR R15D,R15D *)
(* 18446744071585246802: XOR R15D,R15D *)
| 0xffffffff8161ae52 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_R15 (Concat (Extract 63 32 (Var R_R15)) (BinOp OP_XOR (Extract 31 0 (Var R_R15)) (Extract 31 0 (Var R_R15)))) $;
	Move R_R15 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R15))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_R15)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_R15)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_R15)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff8161ae55: PUSH R14 *)
(* 18446744071585246805: PUSH R14 *)
| 0xffffffff8161ae55 => Some (2,
	Move (V_TEMP 0x4f900) (Var R_R14) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0xffffffff8161ae57: XOR R14D,R14D *)
(* 18446744071585246807: XOR R14D,R14D *)
| 0xffffffff8161ae57 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_R14 (Concat (Extract 63 32 (Var R_R14)) (BinOp OP_XOR (Extract 31 0 (Var R_R14)) (Extract 31 0 (Var R_R14)))) $;
	Move R_R14 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R14))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_R14)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_R14)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_R14)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff8161ae5a: PUSH R13 *)
(* 18446744071585246810: PUSH R13 *)
| 0xffffffff8161ae5a => Some (2,
	Move (V_TEMP 0x4f900) (Var R_R13) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0xffffffff8161ae5c: MOV R13,RSI *)
(* 18446744071585246812: MOV R13,RSI *)
| 0xffffffff8161ae5c => Some (3,
	Move R_R13 (Var R_RSI)
)

(* 0xffffffff8161ae5f: PUSH R12 *)
(* 18446744071585246815: PUSH R12 *)
| 0xffffffff8161ae5f => Some (2,
	Move (V_TEMP 0x4f900) (Var R_R12) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0xffffffff8161ae61: MOV R12,RDX *)
(* 18446744071585246817: MOV R12,RDX *)
| 0xffffffff8161ae61 => Some (3,
	Move R_R12 (Var R_RDX)
)

(* 0xffffffff8161ae64: PUSH RBP *)
(* 18446744071585246820: PUSH RBP *)
| 0xffffffff8161ae64 => Some (1,
	Move (V_TEMP 0x4f900) (Var R_RBP) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0xffffffff8161ae65: MOV RBP,RDI *)
(* 18446744071585246821: MOV RBP,RDI *)
| 0xffffffff8161ae65 => Some (3,
	Move R_RBP (Var R_RDI)
)

(* 0xffffffff8161ae68: PUSH RBX *)
(* 18446744071585246824: PUSH RBX *)
| 0xffffffff8161ae68 => Some (1,
	Move (V_TEMP 0x4f900) (Var R_RBX) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0xffffffff8161ae69: JMP 0xffffffff8161ae73 *)
(* 18446744071585246825: JMP 0xffffffff8161ae73 *)
| 0xffffffff8161ae69 => Some (2,
	Jmp (Word 0xffffffff8161ae73 64)
)

(* 0xffffffff8161ae6b: MOVZX R14D,byte ptr [R15 + -0x7dfa6780] *)
(* 18446744071585246827: MOVZX R14D,byte ptr [R15 + -0x7dfa6780] *)
| 0xffffffff8161ae6b => Some (8,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_R15) (Word 0xffffffff82059880 64)) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x9100)) LittleE 1) $;
	Move R_R14 (Concat (Extract 63 32 (Var R_R14)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_R14 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R14)))
)

(* 0xffffffff8161ae73: MOVZX EAX,R14B *)
(* 18446744071585246835: MOVZX EAX,R14B *)
| 0xffffffff8161ae73 => Some (4,
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Extract 7 0 (Var R_R14)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0xffffffff8161ae77: MOVZX EDI,byte ptr [RBP + RAX*0x1] *)
(* 18446744071585246839: MOVZX EDI,byte ptr [RBP + RAX*0x1] *)
| 0xffffffff8161ae77 => Some (5,
	Move (V_TEMP 0xa200) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa400) (BinOp OP_PLUS (Var R_RBP) (Var (V_TEMP 0xa200))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa400)) LittleE 1) $;
	Move R_RDI (Concat (Extract 63 32 (Var R_RDI)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RDI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDI)))
)

(* 0xffffffff8161ae7c: CALL 0xffffffff81626540 *)
(* 18446744071585246844: CALL 0xffffffff81626540 *)
| 0xffffffff8161ae7c => Some (5,
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Word 0xffffffff8161ae81 64) LittleE 8) $;
	Jmp (Word 0xffffffff81626540 64)
)

(* 0xffffffff8161ae81: MOVZX EDI,byte ptr [RBP + R14*0x1 + 0x1] *)
(* 18446744071585246849: MOVZX EDI,byte ptr [RBP + R14*0x1 + 0x1] *)
| 0xffffffff8161ae81 => Some (6,
	Move (V_TEMP 0x9e00) (BinOp OP_PLUS (Word 0x1 64) (Var R_RBP)) $;
	Move (V_TEMP 0x9f00) (BinOp OP_TIMES (Var R_R14) (Word 0x1 64)) $;
	Move (V_TEMP 0xa100) (BinOp OP_PLUS (Var (V_TEMP 0x9e00)) (Var (V_TEMP 0x9f00))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0xa100)) LittleE 1) $;
	Move R_RDI (Concat (Extract 63 32 (Var R_RDI)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RDI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDI)))
)

(* 0xffffffff8161ae87: MOV EBX,EAX *)
(* 18446744071585246855: MOV EBX,EAX *)
| 0xffffffff8161ae87 => Some (2,
	Move R_RBX (Concat (Extract 63 32 (Var R_RBX)) (Extract 31 0 (Var R_RAX))) $;
	Move R_RBX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RBX)))
)

(* 0xffffffff8161ae89: CALL 0xffffffff81626540 *)
(* 18446744071585246857: CALL 0xffffffff81626540 *)
| 0xffffffff8161ae89 => Some (5,
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Word 0xffffffff8161ae8e 64) LittleE 8) $;
	Jmp (Word 0xffffffff81626540 64)
)

(* 0xffffffff8161ae8e: SHL EBX,0x4 *)
(* 18446744071585246862: SHL EBX,0x4 *)
| 0xffffffff8161ae8e => Some (3,
	Move (V_TEMP 0xd9700) (BinOp OP_AND (Word 0x4 32) (Word 0x1f 32)) $;
	Move (V_TEMP 0xd9800) (Extract 31 0 (Var R_RBX)) $;
	Move R_RBX (Concat (Extract 63 32 (Var R_RBX)) (BinOp OP_LSHIFT (Extract 31 0 (Var R_RBX)) (Var (V_TEMP 0xd9700)))) $;
	Move R_RBX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RBX))) $;
	Move (V_TEMP 0x5cb00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xd9700)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5cc00) (BinOp OP_MINUS (Var (V_TEMP 0xd9700)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5cd00) (BinOp OP_LSHIFT (Var (V_TEMP 0xd9800)) (Var (V_TEMP 0x5cc00))) $;
	Move (V_TEMP 0x5cf00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x5cd00)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5d000) (BinOp OP_XOR (Var (V_TEMP 0x5cb00)) (Word 1 8)) $;
	Move (V_TEMP 0x5d100) (BinOp OP_AND (Var (V_TEMP 0x5d000)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5d200) (BinOp OP_AND (Var (V_TEMP 0x5cb00)) (Var (V_TEMP 0x5cf00))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5d100)) (Var (V_TEMP 0x5d200)))) $;
	Move (V_TEMP 0x5d500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xd9700)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5d600) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RBX)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5d800) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Var (V_TEMP 0x5d600))) $;
	Move (V_TEMP 0x5d900) (BinOp OP_XOR (Var (V_TEMP 0x5d500)) (Word 1 8)) $;
	Move (V_TEMP 0x5da00) (BinOp OP_AND (Var (V_TEMP 0x5d900)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5db00) (BinOp OP_AND (Var (V_TEMP 0x5d500)) (Var (V_TEMP 0x5d800))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5da00)) (Var (V_TEMP 0x5db00)))) $;
	Move (V_TEMP 0x58800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xd9700)) (Word 0x0 32))) $;
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RBX)) (Word 0x0 32))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RBX)) (Word 0x0 32))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Extract 31 0 (Var R_RBX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0xffffffff8161ae91: MOV R8D,EAX *)
(* 18446744071585246865: MOV R8D,EAX *)
| 0xffffffff8161ae91 => Some (3,
	Move R_R8 (Concat (Extract 63 32 (Var R_R8)) (Extract 31 0 (Var R_RAX))) $;
	Move R_R8 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R8)))
)

(* 0xffffffff8161ae94: MOVZX EAX,byte ptr [R12 + R15*0x1] *)
(* 18446744071585246868: MOVZX EAX,byte ptr [R12 + R15*0x1] *)
| 0xffffffff8161ae94 => Some (5,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_R15) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_R12) (Var (V_TEMP 0x9300))) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 1) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0xffffffff8161ae99: ADD R15,0x1 *)
(* 18446744071585246873: ADD R15,0x1 *)
| 0xffffffff8161ae99 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_R15) (Word 0x1 64)) (Var R_R15)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_R15) (Word 0x1 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R15) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R15) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_R15 (BinOp OP_PLUS (Var R_R15) (Word 0x1 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_R15) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_R15) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_R15) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff8161ae9d: OR EBX,R8D *)
(* 18446744071585246877: OR EBX,R8D *)
| 0xffffffff8161ae9d => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RBX (Concat (Extract 63 32 (Var R_RBX)) (BinOp OP_OR (Extract 31 0 (Var R_RBX)) (Extract 31 0 (Var R_R8)))) $;
	Move R_RBX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RBX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RBX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RBX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RBX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff8161aea0: MOV byte ptr [R13 + RAX*0x1],BL *)
(* 18446744071585246880: MOV byte ptr [R13 + RAX*0x1],BL *)
| 0xffffffff8161aea0 => Some (5,
	Move (V_TEMP 0xa200) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa400) (BinOp OP_PLUS (Var R_R13) (Var (V_TEMP 0xa200))) $;
	Move (V_TEMP 0xd200) (Extract 7 0 (Var R_RBX)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0xa400)) (Var (V_TEMP 0xd200)) LittleE 1)
)

(* 0xffffffff8161aea5: CMP R15,0x10 *)
(* 18446744071585246885: CMP R15,0x10 *)
| 0xffffffff8161aea5 => Some (4,
	Move (V_TEMP 0x7d400) (Var R_R15) $;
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

(* 0xffffffff8161aea9: JNZ 0xffffffff8161ae6b *)
(* 18446744071585246889: JNZ 0xffffffff8161ae6b *)
| 0xffffffff8161aea9 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0xffffffff8161ae6b 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff8161aeab: POP RBX *)
(* 18446744071585246891: POP RBX *)
| 0xffffffff8161aeab => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBX (Var (V_TEMP 0xafc00))
)

(* 0xffffffff8161aeac: XOR EAX,EAX *)
(* 18446744071585246892: XOR EAX,EAX *)
| 0xffffffff8161aeac => Some (2,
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

(* 0xffffffff8161aeae: POP RBP *)
(* 18446744071585246894: POP RBP *)
| 0xffffffff8161aeae => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBP (Var (V_TEMP 0xafc00))
)

(* 0xffffffff8161aeaf: POP R12 *)
(* 18446744071585246895: POP R12 *)
| 0xffffffff8161aeaf => Some (2,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R12 (Var (V_TEMP 0xafc00))
)

(* 0xffffffff8161aeb1: POP R13 *)
(* 18446744071585246897: POP R13 *)
| 0xffffffff8161aeb1 => Some (2,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R13 (Var (V_TEMP 0xafc00))
)

(* 0xffffffff8161aeb3: POP R14 *)
(* 18446744071585246899: POP R14 *)
| 0xffffffff8161aeb3 => Some (2,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R14 (Var (V_TEMP 0xafc00))
)

(* 0xffffffff8161aeb5: POP R15 *)
(* 18446744071585246901: POP R15 *)
| 0xffffffff8161aeb5 => Some (2,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R15 (Var (V_TEMP 0xafc00))
)

(* 0xffffffff8161aeb7: RET *)
(* 18446744071585246903: RET *)
| 0xffffffff8161aeb7 => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx lk___uuid_parse_part_0_amd64.
Proof. Picinae_typecheck. Qed.
