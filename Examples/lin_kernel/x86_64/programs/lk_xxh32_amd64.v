(* Automatically generated with pcode2coq
arch: amd64
file: vmlinux-6.18.67
SHA256: 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
function: xxh32
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition lk_xxh32_amd64 : program := fun _ a => match a with

(* 0xffffffff81645700: MOV R8,RSI *)
(* 18446744071585421056: MOV R8,RSI *)
| 0xffffffff81645700 => Some (3,
	Move R_R8 (Var R_RSI)
)

(* 0xffffffff81645703: PUSH RBX *)
(* 18446744071585421059: PUSH RBX *)
| 0xffffffff81645703 => Some (1,
	Move (V_TEMP 0x4f900) (Var R_RBX) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0xffffffff81645704: ADD RSI,RDI *)
(* 18446744071585421060: ADD RSI,RDI *)
| 0xffffffff81645704 => Some (3,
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

(* 0xffffffff81645707: CMP R8,0xf *)
(* 18446744071585421063: CMP R8,0xf *)
| 0xffffffff81645707 => Some (4,
	Move (V_TEMP 0x7d400) (Var R_R8) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d400)) (Word 0xf 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d400)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0xf 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0xf 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xf 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7d600) (BinOp OP_MINUS (Var (V_TEMP 0x7d400)) (Word 0xf 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d600)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d600)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d600)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff8164570b: JBE 0xffffffff8164583e *)
(* 18446744071585421067: JBE 0xffffffff8164583e *)
| 0xffffffff8164570b => Some (6,
	Move (V_TEMP 0x25100) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25100))) (
		Jmp (Word 0xffffffff8164583e 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81645711: MOV R9D,EDX *)
(* 18446744071585421073: MOV R9D,EDX *)
| 0xffffffff81645711 => Some (3,
	Move R_R9 (Concat (Extract 63 32 (Var R_R9)) (Extract 31 0 (Var R_RDX))) $;
	Move R_R9 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R9)))
)

(* 0xffffffff81645714: LEA EAX,[RDX + 0x24234428] *)
(* 18446744071585421076: LEA EAX,[RDX + 0x24234428] *)
| 0xffffffff81645714 => Some (6,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RDX) (Word 0x24234428 64)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Extract 31 0 (Var (V_TEMP 0x9100)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0xffffffff8164571a: LEA RBX,[RSI + -0x10] *)
(* 18446744071585421082: LEA RBX,[RSI + -0x10] *)
| 0xffffffff8164571a => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0xfffffffffffffff0 64)) $;
	Move R_RBX (Var (V_TEMP 0x8f00))
)

(* 0xffffffff8164571e: LEA R11D,[RDX + -0x7a143589] *)
(* 18446744071585421086: LEA R11D,[RDX + -0x7a143589] *)
| 0xffffffff8164571e => Some (7,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RDX) (Word 0xffffffff85ebca77 64)) $;
	Move R_R11 (Concat (Extract 63 32 (Var R_R11)) (Extract 31 0 (Var (V_TEMP 0x9100)))) $;
	Move R_R11 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R11)))
)

(* 0xffffffff81645725: LEA R10D,[RDX + 0x61c8864f] *)
(* 18446744071585421093: LEA R10D,[RDX + 0x61c8864f] *)
| 0xffffffff81645725 => Some (7,
	Move (V_TEMP 0x9100) (BinOp OP_PLUS (Var R_RDX) (Word 0x61c8864f 64)) $;
	Move R_R10 (Concat (Extract 63 32 (Var R_R10)) (Extract 31 0 (Var (V_TEMP 0x9100)))) $;
	Move R_R10 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R10)))
)

(* 0xffffffff8164572c: MOV RDX,RDI *)
(* 18446744071585421100: MOV RDX,RDI *)
| 0xffffffff8164572c => Some (3,
	Move R_RDX (Var R_RDI)
)

(* 0xffffffff8164572f: IMUL ECX,dword ptr [RDX],-0x7a143589 *)
(* 18446744071585421103: IMUL ECX,dword ptr [RDX],-0x7a143589 *)
| 0xffffffff8164572f => Some (6,
	Move (V_TEMP 0x23d00) (Load (Var V_MEM64) (Var R_RDX) LittleE 4) $;
	Move (V_TEMP 0x98b00) (Cast CAST_SIGNED 64 (Var (V_TEMP 0x23d00))) $;
	Move (V_TEMP 0x98c00) (Cast CAST_SIGNED 64 (Word 0x85ebca77 32)) $;
	Move (V_TEMP 0x98e00) (BinOp OP_TIMES (Var (V_TEMP 0x98b00)) (Var (V_TEMP 0x98c00))) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Extract 31 0 (Var (V_TEMP 0x98e00)))) $;
	Move (V_TEMP 0x99100) (Extract 63 32 (Var (V_TEMP 0x98e00))) $;
	Move (V_TEMP 0x5a200) (Cast CAST_SIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5a200)) (Var (V_TEMP 0x98e00))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0xffffffff81645735: ADD RDX,0x10 *)
(* 18446744071585421109: ADD RDX,0x10 *)
| 0xffffffff81645735 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDX) (Word 0x10 64)) (Var R_RDX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDX) (Word 0x10 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x10 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDX (BinOp OP_PLUS (Var R_RDX) (Word 0x10 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81645739: ADD EAX,ECX *)
(* 18446744071585421113: ADD EAX,ECX *)
| 0xffffffff81645739 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX))) (Extract 31 0 (Var R_RAX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RCX)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff8164573b: IMUL ECX,dword ptr [RDX + -0xc],-0x7a143589 *)
(* 18446744071585421115: IMUL ECX,dword ptr [RDX + -0xc],-0x7a143589 *)
| 0xffffffff8164573b => Some (7,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0xfffffffffffffff4 64)) $;
	Move (V_TEMP 0x23d00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 4) $;
	Move (V_TEMP 0x98b00) (Cast CAST_SIGNED 64 (Var (V_TEMP 0x23d00))) $;
	Move (V_TEMP 0x98c00) (Cast CAST_SIGNED 64 (Word 0x85ebca77 32)) $;
	Move (V_TEMP 0x98e00) (BinOp OP_TIMES (Var (V_TEMP 0x98b00)) (Var (V_TEMP 0x98c00))) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Extract 31 0 (Var (V_TEMP 0x98e00)))) $;
	Move (V_TEMP 0x99100) (Extract 63 32 (Var (V_TEMP 0x98e00))) $;
	Move (V_TEMP 0x5a200) (Cast CAST_SIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5a200)) (Var (V_TEMP 0x98e00))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0xffffffff81645742: ROL EAX,0xd *)
(* 18446744071585421122: ROL EAX,0xd *)
| 0xffffffff81645742 => Some (3,
	Move (V_TEMP 0xcc000) (BinOp OP_AND (Word 0xd 32) (Word 0x1f 32)) $;
	Move (V_TEMP 0xcc100) (BinOp OP_LSHIFT (Extract 31 0 (Var R_RAX)) (Var (V_TEMP 0xcc000))) $;
	Move (V_TEMP 0xcc200) (BinOp OP_MINUS (Word 0x20 32) (Var (V_TEMP 0xcc000))) $;
	Move (V_TEMP 0xcc300) (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Var (V_TEMP 0xcc200))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_OR (Var (V_TEMP 0xcc100)) (Var (V_TEMP 0xcc300)))) $;
	Move (V_TEMP 0x5a600) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xcc000)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5a700) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5a900) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5a700)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5aa00) (BinOp OP_XOR (Var (V_TEMP 0x5a600)) (Word 1 8)) $;
	Move (V_TEMP 0x5ab00) (BinOp OP_AND (Var (V_TEMP 0x5aa00)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5ac00) (BinOp OP_AND (Var (V_TEMP 0x5a600)) (Var (V_TEMP 0x5a900))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5ab00)) (Var (V_TEMP 0x5ac00)))) $;
	Move (V_TEMP 0x5af00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xcc000)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5b000) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5b200) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Var (V_TEMP 0x5b000))) $;
	Move (V_TEMP 0x5b300) (BinOp OP_XOR (Var (V_TEMP 0x5af00)) (Word 1 8)) $;
	Move (V_TEMP 0x5b400) (BinOp OP_AND (Var (V_TEMP 0x5b300)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5b500) (BinOp OP_AND (Var (V_TEMP 0x5af00)) (Var (V_TEMP 0x5b200))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5b400)) (Var (V_TEMP 0x5b500)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0xffffffff81645745: IMUL EAX,EAX,-0x61c8864f *)
(* 18446744071585421125: IMUL EAX,EAX,-0x61c8864f *)
| 0xffffffff81645745 => Some (6,
	Move (V_TEMP 0x98b00) (Cast CAST_SIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move (V_TEMP 0x98c00) (Cast CAST_SIGNED 64 (Word 0x9e3779b1 32)) $;
	Move (V_TEMP 0x98e00) (BinOp OP_TIMES (Var (V_TEMP 0x98b00)) (Var (V_TEMP 0x98c00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Extract 31 0 (Var (V_TEMP 0x98e00)))) $;
	Move (V_TEMP 0x99100) (Extract 63 32 (Var (V_TEMP 0x98e00))) $;
	Move (V_TEMP 0x5a200) (Cast CAST_SIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5a200)) (Var (V_TEMP 0x98e00))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0xffffffff8164574b: ADD ECX,R11D *)
(* 18446744071585421131: ADD ECX,R11D *)
| 0xffffffff8164574b => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_RCX)) (Extract 31 0 (Var R_R11))) (Extract 31 0 (Var R_RCX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RCX)) (Extract 31 0 (Var R_R11))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_R11)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RCX)) (Extract 31 0 (Var R_R11)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff8164574e: ROL ECX,0xd *)
(* 18446744071585421134: ROL ECX,0xd *)
| 0xffffffff8164574e => Some (3,
	Move (V_TEMP 0xcc000) (BinOp OP_AND (Word 0xd 32) (Word 0x1f 32)) $;
	Move (V_TEMP 0xcc100) (BinOp OP_LSHIFT (Extract 31 0 (Var R_RCX)) (Var (V_TEMP 0xcc000))) $;
	Move (V_TEMP 0xcc200) (BinOp OP_MINUS (Word 0x20 32) (Var (V_TEMP 0xcc000))) $;
	Move (V_TEMP 0xcc300) (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Var (V_TEMP 0xcc200))) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_OR (Var (V_TEMP 0xcc100)) (Var (V_TEMP 0xcc300)))) $;
	Move (V_TEMP 0x5a600) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xcc000)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5a700) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5a900) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5a700)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5aa00) (BinOp OP_XOR (Var (V_TEMP 0x5a600)) (Word 1 8)) $;
	Move (V_TEMP 0x5ab00) (BinOp OP_AND (Var (V_TEMP 0x5aa00)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5ac00) (BinOp OP_AND (Var (V_TEMP 0x5a600)) (Var (V_TEMP 0x5a900))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5ab00)) (Var (V_TEMP 0x5ac00)))) $;
	Move (V_TEMP 0x5af00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xcc000)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5b000) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5b200) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Var (V_TEMP 0x5b000))) $;
	Move (V_TEMP 0x5b300) (BinOp OP_XOR (Var (V_TEMP 0x5af00)) (Word 1 8)) $;
	Move (V_TEMP 0x5b400) (BinOp OP_AND (Var (V_TEMP 0x5b300)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5b500) (BinOp OP_AND (Var (V_TEMP 0x5af00)) (Var (V_TEMP 0x5b200))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5b400)) (Var (V_TEMP 0x5b500)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0xffffffff81645751: IMUL R11D,ECX,-0x61c8864f *)
(* 18446744071585421137: IMUL R11D,ECX,-0x61c8864f *)
| 0xffffffff81645751 => Some (7,
	Move (V_TEMP 0x98b00) (Cast CAST_SIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move (V_TEMP 0x98c00) (Cast CAST_SIGNED 64 (Word 0x9e3779b1 32)) $;
	Move (V_TEMP 0x98e00) (BinOp OP_TIMES (Var (V_TEMP 0x98b00)) (Var (V_TEMP 0x98c00))) $;
	Move R_R11 (Concat (Extract 63 32 (Var R_R11)) (Extract 31 0 (Var (V_TEMP 0x98e00)))) $;
	Move (V_TEMP 0x99100) (Extract 63 32 (Var (V_TEMP 0x98e00))) $;
	Move (V_TEMP 0x5a200) (Cast CAST_SIGNED 64 (Extract 31 0 (Var R_R11))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5a200)) (Var (V_TEMP 0x98e00))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_R11 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R11)))
)

(* 0xffffffff81645758: IMUL ECX,dword ptr [RDX + -0x8],-0x7a143589 *)
(* 18446744071585421144: IMUL ECX,dword ptr [RDX + -0x8],-0x7a143589 *)
| 0xffffffff81645758 => Some (7,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0xfffffffffffffff8 64)) $;
	Move (V_TEMP 0x23d00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 4) $;
	Move (V_TEMP 0x98b00) (Cast CAST_SIGNED 64 (Var (V_TEMP 0x23d00))) $;
	Move (V_TEMP 0x98c00) (Cast CAST_SIGNED 64 (Word 0x85ebca77 32)) $;
	Move (V_TEMP 0x98e00) (BinOp OP_TIMES (Var (V_TEMP 0x98b00)) (Var (V_TEMP 0x98c00))) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Extract 31 0 (Var (V_TEMP 0x98e00)))) $;
	Move (V_TEMP 0x99100) (Extract 63 32 (Var (V_TEMP 0x98e00))) $;
	Move (V_TEMP 0x5a200) (Cast CAST_SIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5a200)) (Var (V_TEMP 0x98e00))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0xffffffff8164575f: ADD ECX,R9D *)
(* 18446744071585421151: ADD ECX,R9D *)
| 0xffffffff8164575f => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_RCX)) (Extract 31 0 (Var R_R9))) (Extract 31 0 (Var R_RCX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RCX)) (Extract 31 0 (Var R_R9))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_R9)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RCX)) (Extract 31 0 (Var R_R9)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81645762: ROL ECX,0xd *)
(* 18446744071585421154: ROL ECX,0xd *)
| 0xffffffff81645762 => Some (3,
	Move (V_TEMP 0xcc000) (BinOp OP_AND (Word 0xd 32) (Word 0x1f 32)) $;
	Move (V_TEMP 0xcc100) (BinOp OP_LSHIFT (Extract 31 0 (Var R_RCX)) (Var (V_TEMP 0xcc000))) $;
	Move (V_TEMP 0xcc200) (BinOp OP_MINUS (Word 0x20 32) (Var (V_TEMP 0xcc000))) $;
	Move (V_TEMP 0xcc300) (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Var (V_TEMP 0xcc200))) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_OR (Var (V_TEMP 0xcc100)) (Var (V_TEMP 0xcc300)))) $;
	Move (V_TEMP 0x5a600) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xcc000)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5a700) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5a900) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5a700)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5aa00) (BinOp OP_XOR (Var (V_TEMP 0x5a600)) (Word 1 8)) $;
	Move (V_TEMP 0x5ab00) (BinOp OP_AND (Var (V_TEMP 0x5aa00)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5ac00) (BinOp OP_AND (Var (V_TEMP 0x5a600)) (Var (V_TEMP 0x5a900))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5ab00)) (Var (V_TEMP 0x5ac00)))) $;
	Move (V_TEMP 0x5af00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xcc000)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5b000) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5b200) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Var (V_TEMP 0x5b000))) $;
	Move (V_TEMP 0x5b300) (BinOp OP_XOR (Var (V_TEMP 0x5af00)) (Word 1 8)) $;
	Move (V_TEMP 0x5b400) (BinOp OP_AND (Var (V_TEMP 0x5b300)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5b500) (BinOp OP_AND (Var (V_TEMP 0x5af00)) (Var (V_TEMP 0x5b200))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5b400)) (Var (V_TEMP 0x5b500)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0xffffffff81645765: IMUL R9D,ECX,-0x61c8864f *)
(* 18446744071585421157: IMUL R9D,ECX,-0x61c8864f *)
| 0xffffffff81645765 => Some (7,
	Move (V_TEMP 0x98b00) (Cast CAST_SIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move (V_TEMP 0x98c00) (Cast CAST_SIGNED 64 (Word 0x9e3779b1 32)) $;
	Move (V_TEMP 0x98e00) (BinOp OP_TIMES (Var (V_TEMP 0x98b00)) (Var (V_TEMP 0x98c00))) $;
	Move R_R9 (Concat (Extract 63 32 (Var R_R9)) (Extract 31 0 (Var (V_TEMP 0x98e00)))) $;
	Move (V_TEMP 0x99100) (Extract 63 32 (Var (V_TEMP 0x98e00))) $;
	Move (V_TEMP 0x5a200) (Cast CAST_SIGNED 64 (Extract 31 0 (Var R_R9))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5a200)) (Var (V_TEMP 0x98e00))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_R9 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R9)))
)

(* 0xffffffff8164576c: IMUL ECX,dword ptr [RDX + -0x4],-0x7a143589 *)
(* 18446744071585421164: IMUL ECX,dword ptr [RDX + -0x4],-0x7a143589 *)
| 0xffffffff8164576c => Some (7,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0xfffffffffffffffc 64)) $;
	Move (V_TEMP 0x23d00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 4) $;
	Move (V_TEMP 0x98b00) (Cast CAST_SIGNED 64 (Var (V_TEMP 0x23d00))) $;
	Move (V_TEMP 0x98c00) (Cast CAST_SIGNED 64 (Word 0x85ebca77 32)) $;
	Move (V_TEMP 0x98e00) (BinOp OP_TIMES (Var (V_TEMP 0x98b00)) (Var (V_TEMP 0x98c00))) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Extract 31 0 (Var (V_TEMP 0x98e00)))) $;
	Move (V_TEMP 0x99100) (Extract 63 32 (Var (V_TEMP 0x98e00))) $;
	Move (V_TEMP 0x5a200) (Cast CAST_SIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5a200)) (Var (V_TEMP 0x98e00))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0xffffffff81645773: ADD ECX,R10D *)
(* 18446744071585421171: ADD ECX,R10D *)
| 0xffffffff81645773 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_RCX)) (Extract 31 0 (Var R_R10))) (Extract 31 0 (Var R_RCX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RCX)) (Extract 31 0 (Var R_R10))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_R10)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RCX)) (Extract 31 0 (Var R_R10)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81645776: ROL ECX,0xd *)
(* 18446744071585421174: ROL ECX,0xd *)
| 0xffffffff81645776 => Some (3,
	Move (V_TEMP 0xcc000) (BinOp OP_AND (Word 0xd 32) (Word 0x1f 32)) $;
	Move (V_TEMP 0xcc100) (BinOp OP_LSHIFT (Extract 31 0 (Var R_RCX)) (Var (V_TEMP 0xcc000))) $;
	Move (V_TEMP 0xcc200) (BinOp OP_MINUS (Word 0x20 32) (Var (V_TEMP 0xcc000))) $;
	Move (V_TEMP 0xcc300) (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Var (V_TEMP 0xcc200))) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_OR (Var (V_TEMP 0xcc100)) (Var (V_TEMP 0xcc300)))) $;
	Move (V_TEMP 0x5a600) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xcc000)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5a700) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5a900) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5a700)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5aa00) (BinOp OP_XOR (Var (V_TEMP 0x5a600)) (Word 1 8)) $;
	Move (V_TEMP 0x5ab00) (BinOp OP_AND (Var (V_TEMP 0x5aa00)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5ac00) (BinOp OP_AND (Var (V_TEMP 0x5a600)) (Var (V_TEMP 0x5a900))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5ab00)) (Var (V_TEMP 0x5ac00)))) $;
	Move (V_TEMP 0x5af00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xcc000)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5b000) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5b200) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Var (V_TEMP 0x5b000))) $;
	Move (V_TEMP 0x5b300) (BinOp OP_XOR (Var (V_TEMP 0x5af00)) (Word 1 8)) $;
	Move (V_TEMP 0x5b400) (BinOp OP_AND (Var (V_TEMP 0x5b300)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5b500) (BinOp OP_AND (Var (V_TEMP 0x5af00)) (Var (V_TEMP 0x5b200))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5b400)) (Var (V_TEMP 0x5b500)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0xffffffff81645779: IMUL R10D,ECX,-0x61c8864f *)
(* 18446744071585421177: IMUL R10D,ECX,-0x61c8864f *)
| 0xffffffff81645779 => Some (7,
	Move (V_TEMP 0x98b00) (Cast CAST_SIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move (V_TEMP 0x98c00) (Cast CAST_SIGNED 64 (Word 0x9e3779b1 32)) $;
	Move (V_TEMP 0x98e00) (BinOp OP_TIMES (Var (V_TEMP 0x98b00)) (Var (V_TEMP 0x98c00))) $;
	Move R_R10 (Concat (Extract 63 32 (Var R_R10)) (Extract 31 0 (Var (V_TEMP 0x98e00)))) $;
	Move (V_TEMP 0x99100) (Extract 63 32 (Var (V_TEMP 0x98e00))) $;
	Move (V_TEMP 0x5a200) (Cast CAST_SIGNED 64 (Extract 31 0 (Var R_R10))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5a200)) (Var (V_TEMP 0x98e00))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_R10 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R10)))
)

(* 0xffffffff81645780: CMP RBX,RDX *)
(* 18446744071585421184: CMP RBX,RDX *)
| 0xffffffff81645780 => Some (3,
	Move (V_TEMP 0x7e000) (Var R_RBX) $;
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

(* 0xffffffff81645783: JNC 0xffffffff8164572f *)
(* 18446744071585421187: JNC 0xffffffff8164572f *)
| 0xffffffff81645783 => Some (2,
	Move (V_TEMP 0x24d00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24d00))) (
		Jmp (Word 0xffffffff8164572f 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81645785: LEA RDX,[R8 + -0x10] *)
(* 18446744071585421189: LEA RDX,[R8 + -0x10] *)
| 0xffffffff81645785 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_R8) (Word 0xfffffffffffffff0 64)) $;
	Move R_RDX (Var (V_TEMP 0x8f00))
)

(* 0xffffffff81645789: LEA RCX,[RDI + 0x1] *)
(* 18446744071585421193: LEA RCX,[RDI + 0x1] *)
| 0xffffffff81645789 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x1 64)) $;
	Move R_RCX (Var (V_TEMP 0x8f00))
)

(* 0xffffffff8164578d: AND RDX,-0x10 *)
(* 18446744071585421197: AND RDX,-0x10 *)
| 0xffffffff8164578d => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RDX (BinOp OP_AND (Var R_RDX) (Word 0xfffffffffffffff0 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81645791: LEA RBX,[RSI + -0xf] *)
(* 18446744071585421201: LEA RBX,[RSI + -0xf] *)
| 0xffffffff81645791 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0xfffffffffffffff1 64)) $;
	Move R_RBX (Var (V_TEMP 0x8f00))
)

(* 0xffffffff81645795: ADD RDX,0x10 *)
(* 18446744071585421205: ADD RDX,0x10 *)
| 0xffffffff81645795 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDX) (Word 0x10 64)) (Var R_RDX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDX) (Word 0x10 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x10 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDX (BinOp OP_PLUS (Var R_RDX) (Word 0x10 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81645799: CMP RBX,RCX *)
(* 18446744071585421209: CMP RBX,RCX *)
| 0xffffffff81645799 => Some (3,
	Move (V_TEMP 0x7e000) (Var R_RBX) $;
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

(* 0xffffffff8164579c: MOV ECX,0x10 *)
(* 18446744071585421212: MOV ECX,0x10 *)
| 0xffffffff8164579c => Some (5,
	Move R_RCX (Word 0x10 64)
)

(* 0xffffffff816457a1: CMOVC RDX,RCX *)
(* 18446744071585421217: CMOVC RDX,RCX *)
| 0xffffffff816457a1 => Some (4,
	Move (V_TEMP 0x7b800) (Var R_RCX) $;
	Move (V_TEMP 0x7b900) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x7b900))) (
		Jmp (Word 0xffffffff816457a5 64)
	) (* else *) (
		Nop
	) $;
	Move R_RDX (Var (V_TEMP 0x7b800))
)

(* 0xffffffff816457a5: ROL EAX,0x1 *)
(* 18446744071585421221: ROL EAX,0x1 *)
| 0xffffffff816457a5 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0xcb400) (BinOp OP_LSHIFT (Extract 31 0 (Var R_RAX)) (Word 0x1 32)) $;
	Move (V_TEMP 0xcb500) (Cast CAST_UNSIGNED 32 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_OR (Var (V_TEMP 0xcb400)) (Var (V_TEMP 0xcb500)))) $;
	Move (V_TEMP 0xcb700) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Var (V_TEMP 0xcb700)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0xffffffff816457a7: ROL R11D,0x7 *)
(* 18446744071585421223: ROL R11D,0x7 *)
| 0xffffffff816457a7 => Some (4,
	Move (V_TEMP 0xcc000) (BinOp OP_AND (Word 0x7 32) (Word 0x1f 32)) $;
	Move (V_TEMP 0xcc100) (BinOp OP_LSHIFT (Extract 31 0 (Var R_R11)) (Var (V_TEMP 0xcc000))) $;
	Move (V_TEMP 0xcc200) (BinOp OP_MINUS (Word 0x20 32) (Var (V_TEMP 0xcc000))) $;
	Move (V_TEMP 0xcc300) (BinOp OP_RSHIFT (Extract 31 0 (Var R_R11)) (Var (V_TEMP 0xcc200))) $;
	Move R_R11 (Concat (Extract 63 32 (Var R_R11)) (BinOp OP_OR (Var (V_TEMP 0xcc100)) (Var (V_TEMP 0xcc300)))) $;
	Move (V_TEMP 0x5a600) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xcc000)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5a700) (BinOp OP_AND (Extract 31 0 (Var R_R11)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5a900) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5a700)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5aa00) (BinOp OP_XOR (Var (V_TEMP 0x5a600)) (Word 1 8)) $;
	Move (V_TEMP 0x5ab00) (BinOp OP_AND (Var (V_TEMP 0x5aa00)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5ac00) (BinOp OP_AND (Var (V_TEMP 0x5a600)) (Var (V_TEMP 0x5a900))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5ab00)) (Var (V_TEMP 0x5ac00)))) $;
	Move (V_TEMP 0x5af00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xcc000)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5b000) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_R11)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5b200) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Var (V_TEMP 0x5b000))) $;
	Move (V_TEMP 0x5b300) (BinOp OP_XOR (Var (V_TEMP 0x5af00)) (Word 1 8)) $;
	Move (V_TEMP 0x5b400) (BinOp OP_AND (Var (V_TEMP 0x5b300)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5b500) (BinOp OP_AND (Var (V_TEMP 0x5af00)) (Var (V_TEMP 0x5b200))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5b400)) (Var (V_TEMP 0x5b500)))) $;
	Move R_R11 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R11)))
)

(* 0xffffffff816457ab: ROL R9D,0xc *)
(* 18446744071585421227: ROL R9D,0xc *)
| 0xffffffff816457ab => Some (4,
	Move (V_TEMP 0xcc000) (BinOp OP_AND (Word 0xc 32) (Word 0x1f 32)) $;
	Move (V_TEMP 0xcc100) (BinOp OP_LSHIFT (Extract 31 0 (Var R_R9)) (Var (V_TEMP 0xcc000))) $;
	Move (V_TEMP 0xcc200) (BinOp OP_MINUS (Word 0x20 32) (Var (V_TEMP 0xcc000))) $;
	Move (V_TEMP 0xcc300) (BinOp OP_RSHIFT (Extract 31 0 (Var R_R9)) (Var (V_TEMP 0xcc200))) $;
	Move R_R9 (Concat (Extract 63 32 (Var R_R9)) (BinOp OP_OR (Var (V_TEMP 0xcc100)) (Var (V_TEMP 0xcc300)))) $;
	Move (V_TEMP 0x5a600) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xcc000)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5a700) (BinOp OP_AND (Extract 31 0 (Var R_R9)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5a900) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5a700)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5aa00) (BinOp OP_XOR (Var (V_TEMP 0x5a600)) (Word 1 8)) $;
	Move (V_TEMP 0x5ab00) (BinOp OP_AND (Var (V_TEMP 0x5aa00)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5ac00) (BinOp OP_AND (Var (V_TEMP 0x5a600)) (Var (V_TEMP 0x5a900))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5ab00)) (Var (V_TEMP 0x5ac00)))) $;
	Move (V_TEMP 0x5af00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xcc000)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5b000) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_R9)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5b200) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Var (V_TEMP 0x5b000))) $;
	Move (V_TEMP 0x5b300) (BinOp OP_XOR (Var (V_TEMP 0x5af00)) (Word 1 8)) $;
	Move (V_TEMP 0x5b400) (BinOp OP_AND (Var (V_TEMP 0x5b300)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5b500) (BinOp OP_AND (Var (V_TEMP 0x5af00)) (Var (V_TEMP 0x5b200))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5b400)) (Var (V_TEMP 0x5b500)))) $;
	Move R_R9 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R9)))
)

(* 0xffffffff816457af: ADD RDI,RDX *)
(* 18446744071585421231: ADD RDI,RDX *)
| 0xffffffff816457af => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDI) (Var R_RDX)) (Var R_RDI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDI) (Var R_RDX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_PLUS (Var R_RDI) (Var R_RDX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff816457b2: LEA EDX,[RAX + R11*0x1] *)
(* 18446744071585421234: LEA EDX,[RAX + R11*0x1] *)
| 0xffffffff816457b2 => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_R11) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RAX) (Var (V_TEMP 0x9300))) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (Extract 31 0 (Var (V_TEMP 0x9500)))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX)))
)

(* 0xffffffff816457b6: ROR R10D,0xe *)
(* 18446744071585421238: ROR R10D,0xe *)
| 0xffffffff816457b6 => Some (4,
	Move (V_TEMP 0xd1800) (BinOp OP_AND (Word 0xe 32) (Word 0x1f 32)) $;
	Move (V_TEMP 0xd1900) (BinOp OP_RSHIFT (Extract 31 0 (Var R_R10)) (Var (V_TEMP 0xd1800))) $;
	Move (V_TEMP 0xd1a00) (BinOp OP_MINUS (Word 0x20 32) (Var (V_TEMP 0xd1800))) $;
	Move (V_TEMP 0xd1b00) (BinOp OP_LSHIFT (Extract 31 0 (Var R_R10)) (Var (V_TEMP 0xd1a00))) $;
	Move R_R10 (Concat (Extract 63 32 (Var R_R10)) (BinOp OP_OR (Var (V_TEMP 0xd1900)) (Var (V_TEMP 0xd1b00)))) $;
	Move (V_TEMP 0x5b800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xd1800)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5ba00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_R10)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5bb00) (BinOp OP_XOR (Var (V_TEMP 0x5b800)) (Word 1 8)) $;
	Move (V_TEMP 0x5bc00) (BinOp OP_AND (Var (V_TEMP 0x5bb00)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5bd00) (BinOp OP_AND (Var (V_TEMP 0x5b800)) (Var (V_TEMP 0x5ba00))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5bc00)) (Var (V_TEMP 0x5bd00)))) $;
	Move (V_TEMP 0x5c000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xd1800)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5c100) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_R10)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5c200) (BinOp OP_LSHIFT (Extract 31 0 (Var R_R10)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5c300) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x5c200)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5c500) (BinOp OP_XOR (Var (V_TEMP 0x5c100)) (Var (V_TEMP 0x5c300))) $;
	Move (V_TEMP 0x5c600) (BinOp OP_XOR (Var (V_TEMP 0x5c000)) (Word 1 8)) $;
	Move (V_TEMP 0x5c700) (BinOp OP_AND (Var (V_TEMP 0x5c600)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5c800) (BinOp OP_AND (Var (V_TEMP 0x5c000)) (Var (V_TEMP 0x5c500))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5c700)) (Var (V_TEMP 0x5c800)))) $;
	Move R_R10 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R10)))
)

(* 0xffffffff816457ba: ADD EDX,R9D *)
(* 18446744071585421242: ADD EDX,R9D *)
| 0xffffffff816457ba => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_RDX)) (Extract 31 0 (Var R_R9))) (Extract 31 0 (Var R_RDX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RDX)) (Extract 31 0 (Var R_R9))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_R9)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RDX)) (Extract 31 0 (Var R_R9)))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RDX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff816457bd: ADD EDX,R10D *)
(* 18446744071585421245: ADD EDX,R10D *)
| 0xffffffff816457bd => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_RDX)) (Extract 31 0 (Var R_R10))) (Extract 31 0 (Var R_RDX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RDX)) (Extract 31 0 (Var R_R10))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_R10)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RDX)) (Extract 31 0 (Var R_R10)))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RDX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff816457c0: ADD EDX,R8D *)
(* 18446744071585421248: ADD EDX,R8D *)
| 0xffffffff816457c0 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_RDX)) (Extract 31 0 (Var R_R8))) (Extract 31 0 (Var R_RDX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RDX)) (Extract 31 0 (Var R_R8))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_R8)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RDX)) (Extract 31 0 (Var R_R8)))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RDX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff816457c3: LEA R8,[RDI + 0x4] *)
(* 18446744071585421251: LEA R8,[RDI + 0x4] *)
| 0xffffffff816457c3 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x4 64)) $;
	Move R_R8 (Var (V_TEMP 0x8f00))
)

(* 0xffffffff816457c7: CMP RSI,R8 *)
(* 18446744071585421255: CMP RSI,R8 *)
| 0xffffffff816457c7 => Some (3,
	Move (V_TEMP 0x7e000) (Var R_RSI) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7e000)) (Var R_R8)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e000)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_R8)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_R8)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R8) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7e200) (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_R8)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e200)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff816457ca: JC 0xffffffff816457f9 *)
(* 18446744071585421258: JC 0xffffffff816457f9 *)
| 0xffffffff816457ca => Some (2,
	If (Var R_CF) (
		Jmp (Word 0xffffffff816457f9 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff816457cc: MOV RCX,R8 *)
(* 18446744071585421260: MOV RCX,R8 *)
| 0xffffffff816457cc => Some (3,
	Move R_RCX (Var R_R8)
)

(* 0xffffffff816457cf: IMUL EAX,dword ptr [RCX + -0x4],-0x3d4d51c3 *)
(* 18446744071585421263: IMUL EAX,dword ptr [RCX + -0x4],-0x3d4d51c3 *)
| 0xffffffff816457cf => Some (7,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RCX) (Word 0xfffffffffffffffc 64)) $;
	Move (V_TEMP 0x23d00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 4) $;
	Move (V_TEMP 0x98b00) (Cast CAST_SIGNED 64 (Var (V_TEMP 0x23d00))) $;
	Move (V_TEMP 0x98c00) (Cast CAST_SIGNED 64 (Word 0xc2b2ae3d 32)) $;
	Move (V_TEMP 0x98e00) (BinOp OP_TIMES (Var (V_TEMP 0x98b00)) (Var (V_TEMP 0x98c00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Extract 31 0 (Var (V_TEMP 0x98e00)))) $;
	Move (V_TEMP 0x99100) (Extract 63 32 (Var (V_TEMP 0x98e00))) $;
	Move (V_TEMP 0x5a200) (Cast CAST_SIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5a200)) (Var (V_TEMP 0x98e00))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0xffffffff816457d6: ADD RCX,0x4 *)
(* 18446744071585421270: ADD RCX,0x4 *)
| 0xffffffff816457d6 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RCX) (Word 0x4 64)) (Var R_RCX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RCX) (Word 0x4 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x4 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RCX (BinOp OP_PLUS (Var R_RCX) (Word 0x4 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff816457da: ADD EAX,EDX *)
(* 18446744071585421274: ADD EAX,EDX *)
| 0xffffffff816457da => Some (2,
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

(* 0xffffffff816457dc: ROR EAX,0xf *)
(* 18446744071585421276: ROR EAX,0xf *)
| 0xffffffff816457dc => Some (3,
	Move (V_TEMP 0xd1800) (BinOp OP_AND (Word 0xf 32) (Word 0x1f 32)) $;
	Move (V_TEMP 0xd1900) (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Var (V_TEMP 0xd1800))) $;
	Move (V_TEMP 0xd1a00) (BinOp OP_MINUS (Word 0x20 32) (Var (V_TEMP 0xd1800))) $;
	Move (V_TEMP 0xd1b00) (BinOp OP_LSHIFT (Extract 31 0 (Var R_RAX)) (Var (V_TEMP 0xd1a00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_OR (Var (V_TEMP 0xd1900)) (Var (V_TEMP 0xd1b00)))) $;
	Move (V_TEMP 0x5b800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xd1800)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5ba00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5bb00) (BinOp OP_XOR (Var (V_TEMP 0x5b800)) (Word 1 8)) $;
	Move (V_TEMP 0x5bc00) (BinOp OP_AND (Var (V_TEMP 0x5bb00)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5bd00) (BinOp OP_AND (Var (V_TEMP 0x5b800)) (Var (V_TEMP 0x5ba00))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5bc00)) (Var (V_TEMP 0x5bd00)))) $;
	Move (V_TEMP 0x5c000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xd1800)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5c100) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5c200) (BinOp OP_LSHIFT (Extract 31 0 (Var R_RAX)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5c300) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x5c200)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5c500) (BinOp OP_XOR (Var (V_TEMP 0x5c100)) (Var (V_TEMP 0x5c300))) $;
	Move (V_TEMP 0x5c600) (BinOp OP_XOR (Var (V_TEMP 0x5c000)) (Word 1 8)) $;
	Move (V_TEMP 0x5c700) (BinOp OP_AND (Var (V_TEMP 0x5c600)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5c800) (BinOp OP_AND (Var (V_TEMP 0x5c000)) (Var (V_TEMP 0x5c500))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5c700)) (Var (V_TEMP 0x5c800)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0xffffffff816457df: IMUL EDX,EAX,0x27d4eb2f *)
(* 18446744071585421279: IMUL EDX,EAX,0x27d4eb2f *)
| 0xffffffff816457df => Some (6,
	Move (V_TEMP 0x98b00) (Cast CAST_SIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move (V_TEMP 0x98c00) (Cast CAST_SIGNED 64 (Word 0x27d4eb2f 32)) $;
	Move (V_TEMP 0x98e00) (BinOp OP_TIMES (Var (V_TEMP 0x98b00)) (Var (V_TEMP 0x98c00))) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (Extract 31 0 (Var (V_TEMP 0x98e00)))) $;
	Move (V_TEMP 0x99100) (Extract 63 32 (Var (V_TEMP 0x98e00))) $;
	Move (V_TEMP 0x5a200) (Cast CAST_SIGNED 64 (Extract 31 0 (Var R_RDX))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5a200)) (Var (V_TEMP 0x98e00))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX)))
)

(* 0xffffffff816457e5: CMP RCX,RSI *)
(* 18446744071585421285: CMP RCX,RSI *)
| 0xffffffff816457e5 => Some (3,
	Move (V_TEMP 0x7e000) (Var R_RCX) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7e000)) (Var R_RSI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e000)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RSI)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RSI)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7e200) (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RSI)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e200)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff816457e8: JBE 0xffffffff816457cf *)
(* 18446744071585421288: JBE 0xffffffff816457cf *)
| 0xffffffff816457e8 => Some (2,
	Move (V_TEMP 0x25100) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25100))) (
		Jmp (Word 0xffffffff816457cf 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff816457ea: LEA RAX,[RSI + -0x4] *)
(* 18446744071585421290: LEA RAX,[RSI + -0x4] *)
| 0xffffffff816457ea => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0xfffffffffffffffc 64)) $;
	Move R_RAX (Var (V_TEMP 0x8f00))
)

(* 0xffffffff816457ee: SUB RAX,RDI *)
(* 18446744071585421294: SUB RAX,RDI *)
| 0xffffffff816457ee => Some (3,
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

(* 0xffffffff816457f1: AND RAX,-0x4 *)
(* 18446744071585421297: AND RAX,-0x4 *)
| 0xffffffff816457f1 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (BinOp OP_AND (Var R_RAX) (Word 0xfffffffffffffffc 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff816457f5: LEA RDI,[R8 + RAX*0x1] *)
(* 18446744071585421301: LEA RDI,[R8 + RAX*0x1] *)
| 0xffffffff816457f5 => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_R8) (Var (V_TEMP 0x9300))) $;
	Move R_RDI (Var (V_TEMP 0x9500))
)

(* 0xffffffff816457f9: CMP RSI,RDI *)
(* 18446744071585421305: CMP RSI,RDI *)
| 0xffffffff816457f9 => Some (3,
	Move (V_TEMP 0x7e000) (Var R_RSI) $;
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

(* 0xffffffff816457fc: JBE 0xffffffff8164581b *)
(* 18446744071585421308: JBE 0xffffffff8164581b *)
| 0xffffffff816457fc => Some (2,
	Move (V_TEMP 0x25100) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25100))) (
		Jmp (Word 0xffffffff8164581b 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff816457fe: MOVZX EAX,byte ptr [RDI] *)
(* 18446744071585421310: MOVZX EAX,byte ptr [RDI] *)
| 0xffffffff816457fe => Some (3,
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var R_RDI) LittleE 1) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0xffffffff81645801: ADD RDI,0x1 *)
(* 18446744071585421313: ADD RDI,0x1 *)
| 0xffffffff81645801 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDI) (Word 0x1 64)) (Var R_RDI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDI) (Word 0x1 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_PLUS (Var R_RDI) (Word 0x1 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81645805: IMUL EAX,EAX,0x165667b1 *)
(* 18446744071585421317: IMUL EAX,EAX,0x165667b1 *)
| 0xffffffff81645805 => Some (6,
	Move (V_TEMP 0x98b00) (Cast CAST_SIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move (V_TEMP 0x98c00) (Cast CAST_SIGNED 64 (Word 0x165667b1 32)) $;
	Move (V_TEMP 0x98e00) (BinOp OP_TIMES (Var (V_TEMP 0x98b00)) (Var (V_TEMP 0x98c00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Extract 31 0 (Var (V_TEMP 0x98e00)))) $;
	Move (V_TEMP 0x99100) (Extract 63 32 (Var (V_TEMP 0x98e00))) $;
	Move (V_TEMP 0x5a200) (Cast CAST_SIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5a200)) (Var (V_TEMP 0x98e00))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0xffffffff8164580b: ADD EAX,EDX *)
(* 18446744071585421323: ADD EAX,EDX *)
| 0xffffffff8164580b => Some (2,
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

(* 0xffffffff8164580d: ROL EAX,0xb *)
(* 18446744071585421325: ROL EAX,0xb *)
| 0xffffffff8164580d => Some (3,
	Move (V_TEMP 0xcc000) (BinOp OP_AND (Word 0xb 32) (Word 0x1f 32)) $;
	Move (V_TEMP 0xcc100) (BinOp OP_LSHIFT (Extract 31 0 (Var R_RAX)) (Var (V_TEMP 0xcc000))) $;
	Move (V_TEMP 0xcc200) (BinOp OP_MINUS (Word 0x20 32) (Var (V_TEMP 0xcc000))) $;
	Move (V_TEMP 0xcc300) (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Var (V_TEMP 0xcc200))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_OR (Var (V_TEMP 0xcc100)) (Var (V_TEMP 0xcc300)))) $;
	Move (V_TEMP 0x5a600) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xcc000)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5a700) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5a900) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5a700)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5aa00) (BinOp OP_XOR (Var (V_TEMP 0x5a600)) (Word 1 8)) $;
	Move (V_TEMP 0x5ab00) (BinOp OP_AND (Var (V_TEMP 0x5aa00)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5ac00) (BinOp OP_AND (Var (V_TEMP 0x5a600)) (Var (V_TEMP 0x5a900))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5ab00)) (Var (V_TEMP 0x5ac00)))) $;
	Move (V_TEMP 0x5af00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xcc000)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5b000) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5b200) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Var (V_TEMP 0x5b000))) $;
	Move (V_TEMP 0x5b300) (BinOp OP_XOR (Var (V_TEMP 0x5af00)) (Word 1 8)) $;
	Move (V_TEMP 0x5b400) (BinOp OP_AND (Var (V_TEMP 0x5b300)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5b500) (BinOp OP_AND (Var (V_TEMP 0x5af00)) (Var (V_TEMP 0x5b200))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5b400)) (Var (V_TEMP 0x5b500)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0xffffffff81645810: IMUL EDX,EAX,-0x61c8864f *)
(* 18446744071585421328: IMUL EDX,EAX,-0x61c8864f *)
| 0xffffffff81645810 => Some (6,
	Move (V_TEMP 0x98b00) (Cast CAST_SIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move (V_TEMP 0x98c00) (Cast CAST_SIGNED 64 (Word 0x9e3779b1 32)) $;
	Move (V_TEMP 0x98e00) (BinOp OP_TIMES (Var (V_TEMP 0x98b00)) (Var (V_TEMP 0x98c00))) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (Extract 31 0 (Var (V_TEMP 0x98e00)))) $;
	Move (V_TEMP 0x99100) (Extract 63 32 (Var (V_TEMP 0x98e00))) $;
	Move (V_TEMP 0x5a200) (Cast CAST_SIGNED 64 (Extract 31 0 (Var R_RDX))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5a200)) (Var (V_TEMP 0x98e00))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX)))
)

(* 0xffffffff81645816: CMP RSI,RDI *)
(* 18446744071585421334: CMP RSI,RDI *)
| 0xffffffff81645816 => Some (3,
	Move (V_TEMP 0x7e000) (Var R_RSI) $;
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

(* 0xffffffff81645819: JNZ 0xffffffff816457fe *)
(* 18446744071585421337: JNZ 0xffffffff816457fe *)
| 0xffffffff81645819 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0xffffffff816457fe 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff8164581b: MOV EAX,EDX *)
(* 18446744071585421339: MOV EAX,EDX *)
| 0xffffffff8164581b => Some (2,
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Extract 31 0 (Var R_RDX))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0xffffffff8164581d: POP RBX *)
(* 18446744071585421341: POP RBX *)
| 0xffffffff8164581d => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBX (Var (V_TEMP 0xafc00))
)

(* 0xffffffff8164581e: SHR EAX,0xf *)
(* 18446744071585421342: SHR EAX,0xf *)
| 0xffffffff8164581e => Some (3,
	Move (V_TEMP 0xe1700) (BinOp OP_AND (Word 0xf 32) (Word 0x1f 32)) $;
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

(* 0xffffffff81645821: XOR EAX,EDX *)
(* 18446744071585421345: XOR EAX,EDX *)
| 0xffffffff81645821 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_XOR (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RDX)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81645823: IMUL EAX,EAX,-0x7a143589 *)
(* 18446744071585421347: IMUL EAX,EAX,-0x7a143589 *)
| 0xffffffff81645823 => Some (6,
	Move (V_TEMP 0x98b00) (Cast CAST_SIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move (V_TEMP 0x98c00) (Cast CAST_SIGNED 64 (Word 0x85ebca77 32)) $;
	Move (V_TEMP 0x98e00) (BinOp OP_TIMES (Var (V_TEMP 0x98b00)) (Var (V_TEMP 0x98c00))) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Extract 31 0 (Var (V_TEMP 0x98e00)))) $;
	Move (V_TEMP 0x99100) (Extract 63 32 (Var (V_TEMP 0x98e00))) $;
	Move (V_TEMP 0x5a200) (Cast CAST_SIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5a200)) (Var (V_TEMP 0x98e00))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0xffffffff81645829: MOV EDX,EAX *)
(* 18446744071585421353: MOV EDX,EAX *)
| 0xffffffff81645829 => Some (2,
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (Extract 31 0 (Var R_RAX))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX)))
)

(* 0xffffffff8164582b: SHR EDX,0xd *)
(* 18446744071585421355: SHR EDX,0xd *)
| 0xffffffff8164582b => Some (3,
	Move (V_TEMP 0xe1700) (BinOp OP_AND (Word 0xd 32) (Word 0x1f 32)) $;
	Move (V_TEMP 0xe1800) (Extract 31 0 (Var R_RDX)) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Var (V_TEMP 0xe1700)))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX))) $;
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
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDX)) (Word 0x0 32))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDX)) (Word 0x0 32))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Extract 31 0 (Var R_RDX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0xffffffff8164582e: XOR EDX,EAX *)
(* 18446744071585421358: XOR EDX,EAX *)
| 0xffffffff8164582e => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (BinOp OP_XOR (Extract 31 0 (Var R_RDX)) (Extract 31 0 (Var R_RAX)))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RDX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81645830: IMUL EDX,EDX,-0x3d4d51c3 *)
(* 18446744071585421360: IMUL EDX,EDX,-0x3d4d51c3 *)
| 0xffffffff81645830 => Some (6,
	Move (V_TEMP 0x98b00) (Cast CAST_SIGNED 64 (Extract 31 0 (Var R_RDX))) $;
	Move (V_TEMP 0x98c00) (Cast CAST_SIGNED 64 (Word 0xc2b2ae3d 32)) $;
	Move (V_TEMP 0x98e00) (BinOp OP_TIMES (Var (V_TEMP 0x98b00)) (Var (V_TEMP 0x98c00))) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (Extract 31 0 (Var (V_TEMP 0x98e00)))) $;
	Move (V_TEMP 0x99100) (Extract 63 32 (Var (V_TEMP 0x98e00))) $;
	Move (V_TEMP 0x5a200) (Cast CAST_SIGNED 64 (Extract 31 0 (Var R_RDX))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5a200)) (Var (V_TEMP 0x98e00))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX)))
)

(* 0xffffffff81645836: MOV EAX,EDX *)
(* 18446744071585421366: MOV EAX,EDX *)
| 0xffffffff81645836 => Some (2,
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Extract 31 0 (Var R_RDX))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0xffffffff81645838: SHR EAX,0x10 *)
(* 18446744071585421368: SHR EAX,0x10 *)
| 0xffffffff81645838 => Some (3,
	Move (V_TEMP 0xe1700) (BinOp OP_AND (Word 0x10 32) (Word 0x1f 32)) $;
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

(* 0xffffffff8164583b: XOR EAX,EDX *)
(* 18446744071585421371: XOR EAX,EDX *)
| 0xffffffff8164583b => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_XOR (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RDX)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff8164583d: RET *)
(* 18446744071585421373: RET *)
| 0xffffffff8164583d => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0xffffffff8164583e: ADD EDX,0x165667b1 *)
(* 18446744071585421374: ADD EDX,0x165667b1 *)
| 0xffffffff8164583e => Some (6,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_RDX)) (Word 0x165667b1 32)) (Extract 31 0 (Var R_RDX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RDX)) (Word 0x165667b1 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RDX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x165667b1 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (BinOp OP_PLUS (Extract 31 0 (Var R_RDX)) (Word 0x165667b1 32))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RDX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81645844: JMP 0xffffffff816457c0 *)
(* 18446744071585421380: JMP 0xffffffff816457c0 *)
| 0xffffffff81645844 => Some (5,
	Jmp (Word 0xffffffff816457c0 64)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog x64typctx lk_xxh32_amd64.
Proof. Picinae_typecheck. Qed.
