(* Automatically generated with pcode2coq
arch: amd64
file: libc.so.6
SHA256: 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
function: bsearch
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition bsearch_amd64 : program := fun _ a => match a with

(* 0x001472d0: ENDBR64 *)
(*    1340112: ENDBR64 *)
| 0x1472d0 => Some (4,
	Nop
)

(* 0x001472d4: PUSH RBP *)
(*    1340116: PUSH RBP *)
| 0x1472d4 => Some (1,
	Move (V_TEMP 0x4f900) (Var R_RBP) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0x001472d5: MOV RBP,RSP *)
(*    1340117: MOV RBP,RSP *)
| 0x1472d5 => Some (3,
	Move R_RBP (Var R_RSP)
)

(* 0x001472d8: PUSH R15 *)
(*    1340120: PUSH R15 *)
| 0x1472d8 => Some (2,
	Move (V_TEMP 0x4f900) (Var R_R15) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0x001472da: PUSH R14 *)
(*    1340122: PUSH R14 *)
| 0x1472da => Some (2,
	Move (V_TEMP 0x4f900) (Var R_R14) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0x001472dc: MOV R14,RDX *)
(*    1340124: MOV R14,RDX *)
| 0x1472dc => Some (3,
	Move R_R14 (Var R_RDX)
)

(* 0x001472df: PUSH R13 *)
(*    1340127: PUSH R13 *)
| 0x1472df => Some (2,
	Move (V_TEMP 0x4f900) (Var R_R13) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0x001472e1: MOV R13,RCX *)
(*    1340129: MOV R13,RCX *)
| 0x1472e1 => Some (3,
	Move R_R13 (Var R_RCX)
)

(* 0x001472e4: PUSH R12 *)
(*    1340132: PUSH R12 *)
| 0x1472e4 => Some (2,
	Move (V_TEMP 0x4f900) (Var R_R12) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0x001472e6: MOV R12,RSI *)
(*    1340134: MOV R12,RSI *)
| 0x1472e6 => Some (3,
	Move R_R12 (Var R_RSI)
)

(* 0x001472e9: PUSH RBX *)
(*    1340137: PUSH RBX *)
| 0x1472e9 => Some (1,
	Move (V_TEMP 0x4f900) (Var R_RBX) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0x001472ea: SUB RSP,0x18 *)
(*    1340138: SUB RSP,0x18 *)
| 0x1472ea => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RSP) (Word 0x18 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSP) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RSP) (Word 0x18 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RSP) (Word 0x18 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x18 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x18 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RSP) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RSP) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RSP) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001472ee: MOV qword ptr [RBP + -0x38],RDI *)
(*    1340142: MOV qword ptr [RBP + -0x38],RDI *)
| 0x1472ee => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RBP) (Word 0xffffffffffffffc8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RDI) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0x001472f2: MOV qword ptr [RBP + -0x40],R8 *)
(*    1340146: MOV qword ptr [RBP + -0x40],R8 *)
| 0x1472f2 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RBP) (Word 0xffffffffffffffc0 64)) $;
	Move (V_TEMP 0xd500) (Var R_R8) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0x001472f6: TEST RDX,RDX *)
(*    1340150: TEST RDX,RDX *)
| 0x1472f6 => Some (3,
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

(* 0x001472f9: JZ 0x00147348 *)
(*    1340153: JZ 0x00147348 *)
| 0x1472f9 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x147348 64)
	) (* else *) (
		Nop
	)
)

(* 0x001472fb: NOP dword ptr [RAX + RAX*0x1] *)
(*    1340155: NOP dword ptr [RAX + RAX*0x1] *)
| 0x1472fb => Some (5,
	Move (V_TEMP 0xa200) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0xa400) (BinOp OP_PLUS (Var R_RAX) (Var (V_TEMP 0xa200)))
)

(* 0x00147300: MOV R15,R14 *)
(*    1340160: MOV R15,R14 *)
| 0x147300 => Some (3,
	Move R_R15 (Var R_R14)
)

(* 0x00147303: MOV RDI,qword ptr [RBP + -0x38] *)
(*    1340163: MOV RDI,qword ptr [RBP + -0x38] *)
| 0x147303 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RBP) (Word 0xffffffffffffffc8 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RDI (Var (V_TEMP 0x23e00))
)

(* 0x00147307: SHR R15,0x1 *)
(*    1340167: SHR R15,0x1 *)
| 0x147307 => Some (3,
	Move (V_TEMP 0xe1a00) (BinOp OP_AND (Var R_R15) (Word 0x1 64)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xe1a00)) (Word 0x0 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_R15 (BinOp OP_RSHIFT (Var R_R15) (Word 1 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_R15) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_R15) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_R15) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0014730a: MOV RBX,R15 *)
(*    1340170: MOV RBX,R15 *)
| 0x14730a => Some (3,
	Move R_RBX (Var R_R15)
)

(* 0x0014730d: IMUL RBX,R13 *)
(*    1340173: IMUL RBX,R13 *)
| 0x14730d => Some (4,
	Move (V_TEMP 0x96800) (Cast CAST_SIGNED 128 (Var R_RBX)) $;
	Move (V_TEMP 0x96900) (Cast CAST_SIGNED 128 (Var R_R13)) $;
	Move (V_TEMP 0x96b00) (BinOp OP_TIMES (Var (V_TEMP 0x96800)) (Var (V_TEMP 0x96900))) $;
	Move R_RBX (BinOp OP_TIMES (Var R_RBX) (Var R_R13)) $;
	Move (V_TEMP 0x96e00) (Extract 127 64 (Var (V_TEMP 0x96b00))) $;
	Move (V_TEMP 0x5a200) (Cast CAST_SIGNED 128 (Var R_RBX)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5a200)) (Var (V_TEMP 0x96b00))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF)))
)

(* 0x00147311: ADD RBX,R12 *)
(*    1340177: ADD RBX,R12 *)
| 0x147311 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RBX) (Var R_R12)) (Var R_RBX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RBX) (Var R_R12)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RBX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RBX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R12) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RBX (BinOp OP_PLUS (Var R_RBX) (Var R_R12)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RBX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RBX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RBX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x00147314: MOV RSI,RBX *)
(*    1340180: MOV RSI,RBX *)
| 0x147314 => Some (3,
	Move R_RSI (Var R_RBX)
)

(* 0x00147317: CALL qword ptr [RBP + -0x40] *)
(*    1340183: CALL qword ptr [RBP + -0x40] *)
| 0x147317 => Some (3,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RBP) (Word 0xffffffffffffffc0 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move (V_TEMP 0x79600) (Var (V_TEMP 0x23e00)) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Word 0x14731a 64) LittleE 8) $;
	Jmp (Var (V_TEMP 0x79600))
)

(* 0x0014731a: TEST EAX,EAX *)
(*    1340186: TEST EAX,EAX *)
| 0x14731a => Some (2,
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

(* 0x0014731c: JZ 0x0014734a *)
(*    1340188: JZ 0x0014734a *)
| 0x14731c => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x14734a 64)
	) (* else *) (
		Nop
	)
)

(* 0x0014731e: JLE 0x00147338 *)
(*    1340190: JLE 0x00147338 *)
| 0x14731e => Some (2,
	Move (V_TEMP 0x25d00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Cast CAST_UNSIGNED 8 (Var R_OF)) (Cast CAST_UNSIGNED 8 (Var R_SF)))) $;
	Move (V_TEMP 0x25f00) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Var (V_TEMP 0x25d00))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25f00))) (
		Jmp (Word 0x147338 64)
	) (* else *) (
		Nop
	)
)

(* 0x00147320: LEA RDX,[R14 + -0x1] *)
(*    1340192: LEA RDX,[R14 + -0x1] *)
| 0x147320 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_R14) (Word 0xffffffffffffffff 64)) $;
	Move R_RDX (Var (V_TEMP 0x8f00))
)

(* 0x00147324: SHR RDX,0x1 *)
(*    1340196: SHR RDX,0x1 *)
| 0x147324 => Some (3,
	Move (V_TEMP 0xe1a00) (BinOp OP_AND (Var R_RDX) (Word 0x1 64)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xe1a00)) (Word 0x0 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RDX (BinOp OP_RSHIFT (Var R_RDX) (Word 1 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x00147327: MOV R14,RDX *)
(*    1340199: MOV R14,RDX *)
| 0x147327 => Some (3,
	Move R_R14 (Var R_RDX)
)

(* 0x0014732a: JZ 0x00147348 *)
(*    1340202: JZ 0x00147348 *)
| 0x14732a => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x147348 64)
	) (* else *) (
		Nop
	)
)

(* 0x0014732c: LEA R12,[RBX + R13*0x1] *)
(*    1340204: LEA R12,[RBX + R13*0x1] *)
| 0x14732c => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_R13) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RBX) (Var (V_TEMP 0x9300))) $;
	Move R_R12 (Var (V_TEMP 0x9500))
)

(* 0x00147330: JMP 0x00147300 *)
(*    1340208: JMP 0x00147300 *)
| 0x147330 => Some (2,
	Jmp (Word 0x147300 64)
)

(* 0x00147338: TEST R15,R15 *)
(*    1340216: TEST R15,R15 *)
| 0x147338 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5d00) (BinOp OP_AND (Var R_R15) (Var R_R15)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5d00)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0014733b: JZ 0x00147348 *)
(*    1340219: JZ 0x00147348 *)
| 0x14733b => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x147348 64)
	) (* else *) (
		Nop
	)
)

(* 0x0014733d: MOV R14,R15 *)
(*    1340221: MOV R14,R15 *)
| 0x14733d => Some (3,
	Move R_R14 (Var R_R15)
)

(* 0x00147340: JMP 0x00147300 *)
(*    1340224: JMP 0x00147300 *)
| 0x147340 => Some (2,
	Jmp (Word 0x147300 64)
)

(* 0x00147348: XOR EBX,EBX *)
(*    1340232: XOR EBX,EBX *)
| 0x147348 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RBX (Concat (Extract 63 32 (Var R_RBX)) (BinOp OP_XOR (Extract 31 0 (Var R_RBX)) (Extract 31 0 (Var R_RBX)))) $;
	Move R_RBX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RBX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RBX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RBX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RBX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0014734a: ADD RSP,0x18 *)
(*    1340234: ADD RSP,0x18 *)
| 0x14734a => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RSP) (Word 0x18 64)) (Var R_RSP)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RSP) (Word 0x18 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSP) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSP) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x18 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x18 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RSP) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RSP) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RSP) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0014734e: MOV RAX,RBX *)
(*    1340238: MOV RAX,RBX *)
| 0x14734e => Some (3,
	Move R_RAX (Var R_RBX)
)

(* 0x00147351: POP RBX *)
(*    1340241: POP RBX *)
| 0x147351 => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBX (Var (V_TEMP 0xafc00))
)

(* 0x00147352: POP R12 *)
(*    1340242: POP R12 *)
| 0x147352 => Some (2,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R12 (Var (V_TEMP 0xafc00))
)

(* 0x00147354: POP R13 *)
(*    1340244: POP R13 *)
| 0x147354 => Some (2,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R13 (Var (V_TEMP 0xafc00))
)

(* 0x00147356: POP R14 *)
(*    1340246: POP R14 *)
| 0x147356 => Some (2,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R14 (Var (V_TEMP 0xafc00))
)

(* 0x00147358: POP R15 *)
(*    1340248: POP R15 *)
| 0x147358 => Some (2,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R15 (Var (V_TEMP 0xafc00))
)

(* 0x0014735a: POP RBP *)
(*    1340250: POP RBP *)
| 0x14735a => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBP (Var (V_TEMP 0xafc00))
)

(* 0x0014735b: RET *)
(*    1340251: RET *)
| 0x14735b => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx bsearch_amd64.
Proof. Picinae_typecheck. Qed.
