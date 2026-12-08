(* Automatically generated with pcode2coq
arch: amd64
file: libc.so.6
SHA256: 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
function: seed48
function: seed48_r
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition seed48_amd64 : program := fun _ a => match a with

(* ---- seed48 ---- *)

(* 0x0014c020: ENDBR64 *)
(*    1359904: ENDBR64 *)
| 0x14c020 => Some (4,
	Nop
)

(* 0x0014c024: PUSH RBP *)
(*    1359908: PUSH RBP *)
| 0x14c024 => Some (1,
	Move (V_TEMP 0x4f900) (Var R_RBP) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0x0014c025: LEA RSI,[0x31a3b0] *)
(*    1359909: LEA RSI,[0x31a3b0] *)
| 0x14c025 => Some (7,
	Move R_RSI (Word 0x31a3b0 64)
)

(* 0x0014c02c: MOV RBP,RSP *)
(*    1359916: MOV RBP,RSP *)
| 0x14c02c => Some (3,
	Move R_RBP (Var R_RSP)
)

(* 0x0014c02f: CALL 0x0014c040 *)
(*    1359919: CALL 0x0014c040 *)
| 0x14c02f => Some (5,
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Word 0x14c034 64) LittleE 8) $;
	Jmp (Word 0x14c040 64)
)

(* 0x0014c034: LEA RAX,[0x31a3b6] *)
(*    1359924: LEA RAX,[0x31a3b6] *)
| 0x14c034 => Some (7,
	Move R_RAX (Word 0x31a3b6 64)
)

(* 0x0014c03b: POP RBP *)
(*    1359931: POP RBP *)
| 0x14c03b => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBP (Var (V_TEMP 0xafc00))
)

(* 0x0014c03c: RET *)
(*    1359932: RET *)
| 0x14c03c => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)


(* ---- seed48_r ---- *)
(* 0x0014c040: ENDBR64 *)
(*    1359936: ENDBR64 *)
| 0x14c040 => Some (4,
	Nop
)

(* 0x0014c044: MOV EAX,dword ptr [RSI] *)
(*    1359940: MOV EAX,dword ptr [RSI] *)
| 0x14c044 => Some (2,
	Move (V_TEMP 0x23d00) (Load (Var V_MEM64) (Var R_RSI) LittleE 4) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x23d00))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0014c046: MOV dword ptr [RSI + 0x6],EAX *)
(*    1359942: MOV dword ptr [RSI + 0x6],EAX *)
| 0x14c046 => Some (3,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x6 64)) $;
	Move (V_TEMP 0xd400) (Extract 31 0 (Var R_RAX)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd400)) LittleE 4)
)

(* 0x0014c049: MOVZX EAX,word ptr [RSI + 0x4] *)
(*    1359945: MOVZX EAX,word ptr [RSI + 0x4] *)
| 0x14c049 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x4 64)) $;
	Move (V_TEMP 0x23c00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 2) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23c00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0014c04d: MOV word ptr [RSI + 0xa],AX *)
(*    1359949: MOV word ptr [RSI + 0xa],AX *)
| 0x14c04d => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0xa 64)) $;
	Move (V_TEMP 0xd300) (Extract 15 0 (Var R_RAX)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd300)) LittleE 2)
)

(* 0x0014c051: MOVZX EAX,word ptr [RDI + 0x4] *)
(*    1359953: MOVZX EAX,word ptr [RDI + 0x4] *)
| 0x14c051 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x4 64)) $;
	Move (V_TEMP 0x23c00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 2) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23c00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0014c055: MOV word ptr [RSI + 0x4],AX *)
(*    1359957: MOV word ptr [RSI + 0x4],AX *)
| 0x14c055 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x4 64)) $;
	Move (V_TEMP 0xd300) (Extract 15 0 (Var R_RAX)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd300)) LittleE 2)
)

(* 0x0014c059: MOVZX EAX,word ptr [RDI + 0x2] *)
(*    1359961: MOVZX EAX,word ptr [RDI + 0x2] *)
| 0x14c059 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x2 64)) $;
	Move (V_TEMP 0x23c00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 2) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23c00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0014c05d: MOV word ptr [RSI + 0x2],AX *)
(*    1359965: MOV word ptr [RSI + 0x2],AX *)
| 0x14c05d => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x2 64)) $;
	Move (V_TEMP 0xd300) (Extract 15 0 (Var R_RAX)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd300)) LittleE 2)
)

(* 0x0014c061: MOVZX EAX,word ptr [RDI] *)
(*    1359969: MOVZX EAX,word ptr [RDI] *)
| 0x14c061 => Some (3,
	Move (V_TEMP 0x23c00) (Load (Var V_MEM64) (Var R_RDI) LittleE 2) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23c00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0014c064: MOV dword ptr [RSI + 0xc],0x1000b *)
(*    1359972: MOV dword ptr [RSI + 0xc],0x1000b *)
| 0x14c064 => Some (7,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0xc 64)) $;
	Move (V_TEMP 0xd400) (Word 0x1000b 32) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd400)) LittleE 4)
)

(* 0x0014c06b: MOV word ptr [RSI],AX *)
(*    1359979: MOV word ptr [RSI],AX *)
| 0x14c06b => Some (3,
	Move (V_TEMP 0xd300) (Extract 15 0 (Var R_RAX)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSI) (Var (V_TEMP 0xd300)) LittleE 2)
)

(* 0x0014c06e: MOV RAX,0x5deece66d *)
(*    1359982: MOV RAX,0x5deece66d *)
| 0x14c06e => Some (10,
	Move R_RAX (Word 0x5deece66d 64)
)

(* 0x0014c078: MOV qword ptr [RSI + 0x10],RAX *)
(*    1359992: MOV qword ptr [RSI + 0x10],RAX *)
| 0x14c078 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x10 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0x0014c07c: XOR EAX,EAX *)
(*    1359996: XOR EAX,EAX *)
| 0x14c07c => Some (2,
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

(* 0x0014c07e: RET *)
(*    1359998: RET *)
| 0x14c07e => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx seed48_amd64.
Proof. Picinae_typecheck. Qed.
