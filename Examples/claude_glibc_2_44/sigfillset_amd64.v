(* Automatically generated with pcode2coq
arch: amd64
file: libc.so.6
SHA256: 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
function: sigfillset
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition sigfillset_amd64 : program := fun _ a => match a with

(* 0x00146610: ENDBR64 *)
(*    1336848: ENDBR64 *)
| 0x146610 => Some (4,
	Nop
)

(* 0x00146614: TEST RDI,RDI *)
(*    1336852: TEST RDI,RDI *)
| 0x146614 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5d00) (BinOp OP_AND (Var R_RDI) (Var R_RDI)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5d00)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x00146617: JZ 0x00146629 *)
(*    1336855: JZ 0x00146629 *)
| 0x146617 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x146629 64)
	) (* else *) (
		Nop
	)
)

(* 0x00146619: MOV RAX,-0x180000001 *)
(*    1336857: MOV RAX,-0x180000001 *)
| 0x146619 => Some (10,
	Move R_RAX (Word 0xfffffffe7fffffff 64)
)

(* 0x00146623: MOV qword ptr [RDI],RAX *)
(*    1336867: MOV qword ptr [RDI],RAX *)
| 0x146623 => Some (3,
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDI) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0x00146626: XOR EAX,EAX *)
(*    1336870: XOR EAX,EAX *)
| 0x146626 => Some (2,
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

(* 0x00146628: RET *)
(*    1336872: RET *)
| 0x146628 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x00146629: MOV RAX,qword ptr [0x00317de8] *)
(*    1336873: MOV RAX,qword ptr [0x00317de8] *)
| 0x146629 => Some (7,
	Move R_RAX (Load (Var V_MEM64) (Word 0x317de8 64) LittleE 8)
)

(* 0x00146630: MOV dword ptr FS:[RAX],0x16 *)
(*    1336880: MOV dword ptr FS:[RAX],0x16 *)
| 0x146630 => Some (7,
	Move (V_TEMP 0xc900) (BinOp OP_PLUS (Var R_FS_BASE) (Var R_RAX)) $;
	Move (V_TEMP 0xd400) (Word 0x16 32) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0xc900)) (Var (V_TEMP 0xd400)) LittleE 4)
)

(* 0x00146637: MOV EAX,0xffffffff *)
(*    1336887: MOV EAX,0xffffffff *)
| 0x146637 => Some (5,
	Move R_RAX (Word 0xffffffff 64)
)

(* 0x0014663c: RET *)
(*    1336892: RET *)
| 0x14663c => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx sigfillset_amd64.
Proof. Picinae_typecheck. Qed.
