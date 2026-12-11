(* Automatically generated with pcode2coq
arch: amd64
file: vmlinux-6.18.67
SHA256: 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
function: xxh64_copy_state
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition lk_xxh64_copy_state_amd64 : program := fun _ a => match a with

(* 0xffffffff81645d20: MOV RAX,qword ptr [RSI] *)
(* 18446744071585422624: MOV RAX,qword ptr [RSI] *)
| 0xffffffff81645d20 => Some (3,
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var R_RSI) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81645d23: MOV qword ptr [RDI],RAX *)
(* 18446744071585422627: MOV qword ptr [RDI],RAX *)
| 0xffffffff81645d23 => Some (3,
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDI) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81645d26: MOV RAX,qword ptr [RSI + 0x8] *)
(* 18446744071585422630: MOV RAX,qword ptr [RSI + 0x8] *)
| 0xffffffff81645d26 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x8 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81645d2a: MOV qword ptr [RDI + 0x8],RAX *)
(* 18446744071585422634: MOV qword ptr [RDI + 0x8],RAX *)
| 0xffffffff81645d2a => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81645d2e: MOV RAX,qword ptr [RSI + 0x10] *)
(* 18446744071585422638: MOV RAX,qword ptr [RSI + 0x10] *)
| 0xffffffff81645d2e => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x10 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81645d32: MOV qword ptr [RDI + 0x10],RAX *)
(* 18446744071585422642: MOV qword ptr [RDI + 0x10],RAX *)
| 0xffffffff81645d32 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81645d36: MOV RAX,qword ptr [RSI + 0x18] *)
(* 18446744071585422646: MOV RAX,qword ptr [RSI + 0x18] *)
| 0xffffffff81645d36 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x18 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81645d3a: MOV qword ptr [RDI + 0x18],RAX *)
(* 18446744071585422650: MOV qword ptr [RDI + 0x18],RAX *)
| 0xffffffff81645d3a => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x18 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81645d3e: MOV RAX,qword ptr [RSI + 0x20] *)
(* 18446744071585422654: MOV RAX,qword ptr [RSI + 0x20] *)
| 0xffffffff81645d3e => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x20 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81645d42: MOV qword ptr [RDI + 0x20],RAX *)
(* 18446744071585422658: MOV qword ptr [RDI + 0x20],RAX *)
| 0xffffffff81645d42 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81645d46: MOV RAX,qword ptr [RSI + 0x28] *)
(* 18446744071585422662: MOV RAX,qword ptr [RSI + 0x28] *)
| 0xffffffff81645d46 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x28 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81645d4a: MOV qword ptr [RDI + 0x28],RAX *)
(* 18446744071585422666: MOV qword ptr [RDI + 0x28],RAX *)
| 0xffffffff81645d4a => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x28 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81645d4e: MOV RAX,qword ptr [RSI + 0x30] *)
(* 18446744071585422670: MOV RAX,qword ptr [RSI + 0x30] *)
| 0xffffffff81645d4e => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x30 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81645d52: MOV qword ptr [RDI + 0x30],RAX *)
(* 18446744071585422674: MOV qword ptr [RDI + 0x30],RAX *)
| 0xffffffff81645d52 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x30 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81645d56: MOV RAX,qword ptr [RSI + 0x38] *)
(* 18446744071585422678: MOV RAX,qword ptr [RSI + 0x38] *)
| 0xffffffff81645d56 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x38 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81645d5a: MOV qword ptr [RDI + 0x38],RAX *)
(* 18446744071585422682: MOV qword ptr [RDI + 0x38],RAX *)
| 0xffffffff81645d5a => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x38 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81645d5e: MOV RAX,qword ptr [RSI + 0x40] *)
(* 18446744071585422686: MOV RAX,qword ptr [RSI + 0x40] *)
| 0xffffffff81645d5e => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x40 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81645d62: MOV qword ptr [RDI + 0x40],RAX *)
(* 18446744071585422690: MOV qword ptr [RDI + 0x40],RAX *)
| 0xffffffff81645d62 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x40 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81645d66: MOV RAX,qword ptr [RSI + 0x48] *)
(* 18446744071585422694: MOV RAX,qword ptr [RSI + 0x48] *)
| 0xffffffff81645d66 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x48 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81645d6a: MOV qword ptr [RDI + 0x48],RAX *)
(* 18446744071585422698: MOV qword ptr [RDI + 0x48],RAX *)
| 0xffffffff81645d6a => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x48 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81645d6e: RET *)
(* 18446744071585422702: RET *)
| 0xffffffff81645d6e => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx lk_xxh64_copy_state_amd64.
Proof. Picinae_typecheck. Qed.
