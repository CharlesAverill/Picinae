(* Automatically generated with pcode2coq
arch: amd64
file: vmlinux-6.18.67
SHA256: 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
function: xxh32_copy_state
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition lk_xxh32_copy_state_amd64 : program := fun _ a => match a with

(* 0xffffffff81645cf0: MOV RAX,qword ptr [RSI] *)
(* 18446744071585422576: MOV RAX,qword ptr [RSI] *)
| 0xffffffff81645cf0 => Some (3,
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var R_RSI) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81645cf3: MOV qword ptr [RDI],RAX *)
(* 18446744071585422579: MOV qword ptr [RDI],RAX *)
| 0xffffffff81645cf3 => Some (3,
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDI) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81645cf6: MOV RAX,qword ptr [RSI + 0x8] *)
(* 18446744071585422582: MOV RAX,qword ptr [RSI + 0x8] *)
| 0xffffffff81645cf6 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x8 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81645cfa: MOV qword ptr [RDI + 0x8],RAX *)
(* 18446744071585422586: MOV qword ptr [RDI + 0x8],RAX *)
| 0xffffffff81645cfa => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81645cfe: MOV RAX,qword ptr [RSI + 0x10] *)
(* 18446744071585422590: MOV RAX,qword ptr [RSI + 0x10] *)
| 0xffffffff81645cfe => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x10 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81645d02: MOV qword ptr [RDI + 0x10],RAX *)
(* 18446744071585422594: MOV qword ptr [RDI + 0x10],RAX *)
| 0xffffffff81645d02 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81645d06: MOV RAX,qword ptr [RSI + 0x18] *)
(* 18446744071585422598: MOV RAX,qword ptr [RSI + 0x18] *)
| 0xffffffff81645d06 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x18 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81645d0a: MOV qword ptr [RDI + 0x18],RAX *)
(* 18446744071585422602: MOV qword ptr [RDI + 0x18],RAX *)
| 0xffffffff81645d0a => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x18 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81645d0e: MOV RAX,qword ptr [RSI + 0x20] *)
(* 18446744071585422606: MOV RAX,qword ptr [RSI + 0x20] *)
| 0xffffffff81645d0e => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x20 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81645d12: MOV qword ptr [RDI + 0x20],RAX *)
(* 18446744071585422610: MOV qword ptr [RDI + 0x20],RAX *)
| 0xffffffff81645d12 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81645d16: MOV EAX,dword ptr [RSI + 0x28] *)
(* 18446744071585422614: MOV EAX,dword ptr [RSI + 0x28] *)
| 0xffffffff81645d16 => Some (3,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x28 64)) $;
	Move (V_TEMP 0x23d00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 4) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x23d00))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0xffffffff81645d19: MOV dword ptr [RDI + 0x28],EAX *)
(* 18446744071585422617: MOV dword ptr [RDI + 0x28],EAX *)
| 0xffffffff81645d19 => Some (3,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x28 64)) $;
	Move (V_TEMP 0xd400) (Extract 31 0 (Var R_RAX)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd400)) LittleE 4)
)

(* 0xffffffff81645d1c: RET *)
(* 18446744071585422620: RET *)
| 0xffffffff81645d1c => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx lk_xxh32_copy_state_amd64.
Proof. Picinae_typecheck. Qed.
