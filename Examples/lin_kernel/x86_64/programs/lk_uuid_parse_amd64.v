(* Automatically generated with pcode2coq
arch: amd64
file: vmlinux-6.18.67
SHA256: 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
function: uuid_parse
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition lk_uuid_parse_amd64 : program := fun _ a => match a with

(* 0xffffffff8161af20: MOV R8,RSI *)
(* 18446744071585247008: MOV R8,RSI *)
| 0xffffffff8161af20 => Some (3,
	Move R_R8 (Var R_RSI)
)

(* 0xffffffff8161af23: CALL 0xffffffff8161ad80 *)
(* 18446744071585247011: CALL 0xffffffff8161ad80 *)
| 0xffffffff8161af23 => Some (5,
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Word 0xffffffff8161af28 64) LittleE 8) $;
	Jmp (Word 0xffffffff8161ad80 64)
)

(* 0xffffffff8161af28: TEST AL,AL *)
(* 18446744071585247016: TEST AL,AL *)
| 0xffffffff8161af28 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5700) (BinOp OP_AND (Extract 7 0 (Var R_RAX)) (Extract 7 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5700)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5700)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5700)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff8161af2a: JZ 0xffffffff8161af3b *)
(* 18446744071585247018: JZ 0xffffffff8161af3b *)
| 0xffffffff8161af2a => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff8161af3b 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff8161af2c: MOV RDX,-0x7dfa6770 *)
(* 18446744071585247020: MOV RDX,-0x7dfa6770 *)
| 0xffffffff8161af2c => Some (7,
	Move R_RDX (Word 0xffffffff82059890 64)
)

(* 0xffffffff8161af33: MOV RSI,R8 *)
(* 18446744071585247027: MOV RSI,R8 *)
| 0xffffffff8161af33 => Some (3,
	Move R_RSI (Var R_R8)
)

(* 0xffffffff8161af36: JMP 0xffffffff8161ae50 *)
(* 18446744071585247030: JMP 0xffffffff8161ae50 *)
| 0xffffffff8161af36 => Some (5,
	Jmp (Word 0xffffffff8161ae50 64)
)

(* 0xffffffff8161af3b: MOV EAX,0xffffffea *)
(* 18446744071585247035: MOV EAX,0xffffffea *)
| 0xffffffff8161af3b => Some (5,
	Move R_RAX (Word 0xffffffea 64)
)

(* 0xffffffff8161af40: RET *)
(* 18446744071585247040: RET *)
| 0xffffffff8161af40 => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx lk_uuid_parse_amd64.
Proof. Picinae_typecheck. Qed.
