(* Automatically generated with pcode2coq
arch: amd64
file: vmlinux-6.18.67
SHA256: 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
function: guid_parse
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition lk_guid_parse_amd64 : program := fun _ a => match a with

(* 0xffffffff8161aec0: MOV R8,RSI *)
(* 18446744071585246912: MOV R8,RSI *)
| 0xffffffff8161aec0 => Some (3,
	Move R_R8 (Var R_RSI)
)

(* 0xffffffff8161aec3: CALL 0xffffffff8161ad80 *)
(* 18446744071585246915: CALL 0xffffffff8161ad80 *)
| 0xffffffff8161aec3 => Some (5,
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Word 0xffffffff8161aec8 64) LittleE 8) $;
	Jmp (Word 0xffffffff8161ad80 64)
)

(* 0xffffffff8161aec8: TEST AL,AL *)
(* 18446744071585246920: TEST AL,AL *)
| 0xffffffff8161aec8 => Some (2,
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

(* 0xffffffff8161aeca: JZ 0xffffffff8161aedb *)
(* 18446744071585246922: JZ 0xffffffff8161aedb *)
| 0xffffffff8161aeca => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff8161aedb 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff8161aecc: MOV RDX,-0x7dfa6760 *)
(* 18446744071585246924: MOV RDX,-0x7dfa6760 *)
| 0xffffffff8161aecc => Some (7,
	Move R_RDX (Word 0xffffffff820598a0 64)
)

(* 0xffffffff8161aed3: MOV RSI,R8 *)
(* 18446744071585246931: MOV RSI,R8 *)
| 0xffffffff8161aed3 => Some (3,
	Move R_RSI (Var R_R8)
)

(* 0xffffffff8161aed6: JMP 0xffffffff8161ae50 *)
(* 18446744071585246934: JMP 0xffffffff8161ae50 *)
| 0xffffffff8161aed6 => Some (5,
	Jmp (Word 0xffffffff8161ae50 64)
)

(* 0xffffffff8161aedb: MOV EAX,0xffffffea *)
(* 18446744071585246939: MOV EAX,0xffffffea *)
| 0xffffffff8161aedb => Some (5,
	Move R_RAX (Word 0xffffffea 64)
)

(* 0xffffffff8161aee0: RET *)
(* 18446744071585246944: RET *)
| 0xffffffff8161aee0 => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx lk_guid_parse_amd64.
Proof. Picinae_typecheck. Qed.
