(* Automatically generated with pcode2coq
arch: amd64
file: libc.so.6
SHA256: 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
function: copysign
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition copysign_amd64 : program := fun _ a => match a with

(* 0x00144ef0: ENDBR64 *)
(*    1330928: ENDBR64 *)
| 0x144ef0 => Some (4,
	Nop
)

(* 0x00144ef4: ANDPD XMM0,xmmword ptr [0x002eac20] *)
(*    1330932: ANDPD XMM0,xmmword ptr [0x002eac20] *)
| 0x144ef4 => Some (8,
	Move (V_TEMP 0xff400) (Load (Var V_MEM64) (Word 0x2eac20 64) LittleE 16) $;
	Move R_YMM0 (Concat (Extract 255 64 (Var R_YMM0)) (BinOp OP_AND (Extract 63 0 (Var R_YMM0)) (Extract 63 0 (Var (V_TEMP 0xff400))))) $;
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (BinOp OP_AND (Extract 127 64 (Var R_YMM0)) (Extract 127 64 (Var (V_TEMP 0xff400)))) (Extract 63 0 (Var R_YMM0))))
)

(* 0x00144efc: ANDPD XMM1,xmmword ptr [0x002eac30] *)
(*    1330940: ANDPD XMM1,xmmword ptr [0x002eac30] *)
| 0x144efc => Some (8,
	Move (V_TEMP 0xff400) (Load (Var V_MEM64) (Word 0x2eac30 64) LittleE 16) $;
	Move R_YMM1 (Concat (Extract 255 64 (Var R_YMM1)) (BinOp OP_AND (Extract 63 0 (Var R_YMM1)) (Extract 63 0 (Var (V_TEMP 0xff400))))) $;
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Concat (BinOp OP_AND (Extract 127 64 (Var R_YMM1)) (Extract 127 64 (Var (V_TEMP 0xff400)))) (Extract 63 0 (Var R_YMM1))))
)

(* 0x00144f04: ORPD XMM0,XMM1 *)
(*    1330948: ORPD XMM0,XMM1 *)
| 0x144f04 => Some (4,
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (BinOp OP_OR (Extract 127 0 (Var R_YMM0)) (Extract 127 0 (Var R_YMM1))))
)

(* 0x00144f08: RET *)
(*    1330952: RET *)
| 0x144f08 => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx copysign_amd64.
Proof. Picinae_typecheck. Qed.
