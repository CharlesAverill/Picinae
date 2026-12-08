(* Automatically generated with pcode2coq
arch: amd64
file: libc.so.6
SHA256: 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
function: cfgetospeed
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition cfgetospeed_amd64 : program := fun _ a => match a with

(* 0x0022c090: ENDBR64 *)
(*    2277520: ENDBR64 *)
| 0x22c090 => Some (4,
	Nop
)

(* 0x0022c094: MOV EAX,dword ptr [RDI + 0x38] *)
(*    2277524: MOV EAX,dword ptr [RDI + 0x38] *)
| 0x22c094 => Some (3,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x38 64)) $;
	Move (V_TEMP 0x23d00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 4) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x23d00))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0022c097: RET *)
(*    2277527: RET *)
| 0x22c097 => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx cfgetospeed_amd64.
Proof. Picinae_typecheck. Qed.
