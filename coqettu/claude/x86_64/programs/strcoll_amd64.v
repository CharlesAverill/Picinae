(* lifted with the private overlay tools/lifter/pcode2coq_private.py *)
(* Automatically generated with pcode2coq
arch: amd64
file: ld-musl-x86_64.so.1
SHA256: cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
function: strcoll
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition strcoll_amd64 : program := fun _ a => match a with

(* 0x001461b7: MOV RAX,qword ptr FS:[0x0] *)
(*    1335735: MOV RAX,qword ptr FS:[0x0] *)
| 0x1461b7 => Some (9,
	Move (V_TEMP 0x6480) (BinOp OP_PLUS (Var R_FS_BASE) (Word 0x0 64)) $;
	Move (V_TEMP 0x11f00) (Load (Var V_MEM64) (Var (V_TEMP 0x6480)) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x11f00))
)

(* 0x001461c0: MOV RDX,qword ptr [RAX + 0xa8] *)
(*    1335744: MOV RDX,qword ptr [RAX + 0xa8] *)
| 0x1461c0 => Some (7,
	Move (V_TEMP 0x4880) (BinOp OP_PLUS (Var R_RAX) (Word 0xa8 64)) $;
	Move (V_TEMP 0x11f00) (Load (Var V_MEM64) (Var (V_TEMP 0x4880)) LittleE 8) $;
	Move R_RDX (Var (V_TEMP 0x11f00))
)

(* 0x001461c7: JMP 0x001461b2 *)
(*    1335751: JMP 0x001461b2 *)
| 0x1461c7 => Some (5,
	Jmp (Word 0x1461b2 64)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog x64typctx strcoll_amd64.
Proof. Picinae_typecheck. Qed.
