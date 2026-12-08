(* lifted with the private overlay tools/lifter/pcode2coq_private.py *)
(* Automatically generated with pcode2coq
arch: amd64
file: ld-musl-x86_64.so.1
SHA256: cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
function: wcscoll
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition wcscoll_amd64 : program := fun _ a => match a with

(* 0x00146432: MOV RAX,qword ptr FS:[0x0] *)
(*    1336370: MOV RAX,qword ptr FS:[0x0] *)
| 0x146432 => Some (9,
	Move (V_TEMP 0x6480) (BinOp OP_PLUS (Var R_FS_BASE) (Word 0x0 64)) $;
	Move (V_TEMP 0x11f00) (Load (Var V_MEM64) (Var (V_TEMP 0x6480)) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x11f00))
)

(* 0x0014643b: MOV RDX,qword ptr [RAX + 0xa8] *)
(*    1336379: MOV RDX,qword ptr [RAX + 0xa8] *)
| 0x14643b => Some (7,
	Move (V_TEMP 0x4880) (BinOp OP_PLUS (Var R_RAX) (Word 0xa8 64)) $;
	Move (V_TEMP 0x11f00) (Load (Var V_MEM64) (Var (V_TEMP 0x4880)) LittleE 8) $;
	Move R_RDX (Var (V_TEMP 0x11f00))
)

(* 0x00146442: JMP 0x0014642d *)
(*    1336386: JMP 0x0014642d *)
| 0x146442 => Some (5,
	Jmp (Word 0x14642d 64)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog x64typctx wcscoll_amd64.
Proof. Picinae_typecheck. Qed.
