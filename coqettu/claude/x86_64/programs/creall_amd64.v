(* lifted with the private overlay tools/lifter/pcode2coq_private.py *)
(* Automatically generated with pcode2coq
arch: amd64
file: ld-musl-x86_64.so.1
SHA256: cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
function: creall
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition creall_amd64 : program := fun _ a => match a with

(* 0x0013f55c: FLD extended double ptr [RSP + 0x8] *)
(*    1307996: FLD extended double ptr [RSP + 0x8] *)
| 0x13f55c => Some (4,
	Move (V_TEMP 0x4e80) (BinOp OP_PLUS (Word 0x8 64) (Var R_RSP)) $;
	Nop (* x87 bookkeeping: FPUInstructionPointer *) $;
	Move R_ST7 (Var R_ST6) $;
	Move R_ST6 (Var R_ST5) $;
	Move R_ST5 (Var R_ST4) $;
	Move R_ST4 (Var R_ST3) $;
	Move R_ST3 (Var R_ST2) $;
	Move R_ST2 (Var R_ST1) $;
	Move R_ST1 (Var R_ST0) $;
	Move (V_TEMP 0x6e00) (Load (Var V_MEM64) (Var (V_TEMP 0x4e80)) LittleE 10) $;
	Move R_ST0 (Var (V_TEMP 0x6e00))
)

(* 0x0013f560: RET *)
(*    1308000: RET *)
| 0x13f560 => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx creall_amd64.
Proof. Picinae_typecheck. Qed.
