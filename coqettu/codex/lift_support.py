#@category PCode
#@runtime PyGhidra
"""Lift the exact i386 PIC thunks, pinned by their instruction bytes."""
import argparse
import sys
from pathlib import Path
from ghidra.program.model.symbol import SourceType

root = Path(__file__).resolve().parent
sys.path.insert(0, str(root / "lifter_base"))
from pcode2coq_lib import LiftInfo, liftFunc

if str(currentProgram.getExecutableSHA256()) != "8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de":
    raise ValueError("Unexpected source ELF")
if int(currentProgram.getImageBase().getOffset()) != 0x10000:
    raise ValueError("Unexpected image base")
output_dir = Path(list(this.getScriptArgs())[0])
output_dir.mkdir(parents=True, exist_ok=True)
for offset, expected_name, expected_bytes in [
    (0x4a842, "pc_thunk_bx", bytes.fromhex("8b1c24c3")),
    (0x4a83e, "pc_thunk_ax", bytes.fromhex("8b0424c3")),
]:
    address = toAddr(offset)
    function = currentProgram.getFunctionManager().getFunctionAt(address)
    if function is None:
        raise ValueError(f"PIC thunk has not been analyzed: {expected_name}")
    instructions = list(currentProgram.getListing().getInstructions(function.getBody(), True))
    raw = bytes(int(b) & 255 for inst in instructions for b in inst.getBytes())
    if raw != expected_bytes:
        raise ValueError(f"Unexpected {expected_name} bytes: {raw.hex()}")
    function.setName(expected_name, SourceType.USER_DEFINED)
    options = argparse.Namespace(interleave=False, strictFailure=True, debugOps=False,
                                 typeCheck=True, prependProgName=False)
    info = LiftInfo(0, currentProgram.getLanguage(), options, scriptobj=this)
    name, text = liftFunc(currentProgram, function, info)
    output = output_dir / (name + ".v")
    output.write_text(text)
    println(f"Written: {output}")
