#@category Picinae
#@runtime PyGhidra
"""Create functions for the symbols matching a regex, without auto-analysis.

The one-time import (import.ps1) ran out of its 4-hour analysis budget inside the DWARF
analyzer, so the saved program has symbols but no disassembly or functions.  Re-analyzing
the whole 357 MB vmlinux is unnecessary: none of the pilot functions has a jump table (checked
with objdump), so disassembling from each ELF symbol and following flow gives the complete
body.  Pass 1 disassembles and creates every matching function; pass 2 recomputes each body
so it stops at the entries of the others (tail calls such as kstrtoull -> _kstrtoull).
Run as a -preScript before lift_each.py; with -readOnly nothing is saved.
Script args: <regex over symbol names>
"""

import re

from ghidra.app.cmd.disassemble import DisassembleCommand
from ghidra.app.cmd.function import CreateFunctionCmd
from ghidra.program.model.symbol import SourceType, SymbolType

(regex,) = list(this.getScriptArgs())
pat = re.compile(regex)
fm = currentProgram.getFunctionManager()
st = currentProgram.getSymbolTable()

targets = []
for sym in st.getAllSymbols(True):
    if sym.getSymbolType() not in (SymbolType.LABEL, SymbolType.FUNCTION):
        continue
    name = str(sym.getName())
    if pat.search(name) and currentProgram.getMemory().getBlock(sym.getAddress()) is not None \
            and currentProgram.getMemory().getBlock(sym.getAddress()).isExecute():
        targets.append((name, sym.getAddress()))

for name, addr in targets:
    # DWARF import already made most of these functions, but with no instructions under them
    # (1-byte bodies), so disassemble unconditionally.
    DisassembleCommand(addr, None, True).applyTo(currentProgram, monitor)
    if fm.getFunctionAt(addr) is None:
        cmd = CreateFunctionCmd(name, addr, None, SourceType.IMPORTED)
        if not cmd.applyTo(currentProgram, monitor):
            println("mkfuncs: could not create %s @ %s: %s" % (name, addr, cmd.getStatusMsg()))
for name, addr in targets:
    f = fm.getFunctionAt(addr)
    if f is not None:
        CreateFunctionCmd.fixupFunctionBody(currentProgram, f, monitor)
        println("mkfuncs: %s @ %s body %d bytes" % (name, addr, f.getBody().getNumAddresses()))
