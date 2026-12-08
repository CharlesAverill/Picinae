#@category Picinae
#@runtime PyGhidra
"""Lift each matching function with pcode2coq, continuing past failures.

Same options as tools/ghidra-lifter/pcode2coq_headless.py --globalAddressing --typeCheck,
plus staticMemory=False (no generated SMCorrect section; see README), but one function's failure is recorded (lift_failures.txt) instead of aborting the batch.
Script args: <lifter dir> <output dir> <regex>
Also writes lift_index.txt: <function> <entry address> <status>.
"""

import pathlib
import re
import sys
import traceback
import types

lifter_dir, out_dir, regex = list(this.getScriptArgs())
sys.path.insert(0, lifter_dir)
from pcode2coq_lib import LiftInfo, liftFunc  # noqa: E402

args = types.SimpleNamespace(
    symbol=None, functionRegex=regex, liftAll=False,
    globalAddressing=True, typeCheck=True, strictFailure=False,
    interleave=False, debugOps=False, outputDir=pathlib.Path(out_dir),
    prependProgName=False, staticMemory=False, l35=True,
)
out = pathlib.Path(out_dir)
out.mkdir(parents=True, exist_ok=True)
pat = re.compile(regex)
index, failures, seen = [], [], set()
for f in currentProgram.getFunctionManager().getFunctionsNoStubs(True):
    name = str(f.getName())
    if not pat.search(name):
        continue
    entry = "0x%x" % f.getEntryPoint().getOffset()
    try:
        info = LiftInfo(0, currentProgram.getLanguage(), args, scriptobj=this)
        prog, text = liftFunc(currentProgram, f, info)
        if prog in seen:
            # Same name at a second address (glibc symbol versions, e.g. cfgetospeed@@GLIBC_2.42
            # and cfgetospeed@GLIBC_2.2.5): keep both, suffixing the later one with its entry.
            new = prog.replace("_amd64", "_%s_amd64" % entry) if prog.endswith("_amd64") else prog + "_" + entry
            text = re.sub(r"\b%s\b" % re.escape(prog), new, text)
            prog = new
        seen.add(prog)
        (out / (prog + ".v")).write_text(text)
        index.append("%s %s ok %s.v" % (name, entry, prog))
        println("Written: %s" % (out / (prog + ".v")))
    except Exception as e:
        index.append("%s %s FAILED %s" % (name, entry, str(e).splitlines()[0] if str(e) else type(e).__name__))
        failures.append("== %s @ %s\n%s" % (name, entry, traceback.format_exc()))
        println("FAILED: %s @ %s: %s" % (name, entry, e))
logdir = out / "lifter"
(logdir / "lift_index.txt").write_text("\n".join(index) + "\n")
(logdir / "lift_failures.txt").write_text("\n".join(failures) + "\n")
