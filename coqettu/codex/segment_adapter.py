"""Map the exact Ghidra i386 GS linear-base register to Picinae's name.

Ghidra 12.0 x86 ia.sinc defines SIZE=4 in i386 mode and two SIZE registers
at register-space offset0x110: FS_OFFSET, GS_OFFSET. Its segWide GS operand
exports GS_OFFSET as the linear base. Picinae_i386 calls that 32-bit base
R_GS_BASE. No selector register, other architecture, or partial view is aliased.
"""


def segment_alias(arch, name, space, offset, size):
    if arch != "i386" or name != "R_GS_OFFSET":
        return name
    if (space, offset, size) != ("register", 0x114, 4):
        raise ValueError("Unexpected Ghidra i386 GS_OFFSET register layout")
    return "R_GS_BASE"
