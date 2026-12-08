#@author UTD-SL2lab
#@category PCode
#@keybinding
#@menupath
#@toolbar
#@runtime PyGhidra

# TODO: use consistent style. var names, spacing, calls
# TODO: better names

import java # jpype
import functools
import argparse
import pathlib
import logging
import sys
import ghidra.app.util.demangler.DemanglerUtil as DemanglerUtil

# local
import translationConstants as const

# typing
# TODO: import more typing info
import ghidra.program.model.pcode.PcodeOp as PcodeOp
import ghidra.app.plugin.processors.sleigh.SleighLanguage as SleighLanguage
#import ghidra.app.util.DisplayableEol as DisplayableEol
import ghidra.program.model.address.AddressSpace as AddrSpace
import ghidra.program.model.pcode.Varnode as Varnode
import ghidra.program.model.pcode.VarnodeTranslator as VarnodeTranslator
from ghidra.program.model.scalar import Scalar as ghidraScalar
from ghidra.app.util import PseudoDisassembler

# Clear the console on every run
from ghidra.util import Msg
from ghidra.app.script import GhidraScript
from ghidra.app.services import ConsoleService

# TODO: split up? this does more than just package sleigh objects and metadata
class LiftInfo:
  baseAddr : int
  lang : SleighLanguage
  vt : VarnodeTranslator
  space : AddrSpace
  spaceMod : int # addr space size
  memBits : int # word size
  endness : str
  picArch : str
  typctxPrefix : str
  typctx : dict
  typctxBase : dict
  reg_whitelist : list
  bitreg_list : list # 1-bit registers
  bytreg_list : list # 8-bit registers
  interleave : bool
  strictFailure : bool
  debugOps : bool
  typeCheck : bool
  staticMemory : bool
  prependProgName : bool
  scriptobj : GhidraScript

  def __init__(self, baseAddr, lang, args, scriptobj):
    self.baseAddr = baseAddr
    self.lang = lang
    self.vt = VarnodeTranslator(lang)
    self.space = lang.getDefaultSpace()
    self.spaceMod = (2**self.space.getSize())
    self.memBits = self.space.getAddressableUnitSize() * 8
    self.bytreg_list = []
    self.bitreg_list = []
    self.typctxBase = {}
    self.interleave = args.interleave
    self.strictFailure = args.strictFailure
    self.debugOps = args.debugOps
    self.typeCheck = args.typeCheck
    # Picinae patch: the generated "Static Memory Hypotheses" section (SMCorrect) can
    # exhaust memory in Rocq or fail; staticMemory=False leaves it out.
    self.staticMemory = getattr(args, 'staticMemory', True)
    self.prependProgName = getattr(args, 'prependProgName', False)
    # Picinae patch: emit the IL of the glibc 2.35 lifts (see l35_* at the end).
    self.l35 = getattr(args, 'l35', False)
    self.scriptobj = scriptobj
    if lang.isBigEndian():
      self.endness = 'BigE'
    else: # Assuming there's no "MiddleE" arches
      self.endness = 'LittleE'

    match lang.getLanguageID().getIdAsString():
      case 'AARCH64:LE:64:v8A':
        self.picArch = 'armv8'
        self.typctxPrefix = 'arm8'
        self.typctxBase = const.arm8typctx
        self.reg_whitelist = const.arm8_PicRegs
        self.bytreg_list = const.arm8_BytRegs
      case 'ARM:LE:32:v8':
        self.picArch = 'armv7'
        self.typctxPrefix = 'arm7'
        self.typctxBase = const.arm7typctx
        self.reg_whitelist = const.arm7_PicRegs
        self.bitreg_list = const.arm7_BitRegs
      case 'eBPF:LE:64:default':
        self.picArch = 'ebpf'
        self.typctxPrefix = 'ebpf'
        # TODO: Add ebpf type context
        self.reg_whitelist = const.ebpf_PicRegs
      case 'x86:LE:64:default':
        self.picArch = 'amd64'
        self.typctxPrefix = 'x64'
        self.typctxBase = const.amd64typctx
        self.reg_whitelist = const.amd64_PicRegs
        self.bitreg_list = const.amd64_BitRegs
      case 'x86:LE:32:default':
        self.picArch = 'i386'
        self.typctxPrefix = 'x86'
        self.typctxBase = const.i386typctx
        self.reg_whitelist = const.i386_PicRegs
        self.bitreg_list = const.i386_BitRegs
      case 's390:BE:64:default':
        self.picArch = 's390x'
        self.typctxPrefix = 's390x'
        self.typctxBase = const.s390xtypctx
        self.reg_whitelist = const.s390x_PicRegs
        self.bytreg_list = const.s390x_BytRegs
      case 'CHERIoT:LE:32:default':
        self.picArch = 'cheriot'
        self.typctxPrefix = 'cheriot'
        self.typctxBase = const.cheriottypctx
        self.reg_whitelist = const.cheriot_PicRegs
        self.bytreg_list = const.cheriot_BytRegs
      case 'SuperH:BE:32:SH-2':
        self.picArch = 'sh2'
        self.typctxPrefix = 'sh2'
        self.typctxBase = const.sh2typctx
        self.reg_whitelist = const.sh2_PicRegs
      case 'OKI66K:LE:16:nX-8-500S':
        self.picArch = 'oki66k'
        self.typctxPrefix = 'oki66k'
        self.typctxBase = const.oki66ktypctx
        self.reg_whitelist = const.oki66k_PicRegs
        self.bytreg_list = const.oki66k_BytRegs
      case other_arch:
        raise ValueError(f'Unsupported Arch: {other_arch}')
    self.typctx = self.typctxBase.copy()

def write_smem_banner(s:str):
  s += '\n'
  s += '\n(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *'
  s += '\n *                                                         *'
  s += '\n *               Static Memory Hypotheses                  *'
  s += '\n *                                                         *'
  s += '\n * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)'
  return s

def write_welltyped_banner(s:str):
  s += '\n'
  s += '\n(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *'
  s += '\n *                                                         *'
  s += '\n *                  Well-typed Theorem                     *'
  s += '\n *                                                         *'
  s += '\n * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)'
  return s

def memorySpace(info: LiftInfo, vn):
    if vn.isConstant():
      space = info.lang.getAddressFactory().getAddressSpace(vnOffset(vn))
    elif vn.isAddress():
      space = vn.getAddress().getAddressSpace()
    else:
      raise ValueError(f'Cannot determine memory space for {vn}')
    if space is None:
      raise ValueError(f'Unknown memory space for {vn}')
    return space


def memoryVar(info: LiftInfo, vn) -> str:
    if info.picArch not in ('cheriot', 'oki66k'):
      return f'V_MEM{info.space.getSize()}'
    space_name = memorySpace(info, vn).getName()
    if info.picArch == 'oki66k':
      variables = {'rom': 'V_ROM32', 'ram': 'V_RAM16'}
    else:
      variables = {
        'ram': 'V_MEM32',
        'tagram': 'V_CTAGRAM',
        'revocation': 'V_CREVOCATION',
        'csreg': 'V_CSR',
      }
    if space_name not in variables:
      raise ValueError(f'Unmodeled {info.picArch} memory space: {space_name}')
    return variables[space_name]


def memoryTypeWidth(info: LiftInfo, space) -> int:
    return 8 * 2**space.getSize()


def memoryAddr(info: LiftInfo, space, addr_vn) -> str:
    if addr_vn.isAddress():
      exp = f'Word 0x{vnOffset(addr_vn):x} {space.getSize()}'
    else:
      exp = vnToExp(info, addr_vn)
    if info.picArch == 'cheriot' and space.getName() == 'csreg':
      width = info.space.getSize()
      if not addr_vn.isAddress() and vnWidth(info, addr_vn) != width:
        exp = f'Cast CAST_UNSIGNED {width} ({exp})'
      shift = space.getAddressableUnitSize().bit_length() - 1
      if 1 << shift != space.getAddressableUnitSize():
        raise ValueError('Cannot scale a non-power-of-two memory word size')
      exp = f'BinOp OP_LSHIFT ({exp}) (Word {shift} {width})'
    return exp


# convert pcode varnode to picinae var
def vnToVar(info: LiftInfo, vn) -> str:
    if vn.isUnique():
      return f'(V_TEMP 0x{vnOffset(vn):x})'
    elif vn.isRegister():
      # DEBUG
      #vt = VarnodeTranslator(info.lang)
      #print(vn.toString())
      #print(vt.getRegister(vn).toString() + " " + vt.getRegister(vn).getAliases().toString())

      name = vn.toString(info.lang).upper()
      if info.picArch == 'armv7':
        name = const.arm7_RegAliases.get(name, name)
      if info.picArch == 's390x' and name.startswith('A') and name[1:].isdigit():
        name = 'AR' + name[1:]
      return f'R_{name}'
    # FIXME: subregs may be true for isAddress()
    elif vn.isConstant():
      return f'V_MEM{info.space.getSize()}'
    elif vn.isAddress():
      return memoryVar(info, vn)
    else:
      raise ValueError(f'Cannot convert {vn} to Picinae variable')

def isBaseReg(info: LiftInfo, vn):
  try:
    reg = info.vt.getRegister(vn)
    return (reg.isBaseRegister() and reg.getOffset() == vn.getOffset()
            and reg.getBitLength() == vn.getSize() * 8)
  except:
    return False
def vnToBase(info: LiftInfo, vn) -> Varnode:
  # Assuming varnodes are aligned within their parent register at an
  # offset equal to their size, we subtract the size from the address
  # until we find a base register. We impose 2 sanity checks:
  #   1. Subtract only a finite number of times, equal to the size of the largest register in bytes.
  #   2. Double check the base register contains the argument register.
  if isBaseReg(info, vn) or vn.isUnique():
    return vn
  vn_addr=vn.getAddress()
  def newVn(addr,size):
    # We build a new address using the address of the argument
    # to make sure they live in the same address space (e.g. 'register')
    return Varnode(vn_addr.getNewAddress(addr),size)
  for i in range(2**7+1):
    base_addr = vn.offset - i * vn.size
    for p in range(7+1):
      maybe_base = newVn(base_addr, 2**p)
      if isBaseReg(info, maybe_base) and \
         base_addr <= vn.offset and base_addr + 2**p >= vn.offset + vn.size:
        return maybe_base
  print(f'(* DEBUG: Could not find base for {vn} *)')
  return vn


def uniqueBase(info: LiftInfo, vn) -> Varnode:
  # Picinae patch: the temp name ignores size, so a narrower piece at a temp's own
  # offset (SLEIGH `t[0,8]`) used to be read as the whole temp.  Only a temp recorded
  # at most as wide as the varnode is the varnode itself (1-bit booleans included).
  if not vn.isUnique():
    return vn
  known = info.typctx.get(vnToVar(info, vn))
  if known is not None and known <= vn.getSize() * 8:
    return vn
  offset = vnOffset(vn)
  candidates = []
  for name, width in info.typctx.items():
    if not name.startswith('(V_TEMP 0x') or not name.endswith(')'):
      continue
    base_offset = int(name[10:-1], 16)
    if base_offset <= offset and base_offset + width//8 >= offset + vn.getSize():
      candidates.append((width, base_offset))
  if not candidates:
    return vn
  width, base_offset = min(candidates)
  return Varnode(vn.getAddress().getNewAddress(base_offset), width//8)


def vnWidth(info: LiftInfo, vn) -> int:
  """Width of the Picinae expression emitted for a varnode."""
  if vn.isUnique():
    if uniqueBase(info, vn) != vn:
      return vn.getSize() * 8
    return info.typctx.get(vnToVar(info, vn), vn.getSize() * 8)
  if vn.isRegister() and isBaseReg(info, vn):
    return info.typctx.get(vnToVar(info, vn), vn.getSize() * 8)
  # Subregisters emit Extract; constants and loads use the varnode's size.
  return vn.getSize() * 8


# convert pcode varnode to picinae exp
def vnToExp(info: LiftInfo, vn, lhs_width=None) -> str:
    if vn.isUnique():
      base = uniqueBase(info, vn)
      if base != vn:
        low = (vnOffset(vn) - vnOffset(base)) * 8
        exp = f'Extract {low + vn.getSize()*8 - 1} {low} (Var {vnToVar(info, base)})'
        if lhs_width is not None and lhs_width != vn.getSize()*8:
          cast = 'CAST_LOW' if lhs_width < vn.getSize()*8 else 'CAST_UNSIGNED'
          exp = f'Cast {cast} {lhs_width} ({exp})'
        return exp
      if lhs_width is None:
        return f'Var {vnToVar(info, vn)}'
      elif lhs_width < vnWidth(info, vn):
        return f'Extract {lhs_width-1} 0 (Var {vnToVar(info, vn)})'
      elif lhs_width > vnWidth(info, vn):
        return f'Cast CAST_UNSIGNED {lhs_width} (Var {vnToVar(info, vn)})'
      else:
        return f'Var {vnToVar(info, vn)}'
    elif vn.isRegister():
      reg = info.vt.getRegister(vn)
      if reg and isBaseReg(info, vn):
        return f'Var {vnToVar(info, vn)}'
      else:
        vnbase = vnToBase(info,vn)
        base_addr = vnbase.getOffset()
        vn_offset = vn.getAddress().subtract(base_addr).getOffset()
        high_bit = (vn_offset + vn.size) * 8 - 1
        low_bit = vn_offset * 8
        return f'Extract {high_bit} {low_bit} (Var {vnToVar(info,vnToBase(info,vn))})'
    elif vn.isConstant():
      w = vn.getSize() * 8 if lhs_width is None else lhs_width
      return f'Word 0x{vnOffset(vn):x} {w}'
    # FIXME: subregs may be true for isAddress()
    elif vn.isAddress(): # handles mem references
    # Picinae uses BYTEwidth for load/store sizes
      space = memorySpace(info, vn)
      address = f'Word 0x{vnOffset(vn):x} {space.getSize()}'
      if info.picArch == 'cheriot' and space.getName() == 'csreg':
        address = f'BinOp OP_LSHIFT ({address}) (Word 2 {info.space.getSize()})'
      return f'Load (Var {memoryVar(info, vn)}) ({address}) {info.endness} {vn.getSize()}'
    else:
      raise ValueError(f'Cannot convert {vn} to Picinae expression')

def vnBitReg(info: LiftInfo, vn):
  return vnToVar(info,vn) in getattr(info, 'bitreg_list', [])

# Ops that give the same 0/1 result on 0/1 operands whether computed in 1 bit or wider.
BIT_EXACT_OPS = {PcodeOp.INT_AND, PcodeOp.INT_OR, PcodeOp.INT_XOR,
                 PcodeOp.BOOL_AND, PcodeOp.BOOL_OR, PcodeOp.BOOL_XOR,
                 PcodeOp.INT_EQUAL, PcodeOp.INT_NOTEQUAL, PcodeOp.INT_LESS, PcodeOp.INT_LESSEQUAL}

def binopWidth(info: LiftInfo, vn1, vn2, bitout: bool = False, op=None) -> int:
  # Picinae patch: a 1-bit operand (a flag or a p-code boolean) used to make the whole
  # operation 1 bit wide, so `zext(a == b) * 0xff` gave 0/1.  Compute in 1 bit only when
  # both operands are 0/1 and the op is exact on 0/1; otherwise use the p-code width.
  if bitout:
    return 1
  w1, w2 = vnWidth(info, vn1), vnWidth(info, vn2)
  if w1 != 1 and w2 != 1:
    return w1
  def bit(vn, w):
    return w == 1 or (vn.isConstant() and vnOffset(vn) <= 1)
  if bit(vn1, w1) and bit(vn2, w2) and op in BIT_EXACT_OPS:
    return 1
  return max(w1, vn1.getSize() * 8)


def binopOperands(info: LiftInfo, vn1, vn2, bitout: bool = False, op=None):
  """Give both operands the same width, preserving Picinae's one-bit flags."""
  w = binopWidth(info, vn1, vn2, bitout, op)
  def operand(vn):
    if vn.isConstant() and vnWidth(info, vn) <= w:
      return vnToExp(info, vn, lhs_width=w)
    exp = vnToExp(info, vn)
    width = vnWidth(info, vn)
    if width != w:
      cast = 'CAST_LOW' if width > w else 'CAST_UNSIGNED'
      return f'Cast {cast} {w} ({exp})'
    return exp
  return operand(vn1), operand(vn2), w


# converts pcode binops to picinae binops
def toBinopExp(info: LiftInfo, opConvert: dict, binop: PcodeOp, vn1, vn2, bitout:bool = False) -> str:
  exp1, exp2, _ = binopOperands(info, vn1, vn2, bitout, binop)
  return f'BinOp {opConvert.get(binop)} ({exp1}) ({exp2})'


# Cast the expression to a single bit when writing to a bit register.
# TODO: change the var input to a varnode so mv_stmt can handle the logic of finding
# the base register and casting to its bitwidth.
def mv_stmt(var: str, exp: str, info:LiftInfo, cast_unsigned=None, cast_signed=None, cast_low=None, cast_high=None, w=None) -> str:
  if var in info.bitreg_list:
    info.typctx[var] = 1
    return f'Move {var} (Cast CAST_LOW 1 ({exp}))'
  if var in info.bytreg_list and w is not None and w < 8:
    cast_unsigned = 8
  if cast_unsigned is not None:
    info.typctx[var]=cast_unsigned
    return f'Move {var} (Cast CAST_UNSIGNED {cast_unsigned} ({exp}))'
  if cast_signed is not None:
    info.typctx[var]=cast_signed
    return f'Move {var} (Cast CAST_SIGNED {cast_signed} ({exp}))'
  if cast_low is not None:
    info.typctx[var]=cast_low
    return f'Move {var} (Cast CAST_LOW {cast_low} ({exp}))'
  if cast_high is not None:
    info.typctx[var]=cast_high
    return f'Move {var} (Cast CAST_HIGH {cast_high} ({exp}))'
  if w is None:
    raise ValueError(f'Missing expression width for {var}')
  info.typctx[var]=w
  return f'Move {var} ({exp})'


def storeValue(info: LiftInfo, vn) -> str:
  width = vn.getSize() * 8
  cast = 'CAST_LOW' if vnWidth(info, vn) > width else 'CAST_UNSIGNED'
  return f'Cast {cast} {width} ({vnToExp(info, vn)})'


def memoryOutputStmt(info: LiftInfo, out, exp: str) -> str:
  space = memorySpace(info, out)
  memory = memoryVar(info, out)
  address = memoryAddr(info, space, out)
  width = out.getSize() * 8
  return mv_stmt(memory,
      f'Store (Var {memory}) ({address}) (Cast CAST_UNSIGNED {width} ({exp})) {info.endness} {out.getSize()}',
      info, w=memoryTypeWidth(info, space))


def regAssignStmt(info: LiftInfo, out, exp: str, exp_width: int) -> str:
  out_width = out.getSize() * 8
  if out.isUnique():
    # Picinae patch: a write to part of a temp already assigned in this instruction
    # (SLEIGH `t[8,8] = x`) is merged into that temp, like a subregister write.
    base = uniqueBase(info, out)
    if base == out and exp_width == 1 and out_width == 8:
      return mv_stmt(vnToVar(info, out), exp, info, w=1)   # p-code boolean
  else:
    base = vnToBase(info, out)
  if out == base:
    if exp_width != out_width:
      cast = 'CAST_LOW' if exp_width > out_width else 'CAST_UNSIGNED'
      exp = f'Cast {cast} {out_width} ({exp})'
    return mv_stmt(vnToVar(info, out), exp, info, w=out_width)
  if exp_width > out_width:
    exp = f'Cast CAST_LOW {out_width} ({exp})'
  base_width = base.getSize() * 8
  first_byte = out.getOffset() - base.getOffset()
  last_byte = first_byte + out.getSize() - 1
  mask = ''.join(reversed(['00' if first_byte <= i <= last_byte else 'FF'
                           for i in range(base.getSize())]))
  old = f'BinOp OP_AND (Var {vnToVar(info, base)}) (Word 0x{mask} {base_width})'
  new = f'Cast CAST_UNSIGNED {base_width} ({exp})'
  shifted = f'BinOp OP_LSHIFT ({new}) (Word {first_byte*8} {base_width})'
  combined = f'BinOp OP_OR ({shifted}) ({old})'
  return mv_stmt(vnToVar(info, base), combined, info, w=base_width)


def assignStmt(info: LiftInfo, out, exp: str, exp_width: int) -> str:
  """Assign exp to any output varnode: memory, base or sub-register, or temp."""
  if out.isAddress() and not out.isRegister():
    width = out.getSize() * 8
    if exp_width > width:
      exp = f'Cast CAST_LOW {width} ({exp})'
    return memoryOutputStmt(info, out, exp)
  return regAssignStmt(info, out, exp, exp_width)


def pcodeExp(info: LiftInfo, vn):
  """vn as an expression of its p-code width (widens 1-bit flags and booleans)."""
  w, pw = vnWidth(info, vn), vn.getSize() * 8
  exp = vnToExp(info, vn)
  if w != pw:
    exp = f'Cast {"CAST_LOW" if w > pw else "CAST_UNSIGNED"} {pw} ({exp})'
  return exp, pw


def abs_jmp_dest(info: LiftInfo, vn) -> str:
  if vn.isAddress(): #ram
  # varnode size for direct jumps (BRANCH, CALL) is irrelevant
  # use all bits to account for relative addressing wraparound
    return f'Word 0x{to_pic_addr(info, vnOffset(vn)):x} {info.space.getSize()}'
  elif vn.isConstant():
    if info.strictFailure:
      raise NotImplementedError("Relative pcode jump detected")
    return None
  else:
    raise ValueError("Invalid address space type for jmp dest.")


def jmp_stmt(exp: str) -> str:
  if exp is None:
    return 'Nop (* Relative pcode jump detected *)'
  return f'Jmp ({exp})'

# given reg is in whitelisted registers for the picinae arch
def modeledReg(info: LiftInfo, regVn) -> bool:
  return vnToVar(info, regVn) in info.reg_whitelist


#Scarry and Sborrow use large, confusing expressions to calculate overflow conditions
#These are written to follow exactly the c++ code ghidra uses to emulate them.
#to improve readability and prevent bugs, effort has been made to structure the
#following functions to look analagous to their c++ counterparts:
def scarry_exp(info: LiftInfo, in1: Varnode, in2: Varnode) -> str:
  exp1, exp2, w = binopOperands(info, in1, in2)
  in1_exp, in2_exp = f'({exp1})', f'({exp2})'
  shift_amt = f'(Word {w-1} {w})'

  res = f'(BinOp OP_PLUS {in1_exp} {in2_exp})'

  a = f'(BinOp OP_AND (BinOp OP_RSHIFT {in1_exp} {shift_amt}) (Word 1 {w}))'
  b = f'(BinOp OP_AND (BinOp OP_RSHIFT {in2_exp} {shift_amt}) (Word 1 {w}))'
  r = f'(BinOp OP_AND (BinOp OP_RSHIFT {res} {shift_amt}) (Word 1 {w}))'

  r = f'(BinOp OP_XOR {r} {a})'
  a = f'(BinOp OP_XOR {a} {b})'
  a = f'(BinOp OP_XOR {a} (Word 1 {w}))'
  r = f'(BinOp OP_AND {r} {a})'

  #cast 1bit to 8bits to reflect the pcode semantics of a return value of size 1byte
  cast = 'CAST_UNSIGNED' if w < 8 else 'CAST_LOW'
  return f'Cast {cast} 8 {r}'


def sborrow_exp(info: LiftInfo, in1: Varnode, in2: Varnode) -> str:
  exp1, exp2, w = binopOperands(info, in1, in2)
  in1_exp, in2_exp = f'({exp1})', f'({exp2})'
  shift_amt = f'(Word {w-1} {w})'

  res = f'(BinOp OP_MINUS {in1_exp} {in2_exp})'

  a = f'(BinOp OP_AND (BinOp OP_RSHIFT {in1_exp} {shift_amt}) (Word 1 {w}))'
  b = f'(BinOp OP_AND (BinOp OP_RSHIFT {in2_exp} {shift_amt}) (Word 1 {w}))'
  r = f'(BinOp OP_AND (BinOp OP_RSHIFT {res} {shift_amt}) (Word 1 {w}))'

  a = f'(BinOp OP_XOR {a} {r})'
  r = f'(BinOp OP_XOR {r} {b})'
  r = f'(BinOp OP_XOR {r} (Word 1 {w}))'
  a = f'(BinOp OP_AND {a} {r})'

  #cast 1bit to 8bits to reflect the pcode semantics of a return value of size 1byte
  cast = 'CAST_UNSIGNED' if w < 8 else 'CAST_LOW'
  return f'Cast {cast} 8 {a}'


def to_stmt(info: LiftInfo, op) -> str:
  # Should we make the output register the base register in all cases?
  out = op.getOutput()
  ins = op.getInputs()

  badRegs = [vnToVar(info, vn) for vn in (list(ins) + [out]) if (vn and vn.isRegister() and not modeledReg(info, vnToBase(info, vn)))]

  if badRegs:
    # comma-separated bad registers
    csBadRegs = functools.reduce(lambda a, x: f'{a} {x}', badRegs, '')
    if (info.strictFailure):
      raise NotImplementedError(f'Unmodeled Regs:{csBadRegs}')
    else:
      return f'Nop (* Unmodeled Regs:{csBadRegs} *)'
  elif info.l35 and info.picArch == 'amd64':
    return l35_stmt(info, op)
  else:
    match op.getOpcode():
      # Jmp
      case PcodeOp.BRANCH \
      | PcodeOp.CALL:
        return jmp_stmt(abs_jmp_dest(info, ins[0]))
      case PcodeOp.CBRANCH:
        # pcode byte -> picinae bit. Bools in ghidra are either 0 or 1, so this is valid
        return f'If (Cast CAST_LOW 1 ({vnToExp(info, ins[1])})) (\n\t\t{jmp_stmt(abs_jmp_dest(info, ins[0]))}\n\t) (* else *) (\n\t\tNop\n\t)'
      case PcodeOp.BRANCHIND \
      | PcodeOp.CALLIND \
      | PcodeOp.RETURN:
        return jmp_stmt(vnToExp(info, ins[0]))

      # Memory Ops
      case PcodeOp.COPY:
        if out.isAddress():
          space = memorySpace(info, out)
          memory = memoryVar(info, out)
          address = memoryAddr(info, space, out)
          value = storeValue(info, ins[0])
          return mv_stmt(memory,
              f'Store (Var {memory}) ({address}) ({value}) {info.endness} {ins[0].getSize()}',
              info, w=memoryTypeWidth(info, space))
        return regAssignStmt(info, out, vnToExp(info, ins[0]), vnWidth(info, ins[0]))

      case PcodeOp.LOAD:
        # NOTE: address spaces for input0, input1, and output could technically all differ
        # TODO: If available cast the address to the byte-width of the source varnode (memory we're loading from, ins[0])
        #   "The data in input1 is interpreted as an unsigned offset and should have the same size as the space referred to by the"
        space = memorySpace(info, ins[0])
        load_addr_vn = memoryAddr(info, space, ins[1])
        new_val = f'Load (Var {memoryVar(info, ins[0])}) ({load_addr_vn}) {info.endness} {out.getSize()}'
        # FIXME: Verify temporary variables in pcode are write-once, otherwise need more complicated logic
        # when writing to a temp variable to make sure Coq doesn't try to read it before it gets written to
        # otherwise it won't typecheck (the uninitialized temp variable won't have a bitwidth)
        if isBaseReg(info, out) or out.isUnique():
          return mv_stmt(vnToVar(info, out),
               # FIXME: old code. didn't handle unique, regs
               # f'Load (Var {vnToVar(info, ins[0])}) (Word {vnOffset(ins[1])} {info.space.getSize()}) {info.endness} {out.getSize()}')
               # FIXME: might be wrong for explicit addresses?
               # FIXME: factor out Cast into vnToExp subregister routines
               new_val, info, w=out.getSize()*8)
        else:
          #                   |-------------------------        combined_val         ---------------------|
          #                   |--------  shifted_subreg  ------|      |--------  masked_old_val  ---------|
          #                   | - new_val ---|    |-out.offset-|      |-    __    -|    |- zero_mask_exp -|
          # base register := (new_subreg_value <<  subreg_offset) .| (base_reg_value .&     subreg_mask   )
          base_reg = vnToBase(info,out)
          base_bytes = base_reg.size
          subreg_first_byte = out.offset - base_reg.offset
          subreg_last_byte = subreg_first_byte + out.size - 1
          zero_mask = ''.join(reversed(['00' if subreg_first_byte <= i <= subreg_last_byte else 'FF' for i in range(base_bytes)]))
          zero_mask_exp = f'Word 0x{zero_mask} {base_bytes * 8}'
          masked_old_val = f'BinOp OP_AND (Var {vnToVar(info, base_reg)}) ({zero_mask_exp})'
          cast_new_val = f'Cast CAST_UNSIGNED {base_bytes*8} ({new_val})'
          shifted_subreg = f'BinOp OP_LSHIFT ({cast_new_val}) (Word {subreg_first_byte*8} {base_bytes*8})'
          combined_val = f'BinOp OP_OR ({shifted_subreg}) ({masked_old_val})'
          return mv_stmt(vnToVar(info,base_reg), combined_val, info, w=base_bytes*8)
      case PcodeOp.STORE:
        space = memorySpace(info, ins[0])
        memory = memoryVar(info, ins[0])
        address = memoryAddr(info, space, ins[1])
        return mv_stmt(memory,
             f'Store (Var {memory}) ({address}) ({storeValue(info, ins[2])}) {info.endness} {ins[2].getSize()}',
             info, w=memoryTypeWidth(info, space))

      # Simple BinOps
      case binop if binop in const.simpBinopTrans:
        if out.isAddress():
          return memoryOutputStmt(info, out,
              toBinopExp(info, const.simpBinopTrans, binop, ins[0], ins[1]))
        bitout = vnBitReg(info, out)
        width = binopWidth(info, ins[0], ins[1], bitout, binop)
        return regAssignStmt(info, out,
          toBinopExp(info, const.simpBinopTrans, binop, ins[0], ins[1], bitout=bitout),
          width)

      # Comparisons produce one bit; byte-sized architecture flags need widening.
      case binop if binop in const.bitBinopTrans:
        binExp = toBinopExp(info, const.bitBinopTrans, binop, ins[0], ins[1])
        var_out = vnToVar(info, out)
        if var_out in info.bytreg_list:
          return mv_stmt(vnToVar(info, out), binExp, info, cast_unsigned=8)
        elif out.isUnique() or vnBitReg(info, out):
          return mv_stmt(vnToVar(info, out), binExp, info, w=1)
        else:  # Picinae patch: e.g. SETcc AL, merged into RAX
          return assignStmt(info, out, binExp, 1)

      # Complex BinOps
      # Picinae patch: these used to Move the result into the *base* register at the
      # result's width (e.g. NEG EAX: RAX := 32-bit value, ill-typed).  They now go
      # through assignStmt, which merges a subregister result into its base register.
      case PcodeOp.PIECE:
        (e0, w0), (e1, w1) = pcodeExp(info, ins[0]), pcodeExp(info, ins[1])
        return assignStmt(info, out, f'Concat ({e0}) ({e1})', w0 + w1)
      case PcodeOp.SUBPIECE:
        e0, w0 = pcodeExp(info, ins[0])
        ow = out.getSize() * 8
        shifted = f'BinOp OP_RSHIFT ({e0}) (Word {vnOffset(ins[1])*8} {w0})'
        if ow < w0:
          shifted = f'Cast CAST_LOW {ow} ({shifted})'
        return assignStmt(info, out, shifted, min(ow, w0))
      case PcodeOp.INT_CARRY:
        out = vnToBase(info, out)
        exp1, exp2, _ = binopOperands(info, ins[0], ins[1])
        # intOp = lambda x,y: f'BinOp OP_PLUS ({vnToExp(info, x)}) ({vnToExp(info, y)})'
        # return f'Cast CAST_UNSIGNED 8 (BinOp OP_LT ({intOp(op.inputs[0],op.inputs[1])}) ({vnToExp(info, op.inputs[0])}))'
        return mv_stmt(vnToVar(info, out),
                 f'BinOp OP_LT (BinOp OP_PLUS ({exp1}) ({exp2})) ({exp1})', info, cast_unsigned=8)
      case PcodeOp.INT_SCARRY:
        out = vnToBase(info, out)
        return mv_stmt(vnToVar(info, out),
                 scarry_exp(info, ins[0], ins[1]), info, w=8)
      case PcodeOp.INT_SBORROW:
        out = vnToBase(info, out)
        return mv_stmt(vnToVar(info, out),
                 sborrow_exp(info, ins[0], ins[1]), info, w=8)

      # UnOps
      # NOTE: some may require cast wrappings at some point?
      case PcodeOp.INT_ZEXT:
        e0, w0 = pcodeExp(info, ins[0])
        ow = out.getSize() * 8
        return assignStmt(info, out, f'Cast CAST_UNSIGNED {ow} ({e0})', ow)
      case PcodeOp.INT_SEXT:
        e0, w0 = pcodeExp(info, ins[0])
        ow = out.getSize() * 8
        return assignStmt(info, out, f'Cast CAST_SIGNED {ow} ({e0})', ow)
      case PcodeOp.POPCOUNT:
        e0, w0 = pcodeExp(info, ins[0])
        ow = out.getSize() * 8
        cast = 'CAST_UNSIGNED' if ow > w0 else 'CAST_LOW'
        return assignStmt(info, out, f'Cast {cast} {ow} (UnOp OP_POPCOUNT ({e0}))', ow)
      case PcodeOp.LZCOUNT:
        e0, w0 = pcodeExp(info, ins[0])
        ow = out.getSize() * 8
        # lzcount = totalBits - bitwidth
        cast = 'CAST_UNSIGNED' if ow > w0 else 'CAST_LOW'
        return assignStmt(info, out,
          f'Cast {cast} {ow} (BinOp OP_MINUS (Word {w0} {w0}) (UnOp OP_BITWIDTH ({e0})))', ow)
      case PcodeOp.INT_2COMP:
        e0, w0 = pcodeExp(info, ins[0])
        return assignStmt(info, out, f'UnOp OP_NEG ({e0})', w0)
      case PcodeOp.INT_NEGATE:
        e0, w0 = pcodeExp(info, ins[0])
        return assignStmt(info, out, f'UnOp OP_NOT ({e0})', w0)
      case PcodeOp.BOOL_NEGATE:
        # Picinae patch: a p-code boolean is 0 or 1, so negation is xor 1 (a bitwise
        # NOT of a byte gives 0xFE/0xFF); for a 1-bit flag or boolean the two agree.
        w0 = vnWidth(info, ins[0])
        return assignStmt(info, out, f'BinOp OP_XOR ({vnToExp(info, ins[0])}) (Word 1 {w0})', w0)

      case PcodeOp.CALLOTHER:
        name = str(info.lang.getUserDefinedOpName(int(vnOffset(ins[0]))))
        # Picinae patch: user ops whose effect Picinae can state.
        if name in ('LOCK', 'UNLOCK') and out is None:
          # LOCK prefix markers: Picinae's semantics are single-threaded, so the locked
          # instruction's own p-code is its whole effect.
          return f'Nop (* {name}: atomicity not modeled *)'
        if name == 'rdtsc' and out is not None:
          # The time-stamp counter is not part of the modeled state: an arbitrary value.
          w = out.getSize() * 8
          return assignStmt(info, out, f'Unknown {w}', w) + ' (* rdtsc *)'
        if info.strictFailure:
          raise NotImplementedError(f'Unmodeled Op: CALLOTHER {name}')
        return f'Nop (* Unmodeled Op: CALLOTHER {name} *)'

      case _:
        if (info.strictFailure):
          raise NotImplementedError(f'Unmodeled Op: {op.getMnemonic()}')
        else:
          return f'Nop (* Unmodeled Op: {op.getMnemonic()} *)'

def stmts_str(info: LiftInfo, ops, next_addr: int) -> str:
  if info.l35 and info.picArch == 'amd64':
    return l35_stmts(info, ops, next_addr)
  if not ops:
    debug_op = '' if not info.debugOps else '\n\t(* No pcode op *)'
    return f'{debug_op}\n\tNop'

  def relative_target(op, index: int) -> int:
    vn = op.getInputs()[0]
    offset = vnOffset(vn)
    bits = vn.getSize() * 8
    if offset & (1 << (bits - 1)):
      offset -= 1 << bits
    if offset <= 0:
      raise NotImplementedError(
        f'Non-positive relative pcode branch at operation {index}; '
        'Picinae cannot represent unbounded loops')
    target = index + offset
    if target > len(ops):
      raise ValueError(
        f'Relative pcode branch target {target} is outside the instruction')
    return target

  class NonNestedBranch(Exception):
    pass

  def lift_range(index: int, stop: int) -> str:
    if index == stop:
      return ''

    op = ops[index]
    opcode = op.getOpcode()
    dest = op.getInputs()[0] if opcode in (
      PcodeOp.BRANCH, PcodeOp.CBRANCH, PcodeOp.CALL) else None
    debug_op = f'\n\t(* {op} *)' if info.debugOps else ''

    if dest is not None and dest.isConstant():
      target = relative_target(op, index)
      if target > stop:
        raise NonNestedBranch(index)
      if opcode in (PcodeOp.BRANCH, PcodeOp.CALL):
        return debug_op + lift_range(target, stop)
      if target == index + 1:
        return debug_op + lift_range(target, stop)

      fallthrough = lift_range(index + 1, target) or '\n\t\tNop'
      stmt = (f'If (Cast CAST_LOW 1 ({vnToExp(info, op.getInputs()[1])})) ('
              f'\n\t\tNop\n\t) (* else *) ({fallthrough}\n\t)')
      rest = lift_range(target, stop)
      separator = ' $;' if rest else ''
      return f'{debug_op}\n\t{stmt}{separator}{rest}'

    stmt = to_stmt(info, op)
    rest = lift_range(index + 1, stop)
    separator = ' $;' if rest else ''
    return f'{debug_op}\n\t{stmt}{separator}{rest}'

  def lift_copied(index: int, conditional_path: bool) -> str:
    if index == len(ops):
      if conditional_path:
        return f'\n\tJmp (Word 0x{next_addr:x} {info.space.getSize()})'
      return ''

    op = ops[index]
    opcode = op.getOpcode()
    dest = op.getInputs()[0] if opcode in (
      PcodeOp.BRANCH, PcodeOp.CBRANCH, PcodeOp.CALL) else None

    if dest is not None and dest.isConstant():
      target = relative_target(op, index)
      if opcode in (PcodeOp.BRANCH, PcodeOp.CALL):
        return lift_copied(target, conditional_path)
      taken = lift_copied(target, True)
      stmt = (f'If (Cast CAST_LOW 1 ({vnToExp(info, op.getInputs()[1])})) ('
              f'{taken}\n\t) (* else *) (\n\t\tNop\n\t)')
    else:
      stmt = to_stmt(info, op)

    debug_op = f'\n\t(* {op} *)' if info.debugOps else ''
    rest = lift_copied(index + 1, conditional_path)
    separator = ' $;' if rest else ''
    return f'{debug_op}\n\t{stmt}{separator}{rest}'

  saved_typctx = info.typctx.copy()
  try:
    return lift_range(0, len(ops)) or '\n\tNop'
  except NonNestedBranch:
    info.typctx = saved_typctx
    return lift_copied(0, False) or '\n\tNop'


# convert offset from hex to get python int
# why? dealing with Java BigInt's everywhere is not ideal. can't use vn.getOffset() because Jlong loses info
# can't convert JBigInt to PyInt because Jlong is what bridges the gap, which can only hold at most 2^63 - 1
def addrToInt(addr) -> int:
  return int(f'0x{addr.toString(False, False)}', 0)


def vnOffset(vn) -> int:
  return addrToInt(vn.getAddress())


# modular sub to rebase for relative addressing
# returns insnOff if baseAddr is 0 (if global addressing is toggled on)
def to_pic_addr(info: LiftInfo, insnOff: int) -> int:
  return (info.spaceMod + (insnOff % info.spaceMod) - (info.baseAddr % info.spaceMod)) % info.spaceMod


def proc_insn(info: LiftInfo, insn) -> str:
  # instruction metadata
  proto = insn.getPrototype()
  # marks undefined/external functions
  comment = ''

  # from GhidraSnippets https://github.com/HackOvert/GhidraSnippets
  #deol = DisplayableEol(insn, True, True, True, True, 5, True, True)
  #if deol.hasAutomatic():
    #ac = deol.getAutomaticComment()
    #comment = f'\t//{ac[0]}'

  # original assembly instruction and address comment
  hex_addr = insn.getMinAddress().toString("0x")
  pic_addr = to_pic_addr(info, insn.address.offset)
  addr_size = len(hex_addr)
  asm =  f'(* {hex_addr   }: {insn} *)\n'
  asm += f'(* {pic_addr:>{addr_size}}: {insn} *)'
  # address mapping
  mapping = f'| 0x{to_pic_addr(info, insn.address.offset) :x} =>'
  # Picinae patch: p-code temps never live across instructions (and Picinae checks
  # each instruction on its own), so forget the previous instruction's temps.
  info.typctx = {k: v for k, v in info.typctx.items() if not k.startswith('(V_TEMP')}
  # pcode -> picinae IL
  next_addr = to_pic_addr(info, insn.address.offset + proto.getLength())
  picIL = f'Some ({proto.getLength()},{stmts_str(info, insn.getPcode(), next_addr)}\n)'

  return f'{asm}\n{mapping} {picIL}\n'


# Optionally returns a function that the instruction jumps to.
def insnJumpsToInnerLoc(insn, fm):
  for ref in insn.getReferencesFrom():
    if not ref.getReferenceType().isJump():
      continue
    target_addr = ref.getToAddress()
    target_func = fm.getFunctionContaining(target_addr)
    if (target_func is not None and
      target_addr != target_func.getEntryPoint()):
      return target_func
  return None

# Recursively lift functions that the function jumps to an internal point in.
# This comes from functions that run a special prelude before continuing with
# another function's body.  E.g., gmpn_add_nc using gmpn_add_n.
def liftFuncRec(prog, fm, func, info, blacklist: set) -> str:
  print(f'liftFuncRec: entered {func}')
  result = ''
  funcs = set()
  blacklist.add(func)
  for insn in prog.getListing().getInstructions(func.getBody(), True):
    opt_dest = insnJumpsToInnerLoc(insn,fm)
    print(f'liftFuncRec:{func}:{insn}    refs:{insn.getReferencesFrom()}    opt_dest:{opt_dest}')
    if opt_dest:
      funcs.add(opt_dest)
    result += (proc_insn(info, insn)) + '\n'
  # Reserve all discovered functions before recursing so each body is emitted once.
  newblacklist = blacklist.union(funcs)
  print(f'liftFuncRec: funcs: {funcs}')
  for f in funcs.difference(blacklist):
    result += liftFuncRec(prog, fm, f, info, newblacklist)
  return result

# return (generatedName, liftedFunctionString)
def liftFunc(prog, func, info) -> (str, str):
  # using underscores since coq doesn't like periods in prog name
  print(prog)
  info.typctx = info.typctxBase.copy()
  picProgName = (((prog.getName() + '_') if info.prependProgName else '') +\
          func.getName() + '_' +\
          info.picArch\
          ).replace('.', '_')

  # header
  result = '(* Automatically generated with pcode2coq\n'
  # lift metadata
  result += f'arch: {info.picArch}\n'
  result += f'file: {prog.getName()}\n'
  result += f'SHA256: {prog.getExecutableSHA256()}\n'
  result += f'function: {func.getName()}'
  result += '\n*)\n\n'
  # coq code
  result += f'Require Import Picinae_{info.picArch}.\n'
  result += 'Require Import NArith.\n'
  result += f'Require Import Picinae_numbers.\n'
  result += 'Require Import Lia.\n'
  result += 'Open Scope N.\n\n'
  # program def
  result += f'Definition {picProgName} : program := fun _ a => match a with\n\n'

  # translated pcode -> Picinae IL
  if (info.interleave):
    dis = PseudoDisassembler(prog)
    b = func.getBody()
    addr = b.getMinAddress().add(-15)
    while addr <= b.getMaxAddress():
      insn = dis.disassemble(addr)
      if insn is not None:
        result += (proc_insn(info,insn)) + '\n'
      addr = addr.next()
  else:
    result += liftFuncRec(prog,prog.getFunctionManager(), func, info, set())
    # for insn in prog.getListing().getInstructions(func.getBody(), True):
    #   result += (proc_insn(info, insn)) + '\n'

  # end program def
  result += '| _ => None\nend.'

  # static memory
  wrote_smem_banner = False
  combined_data = []
  smem_defs = []
  # combines data tuples of (addr, len (bytes), value (int))
  # loops twice because each added data can combine at most twice
  def combine_data(addr_len_val,ds):
    addr, len, val = addr_len_val
    added_interval = False
    for d in ds:
      daddr, dlen, dval = d
      if addr+len == daddr:
        ds.remove(d)
        val += dval << (8*len)
        len += dlen
        ds.append((addr,len,val))
        added_interval= True
        break
    for d in ds:
      daddr, dlen, dval = d
      if daddr+dlen==addr:
        if added_interval: ds.remove((addr,len,val))
        ds.remove(d)
        val = (val << (8*dlen)) + dval
        len += dlen
        ds.append((daddr,len,val))
        added_interval= True
        break
    if not added_interval:
      ds.append((addr,len,val))

  smem_insns = prog.getListing().getInstructions(func.getBody(), True) if info.staticMemory else []
  for insn in smem_insns:
    for ref in insn.getReferencesFrom():
      target_addr = ref.getToAddress()
      symbol = info.scriptobj.getSymbolAt(target_addr)
      if symbol and symbol.getName().startswith('DAT'):
        # unsure if target_addr is always same as symbol address
        addr = symbol.getAddress()
        dat = info.scriptobj.getDataAt(addr)
        if dat is None:
          continue
        elif not wrote_smem_banner:
          result=write_smem_banner(result)
          wrote_smem_banner = True
        try:
          length = len(dat.getBytes())
          if type(dat.getValue()) is ghidraScalar:
            defname = f'SM{addr}'
            # In Ghidra 11.2 UnsignedValue() can return the negative interpretation so we
            # apply 2's bit complement to reattain the unsigned value
            val = dat.getValue().getUnsignedValue()
            if val < 0:
                val = abs((val ^ 0xffffffffffffffff) + 1)
            result += f'\n\nDefinition {defname} (mem:N) : Prop := xnbits mem (0x{addr}*8) (8*{length}) = {hex(val)}.'
            smem_defs.append(defname)
            combine_data((addr.getOffset(),length,val),combined_data)
          else:
            print(f'Found data of unknown type <{typeof(dat.getValue())}> at addr <{addr}>')
        except:
            print(f"Failed for data {dat}")
  # Print the combined data for more readable/usable specifications
  # TODO: create a file to hold the shared automation definitions.
  if combined_data:
    result += '''
Theorem xbits_none:
  forall m a, xbits m a a = 0.
Proof.
  intros; unfold xbits. rewrite N.sub_diag, N.pow_0_r, N.mod_1_r; reflexivity.
Qed.

Local Ltac solve_equality :=
  let i := fresh "i" in
  apply N.bits_inj; intro i;
  repeat match goal with
  | H: xbits ?m ?lo ?hi = _ |- context[xbits ?m ?lo ?higher] =>
      idtac "Using " H;
      let Bound := fresh "Bound" in
      rewrite (xbits_split lo hi higher m), H; cbv -[N.shiftl xbits N.lor N.testbit];
      only 1:
      let len := eval cbv in (hi - lo) in
      destruct (N.lt_ge_cases i len) as [Bound|Bound]; rewrite N.lor_spec;[
      rewrite N.shiftl_spec_low, Bool.orb_false_r by lia; rewrite <-N.ltb_lt in Bound;
      destruct i as [|i];[reflexivity| repeat (cbv in Bound || discriminate Bound || (destruct i as [i|i|]; [ | |try reflexivity])) ]
      | replace (N.testbit _ _) with false at 1;[rewrite Bool.orb_false_l;
          rewrite N.shiftl_spec_high'; try lia;
          (* Reformat the big value and return `i-bound` to `i` *)
          match goal with
          | Bound: ?len <= i |- _ = N.testbit ?v i => rewrite <-(recompose_bytes len v), N.lor_spec, N.mod_pow2_bits_high, Bool.orb_false_l,
          N.shiftl_spec_high; cbv [N.shiftr Pos.iter N.div2]; try lia; remember (i-64) as i' eqn:Hi; clear Bound Hi i; rename i' into i
          end
        | symmetry; apply N.bits_above_log2, N.log2_lt_pow2; try lia;
          match goal with
          | B: ?lo <= ?i |- ?left < 2 ^ ?i => try apply (N.lt_le_trans left (2^lo) (2^i)); try apply N.pow_le_mono_r; try lia
          end
        ]
      ]
  end;[> idtac | discriminate ..]; rewrite xbits_none; reflexivity.
    '''
    result += f'\n\nDefinition SMCombined (mem:N) : Prop := {' /\\ '.join([f'xnbits mem ({hex(t[0])}*8) ({t[1]}*8) = {hex(t[2])}' for t in combined_data])}.'
    result += f'\n\nTheorem SMCorrect: forall (mem:N), {' -> '.join([f'{name} mem' for name in smem_defs])} -> SMCombined mem.\nProof.\n'
    result += '''  intros. cbv -[xbits] in *.
  repeat match goal with |- _ /\\ _ => split end.
  solve_equality.
Qed.
    '''

  # footer
  if (info.typeCheck):
    result = write_welltyped_banner(result)
    result += '\n\n'
    result += f'Theorem welltyped: welltyped_prog {info.typctxPrefix}typctx {picProgName}.\n'
    result += 'Proof. Picinae_typecheck. Qed.\n'

  return (picProgName, result)


# ---------------------------------------------------------------------------
# Picinae patch: "l35" IL style (amd64).
#
# The glibc 2.35 proofs in Examples/claude were written against lifts made with
# pcode2coq b7f0122 (+ local changes) on Ghidra 11.x.  Proofs match the exact shape
# of the lifted IL, so this mode reproduces that IL: the same instruction lifts to
# the same statements regardless of the binary's version.  Conventions:
#   * every p-code read is exactly 8*size bits wide (1-bit flags are read as
#     Cast CAST_UNSIGNED 8 (Var R_F)); comparisons give Cast CAST_UNSIGNED 8 (..);
#     a flag write is Cast CAST_LOW 1 (..); BOOL_NEGATE is xor (Word 1 8);
#   * subregister / temp-piece writes are Concat (Extract hi) (Concat new (Extract lo));
#     SUBPIECE is Extract; stores carry no cast;
#   * ZMMn is modeled as R_YMMn (256 bits): a ZMM write is Cast CAST_LOW 256 (..),
#     writes at or above bit 256 are Nop;  FS_OFFSET is R_FS_BASE;
#   * shift amounts are brought to the value's width (an over-wide amount is
#     clamped with Ite);
#   * consecutive constant writes into one vector register are merged (VZEROUPPER);
#   * a p-code loop (backward BRANCH) is a Rep of Ite-guarded updates (BSF, TZCNT);
#     a forward CBRANCH to a label duplicates the rest into both If branches;
#   * the stock AVX CALLOTHERs vpcmpeqb/vpminub/vpor/vpand/vmovntdq are expanded
#     per lane; LOCK/UNLOCK are omitted.
# ---------------------------------------------------------------------------

def l35_reg(info, vn):
  """(Picinae base register, its width, low bit of vn in it)."""
  base = vnToBase(info, vn)
  name = vnToVar(info, base)
  bw = base.getSize() * 8
  if name.startswith('R_ZMM'):
    name, bw = 'R_YMM' + name[5:], 256
  elif name == 'R_FS_OFFSET':
    name = 'R_FS_BASE'
  return name, bw, (vn.getOffset() - base.getOffset()) * 8


def l35_read(info, vn, env=None):
  w = vn.getSize() * 8
  if vn.isConstant():
    return f'Word 0x{vnOffset(vn):x} {w}'
  if vn.isUnique():
    var = vnToVar(info, vn)
    if env is not None and var in env:
      return f'({env[var]})'
    base = uniqueBase(info, vn)
    if base != vn:
      low = (vnOffset(vn) - vnOffset(base)) * 8
      return f'Extract {low + w - 1} {low} (Var {vnToVar(info, base)})'
    tw = info.typctx.get(var, w)
    if tw > w:
      return f'Extract {w - 1} 0 (Var {var})'
    if tw < w:
      return f'Cast CAST_UNSIGNED {w} (Var {var})'
    return f'Var {var}'
  if vn.isRegister():
    name, bw, low = l35_reg(info, vn)
    if name in info.bitreg_list:
      return f'Var {name}' if w == 1 else f'Cast CAST_UNSIGNED {w} (Var {name})'
    if low >= bw:
      return f'Unknown {w}'          # upper ZMM lanes are not modeled
    if low == 0 and w == bw:
      return f'Var {name}'
    if low + w > bw:
      part = f'Var {name}' if low == 0 else f'Extract {bw - 1} {low} (Var {name})'
      return f'Cast CAST_UNSIGNED {w} ({part})'
    return f'Extract {low + w - 1} {low} (Var {name})'
  if vn.isAddress():
    return vnToExp(info, vn)
  raise ValueError(f'Cannot convert {vn} to Picinae expression')


def l35_merge(name, bw, low, w, exp):
  s = exp
  if low > 0:
    s = f'Concat ({s}) (Extract {low - 1} 0 (Var {name}))'
  if low + w < bw:
    s = f'Concat (Extract {bw - 1} {low + w} (Var {name})) ({s})'
  return s


def l35_addr(info, space, vn):
  if vn.isAddress():
    return f'Word 0x{vnOffset(vn):x} {space.getSize()}'
  return l35_read(info, vn)


def l35_write(info, out, exp):
  w = out.getSize() * 8
  if out.isAddress() and not out.isRegister():
    space = memorySpace(info, out)
    mem = memoryVar(info, out)
    return mv_stmt(mem, f'Store (Var {mem}) ({l35_addr(info, space, out)}) ({exp}) {info.endness} {out.getSize()}',
                   info, w=memoryTypeWidth(info, space))
  if out.isUnique():
    base = uniqueBase(info, out)
    if base == out:
      return mv_stmt(vnToVar(info, out), exp, info, w=w)
    name = vnToVar(info, base)
    bw = info.typctx[name]
    low = (vnOffset(out) - vnOffset(base)) * 8
    return mv_stmt(name, l35_merge(name, bw, low, w, exp), info, w=bw)
  name, bw, low = l35_reg(info, out)
  if name in info.bitreg_list:
    return mv_stmt(name, exp, info)
  if low >= bw:
    return 'Nop'
  if low == 0 and w == bw:
    return mv_stmt(name, exp, info, w=bw)
  if low == 0 and w > bw:
    return mv_stmt(name, f'Cast CAST_LOW {bw} ({exp})', info, w=bw)
  if low + w > bw:
    exp, w = f'Cast CAST_LOW {bw - low} ({exp})', bw - low
  return mv_stmt(name, l35_merge(name, bw, low, w, exp), info, w=bw)


L35_SHIFTS = {PcodeOp.INT_LEFT, PcodeOp.INT_RIGHT, PcodeOp.INT_SRIGHT}


def l35_binop(info, opc, a, b, env=None):
  op = const.simpBinopTrans.get(opc) or const.bitBinopTrans[opc]
  w = a.getSize() * 8
  ea = l35_read(info, a, env)
  if opc in L35_SHIFTS and b.getSize() * 8 != w:
    bw = b.getSize() * 8
    if b.isConstant():
      return f'BinOp {op} ({ea}) (Word {vnOffset(b)} {w})'
    eb = l35_read(info, b, env)
    if bw > w:
      return (f'Ite (BinOp OP_LT ({eb}) (Word {w} {bw})) (BinOp {op} ({ea}) (Cast CAST_LOW {w} ({eb})))'
              f' (BinOp {op} ({ea}) (Word {w} {w}))')
    return f'BinOp {op} ({ea}) (Cast CAST_UNSIGNED {w} ({eb}))'
  e = f'BinOp {op} ({ea}) ({l35_read(info, b, env)})'
  if opc in const.bitBinopTrans:
    e = f'Cast CAST_UNSIGNED 8 ({e})'
  return e


def l35_lanes(a, b, width, lane):
  """Concat of per-byte lanes, high lane first: lane(a_i, b_i) for i = n-1 .. 0."""
  pieces = [lane(f'Extract {8*i + 7} {8*i} ({a})', f'Extract {8*i + 7} {8*i} ({b})')
            for i in reversed(range(width // 8))]
  s = pieces[-1]
  for p in reversed(pieces[:-1]):
    s = f'Concat ({p}) ({s})'
  return s


def l35_callother(info, name, out, ins):
  args = [l35_read(info, vn) for vn in ins[1:]]
  w = out.getSize() * 8 if out is not None else 0
  base = name.rsplit('_avx', 1)[0]
  if base in ('vpor', 'vpand') and len(args) == 2:
    return f'BinOp {"OP_OR" if base == "vpor" else "OP_AND"} ({args[0]}) ({args[1]})'
  if base == 'vpcmpeqb' and len(args) == 2:
    return l35_lanes(args[0], args[1], w,
                     lambda x, y: f'BinOp OP_TIMES (Cast CAST_UNSIGNED 8 (BinOp OP_EQ ({x}) ({y}))) (Word 0xff 8)')
  if base == 'vpminub' and len(args) == 2:
    return l35_lanes(args[0], args[1], w, lambda x, y: f'Ite (BinOp OP_LT ({x}) ({y})) ({x}) ({y})')
  if base == 'vmovntdq' and len(args) == 1:
    return args[0]
  return None


def l35_exp(info, op, env=None):
  """Expression for the output of a value-producing op (None if not modeled)."""
  out, ins, opc = op.getOutput(), op.getInputs(), op.getOpcode()
  rd = lambda vn: l35_read(info, vn, env)
  ow = out.getSize() * 8 if out is not None else 0
  if opc == PcodeOp.COPY:
    return rd(ins[0])
  if opc == PcodeOp.LOAD:
    space = memorySpace(info, ins[0])
    addr = f'Word 0x{vnOffset(ins[1]):x} {space.getSize()}' if ins[1].isAddress() else rd(ins[1])
    return f'Load (Var {memoryVar(info, ins[0])}) ({addr}) {info.endness} {out.getSize()}'
  if opc in const.simpBinopTrans or opc in const.bitBinopTrans:
    return l35_binop(info, opc, ins[0], ins[1], env)
  if opc == PcodeOp.BOOL_NEGATE:
    return f'BinOp OP_XOR ({rd(ins[0])}) (Word 1 8)'
  if opc == PcodeOp.PIECE:
    return f'Concat ({rd(ins[0])}) ({rd(ins[1])})'
  if opc == PcodeOp.SUBPIECE:
    e, iw, lo = rd(ins[0]), ins[0].getSize() * 8, vnOffset(ins[1]) * 8
    if lo == 0 and ow == iw:
      return e
    if lo + ow > iw:
      return f'Cast CAST_UNSIGNED {ow} (Extract {iw - 1} {lo} ({e}))'
    return f'Extract {lo + ow - 1} {lo} ({e})'
  if opc == PcodeOp.INT_ZEXT:
    return f'Cast CAST_UNSIGNED {ow} ({rd(ins[0])})'
  if opc == PcodeOp.INT_SEXT:
    return f'Cast CAST_SIGNED {ow} ({rd(ins[0])})'
  if opc == PcodeOp.INT_2COMP:
    return f'UnOp OP_NEG ({rd(ins[0])})'
  if opc == PcodeOp.INT_NEGATE:
    return f'UnOp OP_NOT ({rd(ins[0])})'
  if opc == PcodeOp.POPCOUNT:
    iw = ins[0].getSize() * 8
    e = f'UnOp OP_POPCOUNT ({rd(ins[0])})'
    return e if iw == ow else f'Cast {"CAST_UNSIGNED" if ow > iw else "CAST_LOW"} {ow} ({e})'
  if opc == PcodeOp.LZCOUNT:
    iw = ins[0].getSize() * 8
    e = f'BinOp OP_MINUS (Word {iw} {iw}) (UnOp OP_BITWIDTH ({rd(ins[0])}))'
    return e if iw == ow else f'Cast {"CAST_UNSIGNED" if ow > iw else "CAST_LOW"} {ow} ({e})'
  if opc == PcodeOp.INT_CARRY:
    a, b = rd(ins[0]), rd(ins[1])
    return f'Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS ({a}) ({b})) ({a}))'
  if opc in (PcodeOp.INT_SCARRY, PcodeOp.INT_SBORROW):
    a, b, w = f'({rd(ins[0])})', f'({rd(ins[1])})', ins[0].getSize() * 8
    sh = f'(Word {w-1} {w})'
    bit = lambda x: f'(BinOp OP_AND (BinOp OP_RSHIFT {x} {sh}) (Word 1 {w}))'
    if opc == PcodeOp.INT_SCARRY:
      r, a1, b1 = bit(f'(BinOp OP_PLUS {a} {b})'), bit(a), bit(b)
      r = f'(BinOp OP_XOR {r} {a1})'
      a1 = f'(BinOp OP_XOR (BinOp OP_XOR {a1} {b1}) (Word 1 {w}))'
      res = f'(BinOp OP_AND {r} {a1})'
    else:
      r, a1, b1 = bit(f'(BinOp OP_MINUS {a} {b})'), bit(a), bit(b)
      a1 = f'(BinOp OP_XOR {a1} {r})'
      r = f'(BinOp OP_XOR (BinOp OP_XOR {r} {b1}) (Word 1 {w}))'
      res = f'(BinOp OP_AND {a1} {r})'
    return f'Cast {"CAST_UNSIGNED" if w < 8 else "CAST_LOW"} 8 {res}'
  return None


def l35_stmt(info, op):
  out, ins, opc = op.getOutput(), op.getInputs(), op.getOpcode()
  if opc in (PcodeOp.BRANCH, PcodeOp.CALL):
    return jmp_stmt(abs_jmp_dest(info, ins[0]))
  if opc in (PcodeOp.BRANCHIND, PcodeOp.CALLIND, PcodeOp.RETURN):
    return jmp_stmt(l35_read(info, ins[0]))
  if opc == PcodeOp.CBRANCH:
    return f'If ({l35_cond(info, ins[1])}) (\n\t\t{jmp_stmt(abs_jmp_dest(info, ins[0]))}\n\t) (* else *) (\n\t\tNop\n\t)'
  if opc == PcodeOp.STORE:
    space = memorySpace(info, ins[0])
    mem = memoryVar(info, ins[0])
    return mv_stmt(mem, f'Store (Var {mem}) ({l35_addr(info, space, ins[1])}) ({l35_read(info, ins[2])}) {info.endness} {ins[2].getSize()}',
                   info, w=memoryTypeWidth(info, space))
  if opc == PcodeOp.CALLOTHER:
    name = str(info.lang.getUserDefinedOpName(int(vnOffset(ins[0]))))
    if name in ('LOCK', 'UNLOCK') and out is None:
      return None
    if name == 'rdtsc' and out is not None:
      return l35_write(info, out, f'Unknown {out.getSize() * 8}') + ' (* rdtsc *)'
    if out is not None:
      e = l35_callother(info, name, out, ins)
      if e is not None:
        return l35_write(info, out, e)
    if info.strictFailure:
      raise NotImplementedError(f'Unmodeled Op: CALLOTHER {name}')
    return f'Nop (* Unmodeled Op: CALLOTHER {name} *)'
  if out is not None:
    e = l35_exp(info, op)
    if e is not None:
      return l35_write(info, out, e)
  if info.strictFailure:
    raise NotImplementedError(f'Unmodeled Op: {op.getMnemonic()}')
  return f'Nop (* Unmodeled Op: {op.getMnemonic()} *)'


def l35_cond(info, vn, env=None):
  if vn.isRegister() and l35_reg(info, vn)[0] in info.bitreg_list:
    return f'Var {l35_reg(info, vn)[0]}'
  return f'Cast CAST_LOW 1 ({l35_read(info, vn, env)})'


def l35_stmts(info, ops, next_addr):
  ops = list(ops)
  n = len(ops)

  def rel_target(i):
    vn = ops[i].getInputs()[0]
    off, bits = vnOffset(vn), vn.getSize() * 8
    if off & (1 << (bits - 1)):
      off -= 1 << bits
    return i + off

  def is_rel(i):
    return (ops[i].getOpcode() in (PcodeOp.BRANCH, PcodeOp.CBRANCH, PcodeOp.CALL)
            and ops[i].getInputs()[0].isConstant())

  loops = {}   # loop head -> index of its backward BRANCH
  for i in range(n):
    if is_rel(i) and ops[i].getOpcode() == PcodeOp.BRANCH and rel_target(i) <= i:
      loops[rel_target(i)] = i

  def const_lane(i):
    """(base, low, width, value) if ops[i] copies a constant or a whole temp into
    part of a vector register (VZEROUPPER, VPBROADCASTB lane writes)."""
    op = ops[i]
    out = op.getOutput()
    if op.getOpcode() != PcodeOp.COPY or out is None or not out.isRegister():
      return None
    src = op.getInputs()[0]
    if not (src.isConstant() or (src.isUnique() and uniqueBase(info, src) == src
                                 and info.typctx.get(vnToVar(info, src)) == src.getSize() * 8)):
      return None
    name, bw, low = l35_reg(info, out)
    if not name.startswith('R_YMM') or low >= bw:
      return None
    return name, low, out.getSize() * 8, op.getInputs()[0]

  def rep(head, end):
    """Rep for the p-code loop ops[head:end] (ops[end] branches back to head)."""
    env, stmts, cond = {}, [], None
    for i in range(head, end):
      op = ops[i]
      opc, out = op.getOpcode(), op.getOutput()
      if opc == PcodeOp.CBRANCH and is_rel(i):
        if rel_target(i) != end + 1:
          raise NotImplementedError('p-code loop with an exit other than its end')
        cond = l35_cond(info, op.getInputs()[1], env)
        continue
      e = l35_exp(info, op, env)
      if out is None or e is None:
        raise NotImplementedError(f'Unsupported op in p-code loop: {op}')
      var = vnToVar(info, out)
      if out.isUnique() and var not in info.typctx:
        env[var] = e                    # loop-local temp: inlined
        continue
      if cond is None:
        raise NotImplementedError('p-code loop updates a variable before its exit test')
      stmts.append((out, var, e))
    if not stmts:
      raise NotImplementedError('p-code loop without updates')
    w = stmts[0][0].getSize() * 8
    body = ' $;\n\t\t\t'.join(f'Move {var} (Ite ({cond}) (Var {var}) ({e}))' for _, var, e in stmts)
    return f'Rep (Word {w + 1} {w}) (\n\t\t\t{body}\n\t\t)'

  def lift(i):
    """Statements for ops[i:] (a list)."""
    if i >= n:
      return []
    if i in loops:
      return [rep(i, loops[i])] + lift(loops[i] + 1)
    op = ops[i]
    opc = op.getOpcode()
    if is_rel(i):
      t = rel_target(i)
      if opc in (PcodeOp.BRANCH, PcodeOp.CALL):
        return lift(t)
      if t == i + 1:
        return lift(t)
      if t >= n:
        cond = l35_cond(info, op.getInputs()[1])
        return [f'If ({cond}) (\n\t\tJmp (Word 0x{next_addr:x} {info.space.getSize()})\n\t) (* else *) (\n\t\tNop\n\t)'] + lift(i + 1)
      if t < i:
        raise NotImplementedError('backward conditional p-code branch')
      cond = l35_cond(info, op.getInputs()[1])
      saved = info.typctx.copy()
      taken = lift(t)
      info.typctx = saved
      fall = lift(i + 1)
      blk = lambda ss: '\n\t\t' + (' $;\n\t\t'.join(s.replace('\n', '\n\t') for s in ss) if ss else 'Nop')
      return [f'If ({cond}) ({blk(taken)}\n\t) (* else *) ({blk(fall)}\n\t)']
    lane = const_lane(i)
    if lane is not None:
      j, pieces = i + 1, [lane]
      while j < n and j not in loops and not is_rel(j):
        nxt = const_lane(j)
        if nxt is None or nxt[0] != lane[0] or nxt[1] != pieces[-1][1] + pieces[-1][2]:
          break
        pieces.append(nxt)
        j += 1
      if len(pieces) > 1:
        name, low = lane[0], lane[1]
        width = sum(p[2] for p in pieces)
        vals = [l35_read(info, p[3]) for p in reversed(pieces)]
        e = vals[0]
        for v in vals[1:]:
          e = f'Concat ({e}) ({v})'
        info.typctx[name] = 256
        return [f'Move {name} ({l35_merge(name, 256, low, width, e)})'] + lift(j)
    s = to_stmt(info, op)
    return ([s] if s is not None else []) + lift(i + 1)

  stmts = lift(0)
  while len(stmts) > 1 and stmts[-1] == 'Nop':   # the 2.35 lifts drop trailing Nops
    stmts.pop()
  if not stmts:
    return f'{"" if not info.debugOps else chr(10) + chr(9) + "(* No pcode op *)"}\n\tNop'
  return '\n\t' + ' $;\n\t'.join(stmts)
