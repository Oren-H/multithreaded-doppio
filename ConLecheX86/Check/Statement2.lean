module

public import ConLecheX86.Check.Pure
public import ConLecheStatement.TwoCalls

open Kraken.X64

@[expose] public section

namespace ConLecheX86.Check

open Kraken (Labels WellFormedLayout)
open Kraken.X64.SysV Kraken.X64.Stack
open X86WP.Heap

/-- **The call record with a pin buffer**: the input `b` at `inp`, the pin data `pb` at `pins`, the work region of `wlen`
bytes at `work`. -/
structure CallArgs where
  inp : BitVec 64
  b : ByteArray
  pins : BitVec 64
  pb : ByteArray
  work : BitVec 64
  wlen : Nat

/-- **What an answer claims**: an ACCEPT, that con-leche's plain checking function accepts the input at some prelude and
some pin list; any other answer, nothing. -/
def ClaimAcc (a : CallArgs) (c : BitVec 64) : Prop :=
  c = ACCEPT → PureAccepts a.b

/-- **The registers of a call**: `rdi, rsi, rdx, rcx, r8, r9` are the six arguments; no buffer wraps past the top of the
address space; the stack room does not wrap below 0. -/
def CallIn (a : CallArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = a.inp ∧ t.regs.rsi.toNat = a.b.size ∧
  t.regs.rdx.toBitVec = a.pins ∧ t.regs.rcx.toNat = a.pb.size ∧
  t.regs.r8.toBitVec = a.work ∧ t.regs.r9.toNat = a.wlen ∧
  SliceOk a.inp a.b.size ∧ SliceOk a.pins a.pb.size ∧ SliceOk a.work a.wlen ∧
  STACK_ROOM ≤ t.regs.rsp.toNat

/-- **The memory handed over at the call** besides the return cell and the stack room: the input and the pin data
readable with their bytes, the work region owned and holding zero bytes, the text's read-only image. -/
def callPre [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) : SepProp :=
  pointsToBytesRO a.inp (bytesOf a.b) ∗
  pointsToBytesRO a.pins (bytesOf a.pb) ∗
  pointsToBytes a.work (List.replicate a.wlen 0#8) ∗
  textImage code ro k0 k1

/-- **The memory handed back at the return**: the input, the pin data and the image unchanged, the work region with any
bytes. -/
def callPost [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) : SepProp :=
  pointsToBytesRO a.inp (bytesOf a.b) ∗
  pointsToBytesRO a.pins (bytesOf a.pb) ∗
  memRegion a.work a.wlen ∗
  textImage code ro k0 k1

end ConLecheX86.Check

namespace ConLecheX86.Check.V2

open ConLecheX86.Check
open Kraken (Labels WellFormedLayout)
open Kraken.X64.SysV Kraken.X64.Stack
open X86WP.Heap

/-- **Writable**: the work region and the stack room with the return cell. -/
def WriteSet (a : CallArgs) (t : MachineData) (x : Nat) : Prop :=
  InBlock a.work a.wlen x ∨
  InBlock (t.regs.rsp.toBitVec - BitVec.ofNat 64 STACK_ROOM) (STACK_ROOM + 8) x

/-- **Readable**: the writable part, the input, the pin data, the text's image. -/
def ReadSet [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (t : MachineData) (x : Nat) : Prop :=
  WriteSet a t x ∨ InBlock a.inp a.b.size x ∨ InBlock a.pins a.pb.size x ∨ ImageSet code ro k0 k1 x

/-- **The writable part and the text's instruction bytes are apart.** -/
def CodeApart [Host] (code : Program) (k0 : Nat) (a : CallArgs) (t : MachineData) : Prop :=
  ∀ x : Nat, WriteSet a t x → ¬ CodeSet code k0 x

/-- The run of a call, its accesses checked against what the call hands over. -/
abbrev callStep [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (t : MachineData) :
    MachineState → (MachineState → Prop) → Prop :=
  step1P (ReadSet code ro k0 k1 a t) (WriteSet a t) (ExecIn code k0) Host.exe

end ConLecheX86.Check.V2
