import ConLecheX86.Prove.Store.Acc
import ConLecheX86.M3a.RedBase
import X86WP.Heap.Store
import X86WP.Mech.Contract

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F5.Spine

/-- The ghost of a spine call: the store, its image, the expression. -/
structure SpArgs where
  st : Store
  img : StoreImg
  e : Handle

/-- The ghost of a `spine_fill` call: besides `SpArgs`, the buffer's address, the count and the old cells. -/
structure FillArgs extends SpArgs where
  buf : BitVec 64
  k : Nat
  old : List (BitVec 32)

variable [XHost]

/-- **The contract of `spine_len`**: `rax` = `numArgsS st e 0`, `rdx` = `appFnS st e`, a live node. -/
def spineLenC : Contract SpArgs where
  pre x t := t.regs.r15.toBitVec ↦₆₄* x.img.ws
  args x t := StoreImgOK x.st x.img ∧ (x.st.viewE? x.e).isSome ∧ t.regs.rdi.toBitVec.toNat = x.e
  post x t _ := t.regs.r15.toBitVec ↦₆₄* x.img.ws
  res x _ s := ∃ k h : Nat, Red.numArgsS x.st x.e 0 = some k ∧ Red.appFnS x.st x.e = some h ∧
    s.regs.rax.toBitVec.toNat = k ∧ s.regs.rdx.toBitVec.toNat = h ∧ (x.st.viewE? h).isSome
  acc x t := RdOK t.regs.r15.toBitVec (8 * x.img.ws.length)

/-- **The contract of `spine_fill`**: the buffer holds the spine's arguments, innermost first, as u32 cells. -/
def spineFillC : Contract FillArgs where
  pre x t := (t.regs.r15.toBitVec ↦₆₄* x.img.ws) ∗ (X86WP.Heap.pointsToWords32 x.buf x.old)
  args x t := StoreImgOK x.st x.img ∧ (x.st.viewE? x.e).isSome ∧ t.regs.rdi.toBitVec.toNat = x.e ∧
    t.regs.rsi.toBitVec = x.buf ∧ t.regs.rdx.toBitVec.toNat = x.k ∧ Red.numArgsS x.st x.e 0 = some x.k ∧
    x.old.length = x.k ∧ x.buf.toNat + 4 * x.k ≤ 2 ^ 64
  post x t _ := ∃∗ args : List Handle,
    ⌜Red.appArgsAccS x.st x.e [] = some args⌝ ∗
      ((t.regs.r15.toBitVec ↦₆₄* x.img.ws) ∗ (X86WP.Heap.pointsToWords32 x.buf (args.map (BitVec.ofNat 32))))
  acc x t := RdOK t.regs.r15.toBitVec (8 * x.img.ws.length) ∧ WrOK x.buf (4 * x.k)

end ConLecheX86.Prove.F5.Spine
