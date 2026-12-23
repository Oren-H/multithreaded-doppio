import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import X86WP.Loop.Tactic
import X86WP.Mech.Conseq
import ConLecheX86.Prove.Pins.Spec
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Store.PadsN2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.PinsC16.Spec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model
open_if_ns ConLecheX86.Model.Pins
open ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.PinsC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.PinsC16
open ConLecheX86.Prove.Pins
open_if_ns ConLecheX86.F2.Prove.Pins

variable [XHost]

/-! ## The read-only tables of the pin reader's texts (`.rodata`) -/
/-! ## The memory of the dump reader's callees, besides the store -/
/-! ## `pn_dump` -/

/-- The ghost values of a call of `pn_dump`. -/
structure DumpArgs where
  st : Store
  w : WholeImg2
  anonH : Handle
  lzH : Handle
  /-- PNBUF: the slice's bytes `D`, then the sentinel LF, then 15 readable bytes. -/
  buf : BitVec 64
  D : List (BitVec 8)
  pad : List (BitVec 8)
  /-- The record being filled (256 words). -/
  rp : BitVec 64
  rws : List (BitVec 64)
  W : BitVec 64
  g : ConLecheX86.Prove.PinsC16.DumpG

def pnDumpC : Contract DumpArgs where
  pre x t := (x.buf ↦ᵣ (x.D ++ 0x0A#8 :: x.pad)) ∗ (x.rp ↦₆₄* x.rws) ∗
    WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.w ∗ ConLecheX86.Prove.PinsC16.DumpCells t.regs.r14.toBitVec x.W x.g
  args x t := t.regs.rdi.toBitVec = x.rp ∧ t.regs.rsi.toBitVec = x.buf ∧
    t.regs.rdx.toBitVec = x.buf + BitVec.ofNat 64 x.D.length ∧ x.buf.toNat + x.D.length + 16 < 2 ^ 64 ∧
    x.pad.length = 15 ∧ x.rws.length = 256 ∧ StoreOK x.st x.w x.anonH x.lzH ∧ ConLecheX86.Prove.PinsC16.DumpOK x.g ∧
    x.W.toNat + 2 ^ 23 < 2 ^ 64 ∧ StoreEnvOK x.st x.w (ConLecheX86.Prove.PinsC16.envOf x.W x.g) ∧ x.rp.toNat + 8 * 256 ≤ 2 ^ 64
  post x t _ := ∃∗ st' : Store, ∃∗ w' : WholeImg2, ∃∗ rws' : List (BitVec 64), ∃∗ g' : ConLecheX86.Prove.PinsC16.DumpG,
    ⌜(∃ d q, scanDumpL (F1.bytesU x.D) = some d ∧ setHMkF2 x.anonH x.lzH d x.st = some (q, st') ∧
        RecOK rws' 0 q) ∧ rws'.length = 256 ∧ StoreOK st' w' x.anonH x.lzH ∧
      StoreEnvOK st' w' (ConLecheX86.Prove.PinsC16.envOf x.W g') ∧ WGrow2 x.w w' ∧
      WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∧ ConLecheX86.Prove.PinsC16.DumpOK g' ∧ ConLecheX86.Prove.PinsC16.DumpKeep x.g g' ∧ Store.Ext x.st st' ∧ F2.Compose.Bridge.FreshFrom x.st st' w'.img ∧ WGeo x.w w' ∧
      (ConLecheX86.Model.Store.PadsOK2 x.st x.w.img.us → ConLecheX86.Model.Store.PadsOK2 st' w'.img.us)⌝ ∗
    ((x.buf ↦ᵣ (x.D ++ 0x0A#8 :: x.pad)) ∗ (x.rp ↦₆₄* rws') ∗
      WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∗ ConLecheX86.Prove.PinsC16.DumpCells t.regs.r14.toBitVec x.W g')
  ends _ t a s := F1.GiveUpAt t a s
  acc x t := RdOK x.buf (x.D.length + 16) ∧ WrOK x.rp (8 * 256) ∧
    WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.w ∧ ConLecheX86.Prove.PinsC16.DumpAcc t.regs.r14.toBitVec x.W x.g

/-! ## `pn_variant` -/

/-- The ghost values of a call of `pn_variant`. -/
structure VarArgs where
  st : Store
  w : WholeImg2
  anonH : Handle
  lzH : Handle
  k : Nat
  /-- The pin state (M6's cursor), the buffer's address. -/
  ps : PinSt
  p : BitVec 64
  /-- The pins area `W` (`S_PN_BASE`), PNSET's words, PNBUF's bytes (4 MiB at `W + 2 MiB`). -/
  W : BitVec 64
  recs : List (BitVec 64)
  pb : List (BitVec 8)
  g : ConLecheX86.Prove.PinsC16.DumpG

def pnVariantC : Contract VarArgs where
  pre x t := PinWords t.regs.r14.toBitVec x.p x.ps ∗ (x.p ↦ᵣ bitsOf x.ps.buf) ∗ (x.W ↦₆₄* x.recs) ∗
    ((x.W + 2097152#64) ↦ₛ x.pb) ∗ WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.w ∗
    ConLecheX86.Prove.PinsC16.DumpCellsV t.regs.r14.toBitVec x.W x.g
  args x t := t.regs.rdi.toBitVec.toNat = x.k ∧ StoreOK x.st x.w x.anonH x.lzH ∧ PinOK x.p x.ps x.recs ∧
    x.pb.length = 4194304 ∧ x.W.toNat + 8388608 < 2 ^ 64 ∧ ConLecheX86.Prove.PinsC16.DumpOK x.g ∧ StoreEnvOK x.st x.w (ConLecheX86.Prove.PinsC16.envOf x.W x.g)
  post x t s := ∃∗ st' : Store, ∃∗ w' : WholeImg2, ∃∗ ps' : PinSt, ∃∗ recs' : List (BitVec 64),
    ∃∗ pb' : List (BitVec 8), ∃∗ g' : ConLecheX86.Prove.PinsC16.DumpG,
    ⌜(∃ r, pnVariantF2 x.anonH x.lzH x.k x.st x.ps = .ok (r, st', ps') ∧
        ConLecheX86.Prove.PinsC16.VarRes x.W x.k r s.regs.rax.toBitVec) ∧
      StoreOK st' w' x.anonH x.lzH ∧ StoreEnvOK st' w' (ConLecheX86.Prove.PinsC16.envOf x.W g') ∧ WGrow2 x.w w' ∧
      WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∧
      PinOK x.p ps' recs' ∧ pb'.length = 4194304 ∧ ConLecheX86.Prove.PinsC16.DumpOK g' ∧ ConLecheX86.Prove.PinsC16.DumpKeep x.g g'⌝ ∗
    (PinWords t.regs.r14.toBitVec x.p ps' ∗ (x.p ↦ᵣ bitsOf ps'.buf) ∗ (x.W ↦₆₄* recs') ∗
      ((x.W + 2097152#64) ↦ₛ pb') ∗ WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∗
      ConLecheX86.Prove.PinsC16.DumpCellsV t.regs.r14.toBitVec x.W g')
  ends _ t a s := F1.GiveUpAt t a s
  acc x t := RdOK x.p x.ps.buf.size ∧ WrOK x.W (8 * 2048) ∧ WrOK (x.W + 2097152#64) 4194304 ∧
    WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.w ∧ ConLecheX86.Prove.PinsC16.DumpAcc t.regs.r14.toBitVec x.W x.g

/-- **`pn_variant`'s contract with the made nodes' cache words**: `pnVariantC` whose post also says that every node the call made (in `st'`, not in `x.st`)
has its cache words zero in the new image, `FreshFrom x.st st' w'.img`, and that the whole image keeps T_GEN's base and size and the bvar table's base,
`WGeo x.w w'`, and that the pads of the store and its
units are kept, `PadsOK2 x.st x.w.img.us → PadsOK2 st' w'.img.us` (the knot's `StoreStepQ` form: the call interns
through `setHMkF2`, and the whole view after it asks the pads of the new image). Pre, args, ends and accesses are
`pnVariantC`'s. -/
def pnVariantEC : Contract VarArgs :=
  { pnVariantC with
    post := fun x t s => ∃∗ st' : Store, ∃∗ w' : WholeImg2, ∃∗ ps' : PinSt, ∃∗ recs' : List (BitVec 64),
      ∃∗ pb' : List (BitVec 8), ∃∗ g' : ConLecheX86.Prove.PinsC16.DumpG,
      ⌜(∃ r, pnVariantF2 x.anonH x.lzH x.k x.st x.ps = .ok (r, st', ps') ∧
          ConLecheX86.Prove.PinsC16.VarRes x.W x.k r s.regs.rax.toBitVec) ∧
        StoreOK st' w' x.anonH x.lzH ∧ StoreEnvOK st' w' (ConLecheX86.Prove.PinsC16.envOf x.W g') ∧ WGrow2 x.w w' ∧
        WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∧
        PinOK x.p ps' recs' ∧ pb'.length = 4194304 ∧ ConLecheX86.Prove.PinsC16.DumpOK g' ∧ ConLecheX86.Prove.PinsC16.DumpKeep x.g g' ∧
        F2.Compose.Bridge.FreshFrom x.st st' w'.img ∧ WGeo x.w w' ∧
        (ConLecheX86.Model.Store.PadsOK2 x.st x.w.img.us → ConLecheX86.Model.Store.PadsOK2 st' w'.img.us)⌝ ∗
      (PinWords t.regs.r14.toBitVec x.p ps' ∗ (x.p ↦ᵣ bitsOf ps'.buf) ∗ (x.W ↦₆₄* recs') ∗
        ((x.W + 2097152#64) ↦ₛ pb') ∗ WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∗
        ConLecheX86.Prove.PinsC16.DumpCellsV t.regs.r14.toBitVec x.W g') }

end ConLecheX86.F2.Prove.PinsC16
