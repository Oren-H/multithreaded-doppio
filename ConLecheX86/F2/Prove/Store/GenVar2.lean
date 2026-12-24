import ConLecheX86.Prove.Store.FixMakers
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.GenFix

structure Args where
  st : Store
  img : StoreImg2
  g : GenImg
  v : Node

end ConLecheX86.F2.Prove.Store.GenFix

namespace ConLecheX86.F2.Prove.Store.GenVar
open_if_ns ConLecheX86.Prove.Store.GenVar ConLecheX86.Prove.Store ConLecheX86.Prove

variable [XHost]

/-- The candidate chunk of `v` at unit `c` of the arena units `us` (second form): the header word over units `c`,
`c + 1` below `2 ^ 32` (unit `c + 1` is 0), the header unit as `HdrOK` and `NatBitOK` read it, a big literal's words 1,
2, 3 (units `c + 2`, `c + 4`, `c + 6`): the unit handle `c + 6` of its NAT part, 0, `T_NAT`; the key part. -/
structure CandOK (st : Store) (us : List (BitVec 32)) (c : Nat) (v : Node) : Prop where
  hdr_lt : (u64At us c).toNat < 2 ^ 32
  hdr : HdrOK (hdrAt us c) v (hdrOf st v) (st.resOf v)
  natBit : NatBitOK (hdrAt us c) v
  /-- A big literal has height class 1. -/
  natCls : ∀ n, v = .e (.natLit n) → fld (hdrAt us c) 12 4 = 1
  big : ∀ n, v = .e (.natLit n) → u64At us (c + 2) = BitVec.ofNat 64 (c + 6) ∧ u64At us (c + 4) = 0#64 ∧
    u64At us (c + 6) = 29#64
  key : ChunkKeyAt2 us c v

/-- The contract of `st_gen_var`, second form: a string or a number (a level list has a maker of its own, and its key has one chain at every length). -/
def genVarC : Contract GenFix.Args where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g
  args x t := StoreImgOK2 x.st x.img ∧ GenOKx x.st x.g ∧ PayloadOK2 x.st x.img.us ∧
    x.st.KidsOK x.v ∧ genVar x.v = true ∧ x.v.fits = true ∧
    x.img.top + x.v.units ≤ x.img.limit ∧ x.img.top % 2 = 0 ∧ CandOK x.st x.img.us x.img.top x.v ∧
    t.regs.rdi.toBitVec.toNat = x.v.words - genOff x.v ∧ t.regs.rsi.toBitVec.toNat = genOff x.v ∧ ∀ us, x.v ≠ .ls us
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost2 (x.st.intern2 x.v) x.img x.g (freshW x.v) (placeU x.img.top x.v) t s
  ends _ t a s := MakerEnds t a s

end ConLecheX86.F2.Prove.Store.GenVar
