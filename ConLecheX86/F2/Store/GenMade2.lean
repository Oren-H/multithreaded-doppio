import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.TiledS2
import ConLecheX86.M1.LinkInternAux
import ConLecheX86.F2.Store.InternC2Core

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Model

namespace Store

end Store

end ConLecheX86.Model

namespace ConLecheX86.Prove.Store

variable [XHost]

/-- **The post of a T_GEN maker, second form**, with the pad: the old top's unit is 0 when `p` is above it (`Pad02`). `p` is the placement
`placeU img.top v` for a chunk maker and the returned handle for a fixed maker (see the module comment). -/
def GenMadePost2 (m : Option (Handle × Store)) (img : StoreImg2) (g : GenImg) (fw : List Nat) (p : Nat)
    (t s : MachineData) : SepProp :=
  ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ g' : GenImg,
    ⌜m = some (s.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧ GenOKx st' g' ∧ PayloadOK2 st' img'.us ∧
      Grow2 img img' ∧ g'.base = g.base ∧ g'.lg = g.lg ∧
      (∀ w ∈ fw, Fresh02 img img' s.regs.rax.toBitVec.toNat w) ∧ Pad02 img img' p⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ GenCells t.regs.r14.toBitVec g')

end ConLecheX86.Prove.Store
