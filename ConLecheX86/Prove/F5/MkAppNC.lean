import ConLecheX86.Prove.Store.Tables
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Heap.Store
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.F7.Knot
import ConLecheX86.M3a.Spine

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F7 (StoreStep LiveE)

namespace ConLecheX86.Prove.F5.MkAppN

/-- The ghost of a call of `mk_app_n`: the store, its image, the other tables' image, the argument cells
`base[i..j)` (empty when `j ≤ i`). -/
structure Args (V : Tables) where
  st : Store
  img : StoreImg
  vi : V.Img
  cs : List (BitVec 32)

/-- The address of the first argument cell, `base + 4 i`. -/
abbrev cellAt (t : MachineData) : BitVec 64 := t.regs.rsi.toBitVec + t.regs.rdx.toBitVec * 4#64

variable [XHost]

/-- **The contract of `mk_app_n`**: M3a's `mkAppNW` of the head `rdi` and the cells `base[i..j)`. -/
def mkAppNC (V : Tables) : Contract (Args V) where
  pre x t := StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    (cellAt t ↦₃₂ᵣ* x.cs)
  args x t := StoreImgOK x.st x.img ∧ V.ok x.st x.img x.vi ∧ (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
    (∀ c ∈ x.cs, (x.st.decodeE c.toNat).isSome) ∧
    x.cs.length = t.regs.rcx.toBitVec.toNat - t.regs.rdx.toBitVec.toNat
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg, ∃∗ vi' : V.Img,
    ⌜mkAppNW x.st t.regs.rdi.toBitVec.toNat (x.cs.map (·.toNat)) = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧
      StoreStep x.st st' x.img img' ∧ x.st.Ext st' ∧ LiveE st' s.regs.rax.toBitVec.toNat ∧ vi' = x.vi⌝ ∗
    (StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      (cellAt t ↦₃₂ᵣ* x.cs))
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    RdOK (cellAt t) (4 * x.cs.length)

end ConLecheX86.Prove.F5.MkAppN
