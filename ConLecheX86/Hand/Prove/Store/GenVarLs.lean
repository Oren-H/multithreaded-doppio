import ConLecheX86.F2.Prove.Store.GenVar2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Hand.Prove.Store.GenVarLs

variable [XHost]

/-- The contract of `st_gen_var_ls`. `pre` and `acc` are `genVarC`'s; `args` are `genVarC`'s facts of the store with
the top at the placement (`x.st.padTop2 x.v`) for a chunk with no prefix (`genOff x.v = 0`), with `rsi` = the top
of the maker's store `x.st`, that store well formed, and its top's unit 0 when the placement is above it. -/
def genVarLsC : Contract ConLecheX86.F2.Prove.Store.GenFix.Args where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g
  args x t := StoreImgOK2 (x.st.padTop2 x.v) x.img ∧ GenOKx (x.st.padTop2 x.v) x.g ∧
    PayloadOK2 (x.st.padTop2 x.v) x.img.us ∧ (x.st.padTop2 x.v).KidsOK x.v ∧ genVar x.v = true ∧
    x.v.fits = true ∧ x.img.top + x.v.units ≤ x.img.limit ∧ x.img.top % 2 = 0 ∧
    ConLecheX86.F2.Prove.Store.GenVar.CandOK (x.st.padTop2 x.v) x.img.us x.img.top x.v ∧ genOff x.v = 0 ∧ x.st.WF2 ∧
    (x.st.top < x.img.top → x.img.us.getD x.st.top 0 = 0) ∧
    t.regs.rdi.toBitVec.toNat = x.v.words ∧ t.regs.rsi.toBitVec.toNat = x.st.top
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost2 (x.st.intern2 x.v) { x.img with top := x.st.top } x.g (freshW x.v) x.img.top t s
  ends _ t a s := MakerEnds t a s

end ConLecheX86.Hand.Prove.Store.GenVarLs
