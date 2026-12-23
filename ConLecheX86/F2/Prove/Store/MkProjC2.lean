import ConLecheX86.Prove.Store.FixMakers
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.Prove.Store.GenAcc
import ConLecheX86.Prove.Store.GenView
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.GenMade2
import ConLecheX86.Prove.F1.ValBase
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store

variable [XHost]

namespace MkProj
structure Args where
  st : Store
  img : StoreImg2
  g : GenImg
  sn : Nat
  i : Nat
  e : Nat

/-- `st_mk_proj(sn, i, e)`: the handle of `proj sn i e` (`sn` a name handle, `i` any 64-bit value). -/
def mkProjC : Contract Args where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g
  args x t := GenImgsOK2 x.st x.img x.g ∧ DeclWordOK2 x.st x.img.us ∧ (x.st.decodeN x.sn).isSome ∧
    (x.st.decodeE x.e).isSome ∧
    t.regs.rdi.toBitVec.toNat = x.sn ∧ t.regs.rsi.toBitVec.toNat = x.i ∧ t.regs.rdx.toBitVec.toNat = x.e
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost2 (x.st.mkProj2 x.sn x.i x.e) x.img x.g [2] s.regs.rax.toBitVec.toNat t s
  ends _ t a s := ConLecheX86.Prove.Store.MakerEnds t a s
end MkProj

end ConLecheX86.F2.Prove.Store
