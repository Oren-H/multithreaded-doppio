import ConLecheX86.F2.Store.GenMade2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.Prove.Store.FixMakers

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store

variable [XHost]

namespace MkLSucc

structure Args where
  st : Store
  img : StoreImg2
  g : GenImg
  u : Nat

def mkLSuccC : Contract Args where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g
  args x t := GenImgsOK2 x.st x.img x.g ∧ (x.st.decodeL x.u).isSome ∧ t.regs.rdi.toBitVec.toNat = x.u
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost2 (x.st.mkLSucc2 x.u) x.img x.g [2] s.regs.rax.toBitVec.toNat t s
  ends _ t a s := MakerEnds t a s

end MkLSucc

namespace MkLMax

/-- The ghost values of a call of `st_mk_lmax`, second form. -/
structure Args where
  st : Store
  img : StoreImg2
  g : GenImg
  u : Nat
  v : Nat

def mkLMaxC : Contract Args where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g
  args x t := GenImgsOK2 x.st x.img x.g ∧ (x.st.decodeL x.u).isSome ∧ (x.st.decodeL x.v).isSome ∧
    t.regs.rdi.toBitVec.toNat = x.u ∧ t.regs.rsi.toBitVec.toNat = x.v
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost2 (x.st.mkLMax2 x.u x.v) x.img x.g [2] s.regs.rax.toBitVec.toNat t s
  ends _ t a s := MakerEnds t a s

end MkLMax

namespace MkLIMax

/-- The ghost values of a call of `st_mk_limax`, second form. -/
structure Args where
  st : Store
  img : StoreImg2
  g : GenImg
  u : Nat
  v : Nat

def mkLIMaxC : Contract Args where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g
  args x t := GenImgsOK2 x.st x.img x.g ∧ (x.st.decodeL x.u).isSome ∧ (x.st.decodeL x.v).isSome ∧
    t.regs.rdi.toBitVec.toNat = x.u ∧ t.regs.rsi.toBitVec.toNat = x.v
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost2 (x.st.mkLIMax2 x.u x.v) x.img x.g [2] s.regs.rax.toBitVec.toNat t s
  ends _ t a s := MakerEnds t a s

end MkLIMax

namespace MkLParam

/-- The ghost values of a call of `st_mk_lparam`, second form. -/
structure Args where
  st : Store
  img : StoreImg2
  g : GenImg
  n : Nat

def mkLParamC : Contract Args where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g
  args x t := GenImgsOK2 x.st x.img x.g ∧ (x.st.decodeN x.n).isSome ∧ t.regs.rdi.toBitVec.toNat = x.n
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost2 (x.st.mkLParam2 x.n) x.img x.g [2] s.regs.rax.toBitVec.toNat t s
  ends _ t a s := MakerEnds t a s

end MkLParam

namespace MkNStr

/-- The ghost values of a call of `st_mk_nstr`, second form. -/
structure Args where
  st : Store
  img : StoreImg2
  g : GenImg
  p : Nat
  s : Nat

def mkNStrC : Contract Args where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g
  args x t := GenImgsOK2 x.st x.img x.g ∧ (x.st.decodeN x.p).isSome ∧ (x.st.decodeS x.s).isSome ∧
    t.regs.rdi.toBitVec.toNat = x.p ∧ t.regs.rsi.toBitVec.toNat = x.s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost2 (x.st.mkNStr2 x.p x.s) x.img x.g [2] s.regs.rax.toBitVec.toNat t s
  ends _ t a s := MakerEnds t a s

end MkNStr

namespace MkNNum

/-- The ghost values of a call of `st_mk_nnum`, second form. -/
structure Args where
  st : Store
  img : StoreImg2
  g : GenImg
  p : Nat
  k : Nat

def mkNNumC : Contract Args where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g
  args x t := GenImgsOK2 x.st x.img x.g ∧ (x.st.decodeN x.p).isSome ∧
    t.regs.rdi.toBitVec.toNat = x.p ∧ t.regs.rsi.toBitVec.toNat = x.k
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost2 (x.st.mkNNum2 x.p x.k) x.img x.g [2] s.regs.rax.toBitVec.toNat t s
  ends _ t a s := MakerEnds t a s

end MkNNum

end ConLecheX86.F2.Prove.Store
