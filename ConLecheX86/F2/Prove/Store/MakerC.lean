import ConLecheX86.F2.Prove.Store.MkApp2C

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store

open ConLecheX86.F2.Prove.Store.MkApp (Args)

variable [XHost]

/-- The contract of a two-child expression maker `mk` (M1's `Store.mkApp2`, `Store.mkLam2`, `Store.mkForallE2`),
second form of the store. -/
def binC (mk : Store → Handle → Handle → Option (Handle × Store)) : Contract Args where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img
  args x t := StoreImgOK2 x.st x.img ∧ (x.st.decodeE x.f).isSome ∧ (x.st.decodeE x.a).isSome ∧
    t.regs.rdi.toBitVec.toNat = x.f ∧ t.regs.rsi.toBitVec.toNat = x.a
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2,
    ⌜mk x.st x.f x.a = some (s.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧ Grow2 x.img img'⌝ ∗
      StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img'
  ends _ t a s := a = Kraken.Labels.label! "cl_exhausted" ∧ s.regs.rsp = t.regs.rsp ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img

theorem mkAppC_eq_binC : MkApp.mkAppC2 = binC Store.mkApp2 := rfl

abbrev mkLamC : Contract Args := binC Store.mkLam2
abbrev mkPiC : Contract Args := binC Store.mkForallE2

end ConLecheX86.F2.Prove.Store
