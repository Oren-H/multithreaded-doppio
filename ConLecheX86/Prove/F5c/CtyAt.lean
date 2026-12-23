import ConLecheX86.Prove.F5c.CtFacts
import Kraken.X64.Parser
import X86WP.Core
import AsmRead

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (StoreStep cStackSlack LimitCell)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvRep EnvAcc FuelCell envFindC CRecAt CRecOK)
open ConLecheX86.Prove.Kept (ctyRead cvalRead halfGetC)

namespace ConLecheX86.Prove.F5c.CtAt.Cty

open ConLecheX86.Prove.F5c ConLecheX86.Prove.F5c.CtAt ConLecheX86.Prove.F5c.CtAt.Facts

variable [XHost]

/-- A register written with the value it is known to hold (the state's form after a write). -/
theorem wpS_rax {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {v : BitVec 64} (h : s.regs.rax.toBitVec = v)
    (hw : wpS p Q E { s with regs := { s.regs with rax := UInt64.ofBitVec v } } M) : wpS p Q E s M := by
  subst h; exact hw

theorem wpS_rdx {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {v : BitVec 64} (h : s.regs.rdx.toBitVec = v)
    (hw : wpS p Q E { s with regs := { s.regs with rdx := UInt64.ofBitVec v } } M) : wpS p Q E s M := by
  subst h; exact hw

omit [XHost] in
theorem hi32_eq (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32))).toNat = Store.fld w 32 32 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Store.fld]; omega

omit [XHost] in
theorem lo32_eq (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 0))).toNat = Store.fld w 0 32 := by
  simp only [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, Store.fld, Nat.pow_zero, Nat.div_one]; omega

omit [XHost] in
theorem lo32w (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = Store.fld w 0 32 := by
  simp only [BitVec.toNat_setWidth, Store.fld, Nat.pow_zero, Nat.div_one]; omega

structure NG where
  c : CInfoH
  xb : BitVec 64
  xws : List (BitVec 64)
  xlim : Nat
  o : Nat
  rest : SepProp
  f1 : Nat
  usL : List Handle

def NG.off (g : NG) : Nat := Store.fld (g.xws.getD (g.o + 1) 0) 32 32

inductive Cut | entry | n (g : NG)

end ConLecheX86.Prove.F5c.CtAt.Cty

namespace ConLecheX86.Prove.F5c.CtAt

variable [XHost]

end ConLecheX86.Prove.F5c.CtAt
