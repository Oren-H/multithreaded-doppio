import ConLecheX86.Prove.F5c.CtyAt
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
open ConLecheX86.Prove.Kept (cvalRead halfGetC)

namespace ConLecheX86.Prove.F5c.CtAt.Cval

open ConLecheX86.Prove.F5c ConLecheX86.Prove.F5c.CtAt ConLecheX86.Prove.F5c.CtAt.Facts
open ConLecheX86.Prove.F5c.CtAt.Cty (wpS_rax wpS_rdx hi32_eq lo32_eq lo32w)

variable [XHost]

omit [XHost] in
theorem kind2 {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hk : Env.KindAt ws lim o c)
    (h : BitVec.setWidth 8 (ws.getD o 0#64) = 2#8) :
    ∃ v, defnVal c = some v ∧ Store.fld (ws.getD (o + 2) 0) 32 32 = v := by
  have h2 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h2
  have hf : Store.fld (ws.getD o 0) 0 8 = 2 := by
    show Store.fld (ws.getD o 0#64) 0 8 = 2
    simp only [Store.fld, Nat.pow_zero, Nat.div_one]; omega
  cases c with
  | defnInfo cv v hh => exact ⟨v, rfl, hk.2.1⟩
  | axiomInfo cv => exact absurd (hf.symm.trans hk) (by decide)
  | thmInfo cv => exact absurd (hf.symm.trans hk) (by decide)
  | indInfo cv caps => exact absurd (hf.symm.trans hk.1) (by decide)
  | ctorInfo cv np nf ind => exact absurd (hf.symm.trans hk.1) (by decide)
  | recInfo cv mI rP isK rules => exact absurd (hf.symm.trans hk.1) (by decide)

structure NG where
  c : CInfoH
  xb : BitVec 64
  xws : List (BitVec 64)
  xlim : Nat
  o : Nat
  rest : SepProp
  f1 : Nat
  usL : List Handle
  v : Handle

def NG.off (g : NG) : Nat := Store.fld (g.xws.getD (g.o + 1) 0) 32 32

inductive Cut | entry | n (g : NG)

end ConLecheX86.Prove.F5c.CtAt.Cval

namespace ConLecheX86.Prove.F5c.CtAt

variable [XHost]

end ConLecheX86.Prove.F5c.CtAt
