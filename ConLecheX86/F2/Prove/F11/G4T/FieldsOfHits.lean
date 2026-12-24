import ConLecheX86.F2.Prove.F11.G4T.FieldsOf
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsOf
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.FieldsOfHits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.FieldsOf
open_if_ns ConLecheX86.Prove.F11.G4T.FieldsOf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.FieldsOf

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsOf (code)

/-! ## The scan's facts -/

section Scan

variable [XHost] (T : TierI)

/-- The facts after `ib_nest_occ`, one pair on. -/
theorem hitsRegs_next {a : IArgs T Args} {s s' : MachineData} {g : G T} {h : H T} {j : Nat}
    (hh : HitsRegs T a s g h j) (hjl : j < nI T a)
    (h13 : s'.regs.r13 = s.regs.r13) (hbp : s'.regs.rbp = s.regs.rbp)
    (hsi : s'.regs.rsi.toBitVec = s.regs.rsi.toBitVec + 8#64)
    (hcx : s'.regs.rcx.toBitVec = s.regs.rcx.toBitVec - 1#64)
    (h8 : s'.regs.r8.toBitVec.toNat = (ConLecheX86.Prove.F11.G4T.FieldsOf.hitsJ a.a.ihs g.i (j + 1)).length)
    (h9 : s'.regs.r9.toBitVec.toNat = ((ConLecheX86.Prove.F11.G4T.FieldsOf.hitsJ a.a.ihs g.i (j + 1)).getD 0 default).2) :
    HitsRegs T a s' g h (j + 1) := by
  obtain ⟨hiF, h130, hfw, hocc, hrepH, hgeoH, hextH, hφH, hextH_pk, hlw, hbp0, hj, hsi0, hcx0, -, -⟩ := hh
  refine ⟨hiF, by rw [h13]; exact h130, hfw, hocc, hrepH, hgeoH, hextH, hφH, hextH_pk, hlw, by rw [hbp]; exact hbp0,
    hjl, ?_, ?_, h8, h9⟩
  · rw [hsi, hsi0, ConLecheX86.Prove.F11.G4T.FieldsOf.ih_next]
  · rw [hcx]; exact ConLecheX86.Prove.F11.G4T.FieldsOf.cnt_down hcx0 hjl

end Scan

/-! ## The region -/

section RegionsH

variable [XHost] (T : TierI)

end RegionsH

end ConLecheX86.F2.Prove.F11.G4T.FieldsOf
