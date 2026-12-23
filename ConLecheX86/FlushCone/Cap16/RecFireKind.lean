import ConLecheX86.FlushCone.Cap16.PromoteRecFire
import ConLecheX86.FlushCone.Cap16.RecFireNamed

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom EnvRep CRecOK crecSize kindOf KindAt u32At tableOfK listWords
  ListAt c5Of RuleAt FireAt)
open ConLecheX86.Cap16 (denoteAgree)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.Prove.Cap16.RecInv

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame
open ConLecheX86.Prove.Cap16.TopValue ConLecheX86.Prove.Cap16.RecRho ConLecheX86.Prove.Cap16.RecMem

variable [X86WP.XHost]

theorem fire_kind_new (ws : List (BitVec 64)) (o : Nat) (rs' : List Rule) (fi' : Fire)
    (h2 : 2 * pOf ws o + 4 * nOf ws o + 2 ≤ 2 * ws.length)
    (hlen : 2 * pOf ws o + recLen ws (pOf ws o) (nOf ws o) ≤ 2 * ws.length)
    (hn : rs'.length = nOf ws o)
    (hkd : fi'.kind = (fireOf ws (pOf ws o) (nOf ws o)).1.kind)
    (hlv : fi'.lev.length = (fireOf ws (pOf ws o) (nOf ws o)).1.lev.length)
    (hpn : fi'.pins.length = (fireOf ws (pOf ws o) (nOf ws o)).1.pins.length)
    (hr : RunIn ws o (pOf ws o) (recRun ws (pOf ws o) (nOf ws o) rs' fi')) :
    fireKind (setHalves ws (2 * pOf ws o) (recRun ws (pOf ws o) (nOf ws o) rs' fi')) o = fireKind ws o := by
  have hfb : fireBase (setHalves ws (2 * pOf ws o) (recRun ws (pOf ws o) (nOf ws o) rs' fi')) o =
      fireBase ws o := hr.fb_eq
  have e3 : fireBase ws o = pOf ws o + 2 * nOf ws o := rfl
  unfold fireKind
  rw [hfb, e3, ← kind_byte, ← kind_byte, RecMem.fld_lo, RecMem.fld_lo,
    fire_same ws (pOf ws o) (nOf ws o) rs' fi' h2 hlen hn hlv hpn hkd (pOf ws o + 2 * nOf ws o) 0 0 (by omega)
      (by have := two_le_length_fireU32 (fireOf ws (pOf ws o) (nOf ws o)).1 (fireOf ws (pOf ws o) (nOf ws o)).2.1
          omega)
      (by rw [fireU32_kind, fireU32_kind]; exact hkd)]

end ConLecheX86.Prove.Cap16.RecInv
