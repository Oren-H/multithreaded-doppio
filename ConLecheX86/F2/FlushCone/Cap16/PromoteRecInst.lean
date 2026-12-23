import ConLecheX86.FlushCone.Cap16.PromoteRecInst
import ConLecheX86.F2.FlushCone.Cap16.PromoteRecInv
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom CRecOK crecSize kindOf KindAt u32At tableOfK listWords
  ListAt c5Of RuleAt FireAt)
open ConLecheX86.Cap16 (denoteAgree)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.F2.Prove.Cap16.RecInv
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.RecInv
open ConLecheX86.F2.Flush.Promote

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame
open_if_ns ConLecheX86.F2.Prove.Cap16.Top ConLecheX86.F2.Prove.Cap16.EnvFrame ConLecheX86.F2.Prove.Cap16.TopValue ConLecheX86.F2.Prove.Cap16.EnvGate ConLecheX86.F2.Prove.Cap16.GoLeafArms
open_if_ns ConLecheX86.F2.Prove.Cap16
open ConLecheX86.Prove.Cap16.TopValue
open_if_ns ConLecheX86.Prove.Cap16.RecRho ConLecheX86.F2.Prove.Cap16.RecRho ConLecheX86.Prove.Cap16.RecMem
open_if_ns ConLecheX86.F2.Prove.Cap16.RecMem

variable [X86WP.XHost]

omit [X86WP.XHost] in
theorem tile_le_et {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg}
    (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e) {k o : Nat} (ho : e.off[k]? = some o) : o + crecSize e.ews o ≤ e.et := by
  have ht := hr.tile k o ho
  cases h1 : e.off[k + 1]? with
  | none => rw [h1, Option.getD_none] at ht; omega
  | some o' =>
    rw [h1, Option.getD_some] at ht
    have hkz : k + 1 < V.base.consts.size := by rw [← hr.off_len]; exact (List.getElem?_eq_some_iff.mp h1).1
    have hc := hr.crec (k + 1) _ o' (Array.getElem?_eq_getElem hkz) h1
    have := hc.1
    omega

end ConLecheX86.F2.Prove.Cap16.RecInv
