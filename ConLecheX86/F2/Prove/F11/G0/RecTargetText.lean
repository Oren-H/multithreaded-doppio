import ConLecheX86.F2.Prove.F11.G0.RecTarget
import ConLecheX86.F2.Prove.F11.G0.Code2Text

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Link.Ind.Facts (ExprOpsAux.tagOf_apply ExprOpsAux.tagV ExprOpsAux.viewApp_apply
  ExprOpsAux.viewBind_apply ExprOpsAux.stripPis_run ExprOps.RelBP ExprOps.denoteBP ExprOpsAux.denoteBP_some)

namespace ConLecheX86.F2.Prove.F11.G0.RecTarget

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)
open ConLecheX86.Prove.Lvl.Zeroness (split8 split24 any_of)
open ConLecheX86.F2.Prove.F11.G0.RecTargetCode (code)
variable [XHost]

/-- **`ib_rec_target` meets `recTargetC`**: the code the reader reads from the pinned text, placed
anywhere in any host program, for every input, every caller's frame and return address, relative to the contract
of `ib_strip_pis_body` (`stripPisBodyC`). -/
theorem ib_rec_target_meets {σ : Type} [IndCtx σ] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_rec_target k)
    (hsp : (stripPisBodyC σ).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body")) :
    (recTargetC σ).Meets 0 (Kraken.Labels.label! "ib_rec_target") :=
  rt_meets_code σ (ConLecheX86.F2.Prove.F11.G0.RecTargetCode.code_eq_text ▸ hk) hsp

end ConLecheX86.F2.Prove.F11.G0.RecTarget
