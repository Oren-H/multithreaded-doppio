import ConLecheX86.F2.Prove.F11.G0.PiBinders
import ConLecheX86.F2.Prove.F11.G0.CodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind
set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F11.G0.PiBinders

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0
open ConLecheX86.F2.Prove.F11.G0.PiBindersCode (code)
open ConLecheX86.Prove.F11.WalkPureAux (lt3)
open ConLecheX86.Prove.F11.G0.PiBinders (piBindP piBindP_pi piBindP_other piBinders_core)
variable {σ : Type} [IndCtx σ]
open ConLecheX86.Prove.Store (ArenaOK2 FieldsOK2 StoreImg2)
open ConLecheX86.Prove.F11 (IbRoom IbRoomOK IbRoomAcc IbList round8)
open ConLecheX86.Prove.F11.G0.PiResult (tag_pi_iff)
open ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (end_mem)
variable [XHost]

theorem ib_pi_binders_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_pi_binders k) :
    (ConLecheX86.F2.Prove.F11.G0.piBindersC σ).Meets 0 (Kraken.Labels.label! "ib_pi_binders") :=
  ib_pi_binders_meets_code (ConLecheX86.F2.Prove.F11.G0.PiBindersCode.code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.F11.G0.PiBinders
