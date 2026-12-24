import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Supply.DeclStepOf
import ConLecheX86.F2.Compose.Supply.PayHstepB
import ConLecheX86.F2.Compose.Supply.PinListX
import ConLecheX86.F2.Compose.Supply.GClosedKC
import ConLecheX86.F2.Compose.Values.KeepsDeclClosedA

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.DeclStepClosed

/-- **`decl_step` at every call**, closed. -/
theorem hstep_closed (h64 : System.Platform.numBits = 64) :
    ∀ (a : CallArgs), ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata],
      (ConLecheX86.Prove.F9.ArmX.stepXC (ConLecheX86.F2.Compose.ValueM.IM a)).Meets 0
        (Kraken.Labels.label! "decl_step") :=
  PayHstepB.hstep_d PinListX.hP_closed
    (DeclStepOf.hgate_of ConLecheX86.F2.Compose.Values.KeepsDeclClosedA.keepsDecl_AW_closed_binder
      (GClosedKC.g_closedKC h64))

end ConLecheX86.F2.Compose.Supply.DeclStepClosed
