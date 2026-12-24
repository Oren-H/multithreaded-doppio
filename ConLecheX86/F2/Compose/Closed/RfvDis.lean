import ConLecheX86Text.Version26
import ConLecheX86.F2.Compose.Closed.StepRfv
import ConLecheX86.F2.Compose.Closed.Part277d

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Closed.RfvDis

variable [XHost]

theorem ib_replace_fvars_closed_c3 {ro : Program} [HostOf ConLecheX86.Text.Version26.code ro]
    {dm : Nat} (h32 : 32 ≤ dm) (hlt : dm < 2 ^ 32)
    (i0 : ConLecheX86.Prove.Store.StoreTImg) (st0 : Store) (dd : Nat) :
    (ConLecheX86.F2.Prove.F11.Rfv.rfvTopC (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV i0 st0) dm dd).Meets (dd + 32)
      (Kraken.Labels.label! "ib_replace_fvars") :=
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  ConLecheX86.F2.Compose.Closed.StepRfv.ib_replace_fvars_closed_c3
    ConLecheX86.F2.Compose.Closed.Part277d.rfv_cycle_callees (ro := ro) h32 hlt i0 st0 dd

end ConLecheX86.F2.Compose.Closed.RfvDis
