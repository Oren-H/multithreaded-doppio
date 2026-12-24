import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Compose.Supply.StuckEtaM
import ConLecheX86.F2.Prove.F7.EtaCertMeets
import ConLecheX86.F2.Prove.F7.CtxK
import ConLecheX86.F2.Prove.F7.EtaCertMeetsText

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose

variable [XHost]

theorem etaCert_ofM_closed
    {L2 : Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hfree : ConLecheX86.F2.Prove.F7.CtxFree (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L))
    (hco : (ConLecheX86.F2.Prove.F7.ctxOpenC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      ConLecheX86.Compose.Supply.cNeed).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (hin : (ConLecheX86.F2.Prove.F7.inst1K (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      ConLecheX86.Compose.Supply.cNeed).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hap : (ConLecheX86.F2.Prove.F7.mkAppK (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      ConLecheX86.Compose.Supply.cNeed).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    {k : Nat} (n : Nat) (hk : XInfixAt ConLecheX86.Text.Version37.fn.eta_cert k)
    (hK : ConLecheX86.F2.Prove.F7.KnotMeets (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n) :
    (ConLecheX86.F2.Prove.F7.etaCertC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n).Meets 0
      (Kraken.Labels.label! "eta_cert") :=
  etaCert_ofM
    (fun W K {_} hk' n' hK' nd hnd hfree hF hIn hA =>
      ConLecheX86.F2.Prove.F7.EtaCert.eta_cert_meets W K hk' n' hK' nd hnd hfree hF hIn hA)
    M L hfree hco hin hap n hk hK

end ConLecheX86.F2.Compose
