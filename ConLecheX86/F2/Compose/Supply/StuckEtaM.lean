import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86Text.F2
import ConLecheX86.Compose.Supply.PartFields
import ConLecheX86.F2.Models.Bodies
import ConLecheX86.F2.Compose.Bridge.KnotArmsM
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.CtxK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.G7aEtaSpec
import ConLecheX86.F2.Prove.F7.ProofIrrel
import ConLecheX86.F2.Prove.F7.StuckIrrel
import ConLecheX86.F2.Prove.F7.StuckIrrelText

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose

variable [XHost]

theorem etaCert_ofM
    (eta_cert_meets_code : ∀ (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) {k : Nat},
      XInfixAt ConLecheX86.Text.Version26.fn.eta_cert k → ∀ (n : Nat), ConLecheX86.F2.Prove.F7.KnotMeets W K n →
      ∀ (nd : Nat), nd ≤ 65536 →
      ConLecheX86.F2.Prove.F7.CtxFree W → (ConLecheX86.F2.Prove.F7.ctxOpenC W nd).Meets 0 (Kraken.Labels.label! "ctx_open") →
      (ConLecheX86.F2.Prove.F7.inst1K W nd).Meets 0 (Kraken.Labels.label! "inst1_m") →
      (ConLecheX86.F2.Prove.F7.mkAppK W nd).Meets 0 (Kraken.Labels.label! "st_mk_app") →
      (ConLecheX86.F2.Prove.F7.etaCertC W K n).Meets 0 (Kraken.Labels.label! "eta_cert"))
    {L2 : Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hfree : ConLecheX86.F2.Prove.F7.CtxFree (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L))
    (hco : (ConLecheX86.F2.Prove.F7.ctxOpenC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      ConLecheX86.Compose.Supply.cNeed).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (hin : (ConLecheX86.F2.Prove.F7.inst1K (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      ConLecheX86.Compose.Supply.cNeed).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hap : (ConLecheX86.F2.Prove.F7.mkAppK (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
      ConLecheX86.Compose.Supply.cNeed).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    {k : Nat} (n : Nat) (hk : XInfixAt ConLecheX86.Text.Version26.fn.eta_cert k)
    (hK : ConLecheX86.F2.Prove.F7.KnotMeets (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n) :
    (ConLecheX86.F2.Prove.F7.etaCertC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) n).Meets 0
      (Kraken.Labels.label! "eta_cert") :=
  eta_cert_meets_code (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) hk n hK ConLecheX86.Compose.Supply.cNeed
    (by simp only [ConLecheX86.Compose.Supply.cNeed]; omega) hfree hco hin hap

theorem stuckIrrel_ofM {L2 : Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {k : Nat} (n : Nat)
    (hk : XInfixAt ConLecheX86.Text.Version26.fn.stuck_irrel k)
    (hrec : (ConLecheX86.F2.Prove.F7.armC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2))
      ConLecheX86.Model.M3c.recEtaCertHF2 n).Meets 0 (Kraken.Labels.label! "rec_eta_cert"))
    (hse : (ConLecheX86.F2.Prove.F7.armC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2))
      ConLecheX86.Model.M3c.structEtaCertHF2 n).Meets 0 (Kraken.Labels.label! "struct_eta_cert"))
    (hsu : (ConLecheX86.F2.Prove.F7.armC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2))
      ConLecheX86.Model.M3c.structUnitCertHF2 n).Meets 0 (Kraken.Labels.label! "struct_unit_cert"))
    (hpi : (ConLecheX86.F2.Prove.F7.armC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2))
      ConLecheX86.F2.Prove.F7.ProofIrrel.proofIrrelA n).Meets 0 (Kraken.Labels.label! "proof_irrel")) :
    (ConLecheX86.F2.Prove.F7.armC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2))
      ConLecheX86.Model.M3c.stuckIrrelHF2 n).Meets 0 (Kraken.Labels.label! "stuck_irrel") :=
  ConLecheX86.F2.Prove.F7.StuckIrrel.stuck_irrel_meets (W := ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (K := ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2))
    hk n hrec hse hsu hpi

end ConLecheX86.F2.Compose
