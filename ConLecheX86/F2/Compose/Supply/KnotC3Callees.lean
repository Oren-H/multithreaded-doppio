import ConLecheX86Text.Version29
import ConLecheX86.F2.Compose.Supply.KnotC3Plugs
import ConLecheX86.F2.Compose.Knot.PlugWP
import ConLecheX86.F2.Compose.Knot.PlugRP
import ConLecheX86.F2.Compose.Knot.PlugIR
import ConLecheX86.F2.Compose.Knot.PlugRN
import ConLecheX86.F2.Compose.Knot.PlugUD
import ConLecheX86.F2.Compose.Knot.PlugIB
import ConLecheX86.Hand.Compose.PlugUA
import ConLecheX86.F2.Compose.Knot.PlugIBText
import ConLecheX86.F2.Compose.Knot.PlugIRText

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Supply.KnotC3Callees

open ConLecheX86.F2.Compose.Supply.KnotC3

/-- **`hc3` relative to the plugs' callees and `defeq_body`.** -/
theorem knotFns_c3_callees [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
    (hlit : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.Knot.PlugRP.ProjLeavesAt M V)
    (hiota : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.Knot.PlugIR.IotaCalleesAt M V)
    (hrn : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ∃ nd, nd ≤ 65536 ∧ ConLecheX86.F2.Compose.Knot.PlugRN.RnCalleesAt M V nd)
    (hcv : ConLecheX86.F2.Compose.Knot.PlugUD.CvalNativeDW)
    (hib : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.Knot.PlugIB.InferBodyCalleesAt M V)
    (oWR : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, WmRunAt M V)
    (oDB : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.Supply.GivenFClosed.HdbodyM M V) :
    Hc3 :=
  ConLecheX86.F2.Compose.Supply.KnotC3Plugs.knotFns_c3_plugs
    oWR (ConLecheX86.F2.Compose.Knot.PlugWP.wmProjAt hlit oWR)
    (ConLecheX86.F2.Compose.Knot.PlugRP.reduceProjAt hlit)
    (ConLecheX86.F2.Compose.Knot.PlugIR.iotaRecAt hiota)
    (ConLecheX86.F2.Compose.Knot.PlugRN.reduceNatAt hrn)
    (ConLecheX86.Hand.Compose.PlugUA.whnfCoreUaAt hcv
      (ConLecheX86.F2.Compose.Supply.KnotC3Wc.whnfCoreHyp_c3
        (ConLecheX86.F2.Compose.Knot.PlugRP.reduceProjAt hlit) (ConLecheX86.F2.Compose.Knot.PlugIR.iotaRecAt hiota)
        (ConLecheX86.F2.Compose.Knot.PlugWP.wmProjAt hlit oWR)))
    (ConLecheX86.F2.Compose.Knot.PlugIB.inferBodyAt hib)
    (ConLecheX86.F2.Compose.Knot.PlugIB.inferLamAt hib)
    oDB

end ConLecheX86.F2.Compose.Supply.KnotC3Callees
