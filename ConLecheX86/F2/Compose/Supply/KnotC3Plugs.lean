import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Supply.KnotC3
import ConLecheX86.F2.Compose.Supply.KnotC3Kept
import ConLecheX86.F2.Compose.Supply.KnotC3Wc
import ConLecheX86.F2.Compose.Knot.PlugMQ

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Supply.KnotC3Plugs

open ConLecheX86.F2.Compose.Supply.KnotC3

/-- **`hc3` relative to the seven routine plugs** (every other callee contract paid). -/
theorem knotFns_c3_plugs [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (oWR : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, WmRunAt M V)
    (hwp : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, WmProjAt M V)
    (hrp : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ReduceProjAt M V)
    (hir : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, IotaRecAt M V)
    (oRN : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ReduceNatAt M V)
    (oUA : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, WhnfCoreUaAt M V)
    (oIB : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, InferBodyAt M V)
    (oIL : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, InferLamBodyAt M V)
    (oDB : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.Supply.GivenFClosed.HdbodyM M V) :
    Hc3 :=
  knotFns_c3_rel (ConLecheX86.F2.Compose.Supply.KnotC3Wc.whnfCoreHyp_c3 hrp hir hwp) oWR
    ConLecheX86.F2.Compose.Supply.KnotC3Kept.inferOut_c3
    ConLecheX86.F2.Compose.Supply.KnotC3Kept.whnfOut_c3
    oRN oUA oIB oIL
    ConLecheX86.F2.Compose.Supply.KnotC3Kept.defeqOut_c3
    ConLecheX86.F2.Compose.Knot.PlugMQ.moveAt_c3
    oDB

end ConLecheX86.F2.Compose.Supply.KnotC3Plugs
