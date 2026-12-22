import ConLecheX86Text.Version9
import ConLecheX86.F2.Compose.Supply.KnotC3
import ConLecheX86.F2.Compose.Supply.KnotC3Kept
import ConLecheX86.F2.Compose.Supply.KnotC3Wc

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Supply.KnotC3Plugs

open ConLecheX86.F2.Compose.Supply.KnotC3

/-- **`hc3` relative to the seven routine plugs** (every other callee contract paid). -/
theorem knotFns_c3_plugs [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version9.code ConLecheX86.Text.Version9.rodata]
    (hwcm : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, WhnfCoreMeetsAt M V)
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
    (oDB : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.Supply.GivenFClosed.HdbodyM M V) :
    Hc3 :=
  knotFns_c3_rel hwcm
    (ConLecheX86.F2.Compose.Supply.KnotC3Wc.whnfCoreHyp_c3 hrp hir)
    ConLecheX86.F2.Compose.Supply.KnotC3Kept.inferOut_c3
    ConLecheX86.F2.Compose.Supply.KnotC3Kept.whnfOut_c3
    oRN oUA oIB
    ConLecheX86.F2.Compose.Supply.KnotC3Kept.defeqOut_c3
    oDB

end ConLecheX86.F2.Compose.Supply.KnotC3Plugs
