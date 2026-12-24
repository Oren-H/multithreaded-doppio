import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Supply.KnotC3Callees
import ConLecheX86.F2.Compose.Supply.KnotC3Cval
import ConLecheX86.F2.Compose.Knot.PlugDB

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Supply.KnotC3Open

open ConLecheX86.F2.Compose.Supply.KnotC3

/-- **`hc3` relative to the open callees of the plugs.** -/
theorem knotFns_c3_open [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (hlit : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.Knot.PlugRP.ProjLeavesAt M V)
    (hiota : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.Knot.PlugIR.IotaCalleesAt M V)
    (hrn : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ∃ nd, nd ≤ 65536 ∧ ConLecheX86.F2.Compose.Knot.PlugRN.RnCalleesAt M V nd)
    (hib : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.Knot.PlugIB.InferBodyCalleesAt M V)
    (oWR : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, WmRunAt M V)
    (hW : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb → ∀ V : ConLecheX86.F2.Compose.Views,
      ConLecheX86.F2.Prove.F7.DefeqC.NatNameSlot (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL))
    (hlv : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb → ∀ V : ConLecheX86.F2.Compose.Views,
      ∀ m : Nat, (ConLecheX86.F2.Prove.F7.lvlEquivC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL) m).Meets 0
        (Kraken.Labels.label! "lvl_equiv"))
    (hpw : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb → ∀ V : ConLecheX86.F2.Compose.Views,
      (ConLecheX86.F2.Prove.F7.propPwC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) 288).Meets 0
        (Kraken.Labels.label! "prop_pw"))
    (oA : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb → ∀ V : ConLecheX86.F2.Compose.Views,
      ∀ g : Nat, ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (g + 1) → ConLecheX86.F2.Compose.BodyBelowM M V.WL g →
        ConLecheX86.F2.Compose.DefeqArmsOutM M V.WL g) :
    Hc3 :=
  ConLecheX86.F2.Compose.Supply.KnotC3Callees.knotFns_c3_callees hlit hiota hrn
    ConLecheX86.F2.Compose.Supply.KnotC3Cval.cvalNativeDW_c3 hib oWR
    (ConLecheX86.F2.Compose.Knot.PlugDB.hdbodyAt hW hlv hpw oA)

end ConLecheX86.F2.Compose.Supply.KnotC3Open
