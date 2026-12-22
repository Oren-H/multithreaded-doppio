import ConLecheX86Text.Version9
import ConLecheX86.F2.Compose.Supply.KnotC3Open2
import ConLecheX86.F2.Compose.Knot.PlugDBC

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Supply.KnotC3Open3

open ConLecheX86.F2.Compose.Supply.KnotC3

/-- **`hc3` relative to `hiota`, `hib`, `oA`.** -/
theorem knotFns_c3_open3 [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version9.code ConLecheX86.Text.Version9.rodata]
    (hiota : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.Knot.PlugIR.IotaCalleesAt M V)
    (hib : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.Knot.PlugIB.InferBodyCalleesAt M V)
    (oA : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb → ∀ V : ConLecheX86.F2.Compose.Views,
      ∀ g : Nat, ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (g + 1) → ConLecheX86.F2.Compose.DefeqArmsOutM M V.WL g) :
    Hc3 :=
  ConLecheX86.F2.Compose.Supply.KnotC3Open2.knotFns_c3_open2 hiota hib
    ConLecheX86.F2.Compose.Knot.PlugDBC.natNameSlotAt ConLecheX86.F2.Compose.Knot.PlugDBC.lvlEquivAt
    ConLecheX86.F2.Compose.Knot.PlugDBC.propPwAt oA

end ConLecheX86.F2.Compose.Supply.KnotC3Open3
