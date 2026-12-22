import ConLecheX86Text.Version9
import ConLecheX86.F2.Compose.Supply.KnotC3Iota
import ConLecheX86.F2.Compose.Closed.KnotDB

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Supply.KnotC3Fsi

open ConLecheX86.F2.Compose.Supply.KnotC3

/-- **`hc3` relative to `f_si` only.** -/
theorem knotFns_c3_fsi [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version9.code ConLecheX86.Text.Version9.rodata]
    (f_si : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb → ∀ V : ConLecheX86.F2.Compose.Views,
        ∀ [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version9.code ConLecheX86.Text.Version9.rodata] {k : Nat} (n : Nat),
        XInfixAt ConLecheX86.Text.F2.fn.stuck_irrel k →
        ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL)
          (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (n + 1) →
        (ConLecheX86.F2.Prove.F7.armC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL)
          (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) ConLecheX86.Model.M3c.stuckIrrelHF2 n).Meets 0
          (Kraken.Labels.label! "stuck_irrel")) :
    Hc3 :=
  ConLecheX86.F2.Compose.Supply.KnotC3Iota.knotFns_c3_open5
    (ConLecheX86.F2.Compose.Closed.KnotDB.oA_c3 f_si)

end ConLecheX86.F2.Compose.Supply.KnotC3Fsi
