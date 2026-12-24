import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Supply.KnotC3Open4
import ConLecheX86.F2.Compose.Supply.KnotC3IotaFlat
import ConLecheX86.F2.Compose.Supply.KnotC3IotaRanked

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Supply.KnotC3Iota

open ConLecheX86.F2.Compose.Supply.KnotC3

theorem iotaCallees_c3 [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.Knot.PlugIR.IotaCalleesAt M V := by
  intro M _ hM V
  obtain ⟨nd, hnd, hflat⟩ := ConLecheX86.F2.Compose.Supply.KnotC3IotaFlat.iotaFlat_c3_all M hM V
  exact ⟨nd, hnd, hflat, ConLecheX86.F2.Compose.Supply.KnotC3IotaRanked.iotaRanked_c3 M hM V⟩

/-- **`hc3` relative to `oA` only.** -/
theorem knotFns_c3_open5 [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (oWR : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, WmRunAt M V)
    (oA : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb → ∀ V : ConLecheX86.F2.Compose.Views,
      ∀ g : Nat, ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (g + 1) → ConLecheX86.F2.Compose.BodyBelowM M V.WL g →
        ConLecheX86.F2.Compose.DefeqArmsOutM M V.WL g) :
    Hc3 :=
  ConLecheX86.F2.Compose.Supply.KnotC3Open4.knotFns_c3_open4 iotaCallees_c3 oWR oA

end ConLecheX86.F2.Compose.Supply.KnotC3Iota
