import ConLecheX86Text.Version14
import ConLecheX86.F2.Compose.Supply.KnotC3Fsi
import ConLecheX86.F2.Compose.Closed.KnotSI

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Supply.KnotC3Closed

open ConLecheX86.F2.Compose.Supply.KnotC3

/-- **`iota_rec`'s output bundle at every map** (`f_si_c3`'s first hypothesis), no hypothesis. -/
theorem iotaRecOutM_c3 [XHost] :
    ConLecheX86.F2.Compose.Supply.FsiBelowM.IotaRecOutMC3 ConLecheX86.Text.Version14.rodata
      (fun M V => ConLecheX86.F2.Compose.IotaRecOutM M V) := by
  intro _ M _ hM V
  obtain ⟨nd, hnd, ⟨h1, h2, h3, h4, h5, h6, h7⟩, hr⟩ :=
    ConLecheX86.F2.Compose.Supply.KnotC3Iota.iotaCallees_c3 M hM V
  exact ⟨nd, hnd, h1, h2, h3, h4, h5, h6, h7,
    fun n hb => (hr n hb).1, fun n hb => (hr n hb).2.1, fun n hb => (hr n hb).2.2.1,
    fun n hb => (hr n hb).2.2.2.1, fun n => ConLecheX86.F2.Compose.Knot.PlugDBC.lvlEquivAt M hM V n⟩

/-- **`prepare_major` under the knot at every map** (`f_si_c3`'s second hypothesis), no hypothesis. -/
theorem prepare_major_belowM_c3 [XHost] :
    ConLecheX86.F2.Compose.Supply.FsiBelowM.PrepareMajorBelowM ConLecheX86.Text.Version14.rodata := by
  intro _ M V _ hM n hb
  obtain ⟨_, _, _, hr⟩ := ConLecheX86.F2.Compose.Supply.KnotC3Iota.iotaCallees_c3 M hM V
  exact (hr n hb).2.2.2.2.2

/-- **`hc3`, closed**: the F7 knot's function theorems at every map, NO hypothesis. -/
theorem knotFns_c3 [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata] : Hc3 :=
  ConLecheX86.F2.Compose.Supply.KnotC3Fsi.knotFns_c3_fsi
    (ConLecheX86.F2.Compose.Closed.KnotSI.f_si_c3 iotaRecOutM_c3 prepare_major_belowM_c3)

/-- `knotFns_c3` at the binder's spelled-out type. -/
example [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata] :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL :=
  knotFns_c3

end ConLecheX86.F2.Compose.Supply.KnotC3Closed
