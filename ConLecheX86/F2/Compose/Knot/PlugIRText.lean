import ConLecheX86.F2.Compose.Knot.PlugIR
import ConLecheX86.F2.Prove.F7.IotaRecText
import ConLecheX86.F2.Prove.F5.SpineText2
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Prove.Env.EnvFindText

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Knot.PlugIR

theorem iotaRecAt_of [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) (hcal : IotaCalleesAt M V) :
  ∃ ni : Nat, ni + 128 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (f + 1) →
      (ConLecheX86.F2.Prove.F7.WhnfCore.irC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) ni f).Meets 0 (Kraken.Labels.label! "iota_rec") := by
  obtain ⟨_ki, hi⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_iota_rec
  obtain ⟨_ke, he⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_env_find
  obtain ⟨_ks, hs⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_spine
  obtain ⟨nd, hnd, ⟨hct, hilp, hirr, his, hls, hrba, hml⟩, hrk⟩ := hcal
  refine ⟨0, by decide, fun f hb => ?_⟩
  obtain ⟨hdl, hica, hicf, hiio, hle, hpm⟩ := hrk f hb
  exact ConLecheX86.F2.Compose.BridgeF7.whnfCore_ir_of_iotaRec
    (ConLecheX86.F2.Prove.F7.IotaRec.iota_rec_meets (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) hi f nd hnd hct hdl
      (ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets he) hilp hirr his hica hicf hiio hle hls hpm hrba
      (ConLecheX86.F2.Prove.F5.Spine.spine_fill_meets_f2 hs) (ConLecheX86.F2.Prove.F5.Spine.spine_len_meets_f2 hs)
      hml)

theorem iotaRecAt [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
    (hcal : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, IotaCalleesAt M V) :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views,
  ∃ ni : Nat, ni + 128 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (f + 1) →
      (ConLecheX86.F2.Prove.F7.WhnfCore.irC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) ni f).Meets 0 (Kraken.Labels.label! "iota_rec") :=
  fun M _ hM V => iotaRecAt_of M V (hcal M hM V)

end ConLecheX86.F2.Compose.Knot.PlugIR
