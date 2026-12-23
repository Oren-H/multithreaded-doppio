import ConLecheX86.F2.Prove.F11.Iota.Pal
import ConLecheX86.F2.Compose.Values.IndOutM
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.Prove.F11.G2.EnvForms
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.F2.Compose.Values.IndOutM (WM KnM)

namespace ConLecheX86.F2.Compose.Values.IndOutMPal

/-- **`h_pal` of `indOutWholeM_of`** at `M V L`, without hypothesis. -/
theorem pal_wholeM [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V) :
    ∀ (fe : EnvV) (im : ConLecheX86.F2.Prove.F7.KImg
          (ConLecheX86.F2.Prove.F11.Drv.tierE (WM M V) (KnM V.L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
          (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO).V) (σ : RState) (cc : BitVec 64)
        (cij c : CInfoH) (cs : List CInfoH) (rl : RecRuleH),
        ConLecheX86.F2.Prove.F7.KRep
          (ConLecheX86.F2.Prove.F11.Drv.tierE (WM M V) (KnM V.L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
          (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO).V fe im σ →
        (∀ c ∈ cs, ConLecheX86.Prove.F11.G2.CInfoLive σ.store c) →
        (∀ c ∈ cs, ∃ n, fe.findV σ.store n = some c) →
        fe.findV σ.store rl.ctor = some cij →
        c ∈ cs → rl ∈ ConLecheX86.Prove.F11.Iota.recRules c →
        (ConLecheX86.F2.Prove.F11.Iota.crecV (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L).crec im.env cc cij →
        ConLecheX86.Prove.F11.Iota.PALive σ.store cij rl :=
  fun _fe _im _σ _cc _cij _c _cs _rl hk _hlive hfound hfnd hc hrl _hcr =>
    ConLecheX86.F2.Prove.F11.Iota.Pal.palive_of_krep (W := WM M V) hk hfound hfnd hc hrl

end ConLecheX86.F2.Compose.Values.IndOutMPal
