import ConLecheX86Text.Version37
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Bridge.WalkFitM
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestOccC
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Compose.Supply.ZeroWords

open Kraken.X64

open X86WP X86WP.Mech ConLecheX86.Check
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.NestOccM

variable [XHost]

theorem nest_occ_of_nativeM
    (nestOccKR_of_nestOccKM : ∀ [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
      (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ {nd d : Nat} {lbl : Int64}, 96 ≤ nd →
      (∀ fe (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ,
        ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
        x.kept.wb.toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64) →
      ConLecheX86.F2.Prove.F11.nestOccK.Meets d lbl →
      (ConLecheX86.F2.Prove.F11.NestN.nestOccKR T nd).Meets d lbl)
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {n : Nat} (hn : 96 ≤ n)
    (h : ConLecheX86.F2.Prove.F11.nestOccK.Meets 0 (Kraken.Labels.label! "ib_nest_occ")) :
    (ConLecheX86.F2.Prove.F11.NestN.nestOccKR T n).Meets 0 (Kraken.Labels.label! "ib_nest_occ") :=
  nestOccKR_of_nestOccKM M L T hV hn (ConLecheX86.F2.Compose.Bridge.WalkFitM.hwfit_wholeM M L) h

theorem nest_occ_closed_wholeM {code ro : Program} [HostOf code ro] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK]
    (nestOccKR_of_nestOccKM : ∀ [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
      (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ {nd d : Nat} {lbl : Int64}, 96 ≤ nd →
      (∀ fe (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ,
        ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
        x.kept.wb.toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64) →
      ConLecheX86.F2.Prove.F11.nestOccK.Meets d lbl →
      (ConLecheX86.F2.Prove.F11.NestN.nestOccKR T nd).Meets d lbl)
    (ib_nest_occ_closed : ∀ [XHost] {code ro : Program} [HostOf code ro] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK],
      ConLecheX86.Text.F2.fn.lps_has <:+: code → ConLecheX86.Text.F2.fn.walk_wrap <:+: code →
      ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.ib_nest_occ k →
        ConLecheX86.F2.Prove.F11.nestOccK.Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (P_lps_has : ConLecheX86.Text.F2.fn.lps_has <:+: code)
    (P_walk_wrap : ConLecheX86.Text.F2.fn.walk_wrap <:+: code)
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.ib_nest_occ k) {n : Nat} (hn : 96 ≤ n) :
    (ConLecheX86.F2.Prove.F11.NestN.nestOccKR T n).Meets 0 (Kraken.Labels.label! "ib_nest_occ") :=
  nest_occ_of_nativeM nestOccKR_of_nestOccKM M L T hV hn
    (ib_nest_occ_closed (ro := ro) P_lps_has P_walk_wrap hk)

end ConLecheX86.F2.Compose.Supply.NestOccM
