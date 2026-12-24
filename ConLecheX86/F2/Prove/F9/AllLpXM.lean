import ConLecheX86Text.Version37
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.Hand.Prove.Lpu2.TopMeets
import ConLecheX86.Hand.Prove.Lpu.LiftU

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Prove.F9.Resolve

variable [XHost] (T : ConLecheX86.F2.Prove.F11.TierI)

theorem all_lparams_defined_meetsXM {k kL k2 nd : Nat} (M : LMap) (hnd : 96 ≤ nd) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    (hwfit : ∀ fe (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ,
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
        x.kept.wb.toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64)
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.all_lparams_defined k)
    (hkL : XInfixAt ConLecheX86.Text.Version37.fn.lpu kL)
    (hk2 : XInfixAt ConLecheX86.Text.Version37.fn.lpu2 k2)
    (hfirst : ConLecheX86.Hand.Prove.Lpu2.Top.firstC.Meets 0 (Kraken.Labels.label! "names_first"))
    (hw : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    (ConLecheX86.Prove.F9.Exh.exh (allLPDN T nd)).Meets 0 (Kraken.Labels.label! "all_lparams_defined") :=
  ConLecheX86.Hand.Prove.Lpu.Lift.allLPDX_of_UM T M L hV hnd hwfit
    (ConLecheX86.Hand.Prove.Lpu2.Top.all_lparams_defined_meets_u2 hk hkL hk2 hfirst hw)

/-- AllLp's C form again at the map, from the X form (`Exh.meets_of_exh`). -/
theorem all_lparams_defined_meets_ofXM {k kL k2 nd : Nat} (M : LMap) (hnd : 96 ≤ nd) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    (hwfit : ∀ fe (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ,
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
        x.kept.wb.toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64)
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.all_lparams_defined k)
    (hkL : XInfixAt ConLecheX86.Text.Version37.fn.lpu kL)
    (hk2 : XInfixAt ConLecheX86.Text.Version37.fn.lpu2 k2)
    (hfirst : ConLecheX86.Hand.Prove.Lpu2.Top.firstC.Meets 0 (Kraken.Labels.label! "names_first"))
    (hw : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    (allLPDN T nd).Meets 0 (Kraken.Labels.label! "all_lparams_defined") :=
  ConLecheX86.Prove.F9.Exh.meets_of_exh
    (all_lparams_defined_meetsXM T M hnd L hV hwfit hk hkL hk2 hfirst hw)

end ConLecheX86.F2.Prove.F9.Resolve
