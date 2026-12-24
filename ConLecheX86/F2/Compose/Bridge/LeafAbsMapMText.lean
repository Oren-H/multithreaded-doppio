import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Bridge.LeafAbsMapM
import ConLecheX86.F2.Compose.Supply.Abs

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.View ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Walk
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Compose.Bridge.LeafAbsMapM

open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge
open ConLecheX86.F2.Compose.Bridge.LeafAbsA (absV keptNew fixA liveE_decodes)
variable {L2 : ConLecheX86.Model.Lim2}
variable [XHost]

theorem leafAbsRangeK_checker2M [ConLecheX86.F2.Prove.Store.MkApp.FarOK] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.abs_range k) (nd : Nat) (hnd : 112 ≤ nd)
    {kap kla kpi kbv kle kpr kwr : Nat}
    (hap : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app kap)
    (hla : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam kla)
    (hpi : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi kpi)
    (hbv : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar kbv)
    (hle : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let kle)
    (hpr : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj kpr)
    (hwr : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kwr) :
    (ConLecheX86.F2.Prove.F11.Leaf.absRangeK T nd).Meets 0 (Kraken.Labels.label! "abs_range") :=
  leafAbsRangeK_of_absRangeCM M L T hV
    (fun st0 vi0 dd =>
      ConLecheX86.F2.Compose.Supply.Abs.absRange_native hk hap hla hpi hbv hle hpr hwr st0 vi0 dd)
    nd hnd (by simp only [ConLecheX86.Prove.F7.cStackSlack]; lia)

theorem leafAbsRangeK_f5b1M [ConLecheX86.F2.Prove.Store.MkApp.FarOK] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.abs_range k) (nd : Nat) (hnd : 112 ≤ nd)
    {kap kla kpi kbv kle kpr kwr : Nat}
    (hap : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app kap)
    (hla : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam kla)
    (hpi : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi kpi)
    (hbv : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar kbv)
    (hle : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let kle)
    (hpr : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj kpr)
    (hwr : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kwr) :
    (ConLecheX86.F2.Prove.F11.Leaf.absRangeK T nd).Meets 0 (Kraken.Labels.label! "abs_range") :=
  leafAbsRangeK_checker2M M L T hV hk nd hnd hap hla hpi hbv hle hpr hwr

theorem g4AbsRangeK_checker2M [ConLecheX86.F2.Prove.Store.MkApp.FarOK] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.abs_range k) (nd : Nat) (hnd : 112 ≤ nd)
    {kap kla kpi kbv kle kpr kwr : Nat}
    (hap : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app kap)
    (hla : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam kla)
    (hpi : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi kpi)
    (hbv : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar kbv)
    (hle : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let kle)
    (hpr : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj kpr)
    (hwr : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kwr) :
    (ConLecheX86.F2.Prove.F11.G4.absRangeK T nd).Meets 0 (Kraken.Labels.label! "abs_range") :=
  ConLecheX86.F2.Compose.Bridge.Reindex.g4AbsRangeK_of_leaf
    (leafAbsRangeK_checker2M M L T hV hk nd hnd hap hla hpi hbv
      hle hpr hwr)

end ConLecheX86.F2.Compose.Bridge.LeafAbsMapM
