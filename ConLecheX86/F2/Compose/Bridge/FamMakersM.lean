import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Bridge.SFitWholeM
import ConLecheX86.F2.Compose.Bridge.LeafReadersB
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Compose.Supply.StepWalk
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Bridge.SFitWholeMText
import ConLecheX86.F2.Compose.Supply.WalkCallees

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Bridge.FamMakersM

theorem inst1_supplyM [XHost] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] [ConLecheX86.F2.Prove.Store.MkApp.FarOK]
    {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {Lb : Nat} (hM : M.Is Lb) {L2 : Lim2}
    (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hTV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw) {c : Nat} (hc : 32 ≤ c)
    {k_app k_bvar k_lam k_pi k_let k_proj k_wrap k_ir : Nat}
    (h_app : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k_app)
    (h_bvar : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar k_bvar)
    (h_lam : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam k_lam)
    (h_pi : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k_pi)
    (h_let : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let k_let)
    (h_proj : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k_proj)
    (h_wrap : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_wrap)
    (h_ir : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k_ir) :
    (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T c).Meets 0 (Kraken.Labels.label! "inst1_m") :=
  ConLecheX86.F2.Compose.Bridge.LeafReadersB.leafInst1IK_of_inst1C T
    (ConLecheX86.F2.Compose.Bridge.L38.inst1C_plainM_of_callees (dm := 16) hM Lw T hTV
      (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M Lw) hc (by decide)
      (fun st0 i0 => ConLecheX86.F2.Compose.Supply.StepWalk.calleesM_wk h_app h_lam h_pi h_bvar
        h_let h_proj h_wrap i0 st0)
      h_ir)

end ConLecheX86.F2.Compose.Bridge.FamMakersM
