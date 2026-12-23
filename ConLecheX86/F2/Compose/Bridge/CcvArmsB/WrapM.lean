import ConLecheX86.F2.Compose.Bridge.CcvArmsB.ResolveM
import ConLecheX86.F2.Compose.Bridge.CcvArmsB.EnsureSortM
import ConLecheX86.F2.Prove.F9.UcCode
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.CrCode
import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Prove.F9.UcCrForm
import ConLecheX86.F2.Prove.F9.UcSpec
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.UcTopSpec
import ConLecheX86.F2.Prove.F9.ArmsWholeStatedM
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.Kept.ResWalkX
import ConLecheX86.F2.Compose.Bridge.CcvArmsB.EnsureSort
import ConLecheX86.Hand.F2.Prove.F9.UcCodeR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.Hand.F2.Prove.F9.UcTopSpecR
import ConLecheX86.Hand.F2.Prove.F9.UcCvR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.IfaceWhole
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.Bridge.CcvArmsB.WrapM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost] {L2 : ConLecheX86.Model.Lim2} (O : Outer L2) (M : LMap)
  {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : ConLecheX86.F2.Prove.F9.IfaceWhole.IfaceWholeLawsR L2 rd room cap preB) {l : Int64}

/-- `cv_resolve` in the arms' form over the map, from `Uc.cvCR`: at the arms' boundary view the call marks, and
`resolve_preM` carries the view's facts to the store and image it leaves, with the outer areas kept across the step
(`hO`) and the H names by `WL`. -/
theorem resolve_of_cvM (WL : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hO : ConLecheX86.F2.Compose.Bridge.CcvArmsB.EnsureSort.OuterKeepCore O)
    (h : ConLecheX86.F2.Prove.F9.Uc.cvCR.Meets 0 l) :
    (ConLecheX86.F2.Prove.F9.Arms.resolveCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets 0 l :=
  ConLecheX86.Compose.Bridge.CcvArmsB.Resolve.meets_refine_res h fun y t m R hargs hacc hm =>
    ConLecheX86.F2.Compose.Bridge.CcvArmsB.ResolveM.resolve_preM O M L WL hO y.S y.B y.d y.σ y.g y.lo y.a t m R
      hargs hacc hm

/-- **`cv_resolve` over the map** from its placement and the contracts of `consts_resolve`, `res_walk` and
`unres_class`. -/
theorem resolve_bridgeM (WL : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hO : ConLecheX86.F2.Compose.Bridge.CcvArmsB.EnsureSort.OuterKeepCore O)
    {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.UcCodeR.code k)
    (hC : ConLecheX86.F2.Prove.F9.Uc.CrForm.crTopXE.Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hW : ConLecheX86.F2.Prove.Kept.Fresh.resWalkX.Meets 0 (Kraken.Labels.label! "res_walk"))
    (hU : ConLecheX86.F2.Prove.F9.Uc.ucTopC.Meets 0 (Kraken.Labels.label! "unres_class")) :
    (ConLecheX86.F2.Prove.F9.Arms.resolveCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets 0
      (Kraken.Labels.label! "cv_resolve") :=
  resolve_of_cvM O M L WL hO (ConLecheX86.F2.Prove.F9.Uc.CvR.cv_resolve_meetsR hk hC hW hU)

/-- **`ensure_sort` over the map from its knot form**: the knot's `ensureSortC` at the map's knot view (`EnsureSortM.NCM`)
refines to the arms' `ensureSortCR`, with `OuterKeepCore` for the outer areas. -/
theorem ensureSort_bridgeM (WL : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hO : ConLecheX86.F2.Compose.Bridge.CcvArmsB.EnsureSort.OuterKeepCore O)
    (h : (ConLecheX86.F2.Compose.Bridge.CcvArmsB.EnsureSortM.NCM M WL).Meets 0 l) :
    (ConLecheX86.F2.Prove.F9.Arms.ensureSortCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets 0 l :=
  Contract.Meets.refine h fun y t m R hargs hacc hm =>
    ConLecheX86.F2.Compose.Bridge.CcvArmsB.EnsureSortM.es_preM O M L WL
      (ConLecheX86.F2.Compose.Bridge.CcvArmsB.EnsureSortM.knotViewM O M) hO y.S y.B y.d y.σ y.g y.lo y.a t m R
      hargs hacc hm

end ConLecheX86.F2.Compose.Bridge.CcvArmsB.WrapM
