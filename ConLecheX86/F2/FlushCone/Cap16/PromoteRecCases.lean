import ConLecheX86.FlushCone.Cap16.PromoteRecCases
import ConLecheX86.F2.FlushCone.Cap16.PromoteRecInst
import ConLecheX86.F2.FlushCone.Cap16.RecFireNamed
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom CRecOK crecSize kindOf KindAt u32At tableOfK listWords
  ListAt c5Of RuleAt FireAt)
open ConLecheX86.Cap16 (denoteAgree)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.F2.Prove.Cap16.RecInv
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.RecInv
open ConLecheX86.F2.Flush.Promote

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame
open_if_ns ConLecheX86.F2.Prove.Cap16.Top ConLecheX86.F2.Prove.Cap16.EnvFrame ConLecheX86.F2.Prove.Cap16.TopValue ConLecheX86.F2.Prove.Cap16.EnvGate ConLecheX86.F2.Prove.Cap16.GoLeafArms
open_if_ns ConLecheX86.F2.Prove.Cap16
open ConLecheX86.Prove.Cap16.TopValue
open_if_ns ConLecheX86.Prove.Cap16.RecRho ConLecheX86.F2.Prove.Cap16.RecRho ConLecheX86.Prove.Cap16.RecMem

variable [X86WP.XHost]

/-- **The record at `r12`, as the arm's invariant reads it.** -/
theorem arm_rec {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V} (hinv : AtArm x gh) {k0 : Nat} {v : CValH}
    {mI rP : Nat} {isK : Bool} {rs : List RecRuleH}
    (hc : x.fe.base.consts[k0]? = some (.recInfo v mI rP isK rs)) (ho : x.e.off[k0]? = some gh.i) :
    CRecOK gh.e.ews gh.e.et gh.i (.recInfo (v.mapH gh.rho) mI rP isK rs) ∧
      TailsIn gh.e.ews gh.i (.recInfo (v.mapH gh.rho) mI rP isK rs) ∧
      FireAtW gh.e.ews gh.i ∧ FireLive gh.e.ews x.sb x.st gh.i ∧
      gh.i + crecSize gh.e.ews gh.i ≤ gh.e.ews.length := by
  have hgo : gh.e.off[k0]? = some gh.i := by rw [hinv.off]; exact ho
  have hrow : gh.V.consts[k0]? = some (.recInfo (v.mapH gh.rho) mI rP isK rs) := by
    rw [hinv.view_cur k0 gh.i ho rfl, hc]; rfl
  refine ⟨hinv.rep.crec k0 _ gh.i hrow hgo, hinv.tails k0 _ gh.i hrow ho,
    hinv.fire_at_cur k0 gh.i ho (Nat.le_refl _), hinv.fire_cur k0 gh.i ho (Nat.le_refl _), ?_⟩
  have := tile_le_et hinv.rep hgo; have := hinv.rep.et_le; omega

theorem arm_cv {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V} (hinv : AtArm x gh) {k0 : Nat} {v : CValH}
    {mI rP : Nat} {isK : Bool} {rs : List RecRuleH}
    (hc : x.fe.base.consts[k0]? = some (.recInfo v mI rP isK rs)) (ho : x.e.off[k0]? = some gh.i)
    {st' : Store} {hs hs' : List Handle} (hl : PromotedList x.sb x.st gh.st st' hs hs')
    (hlive : ∀ u ∈ hs, x.sb ≤ u → (x.st.node? u).isSome) :
    v.mapH (rhoR gh hs hs') = v.mapH gh.rho := by
  have hcvren : ∀ u ∈ v.hs, RenOK x gh u := hinv.renamed_cur k0 _ gh.i hc ho rfl
  exact cv_congr (fun u hu => PromotedList.rho_keep hinv.scratch.1 hl hinv.imgok.wf2 hlive
    (fun hge => ((hcvren u hu).1 hge).2) (hcvren u hu).2)

set_option maxHeartbeats 4000000 in
theorem rec_inv_empty {V : Tables2} (hP : ∀ {st : Store} {img : StoreImg2} {vi : V.Img}, V.ok st img vi →
      PayloadOK2 st img.us)
    {x : PromoArgs2 V} {gh : Ghost V} (hb : EnvAtBoundary2 x) (hinv : AtArm x gh)
    {k0 : Nat} {v : CValH} {mI rP : Nat} {isK : Bool}
    (hc : x.fe.base.consts[k0]? = some (.recInfo v mI rP isK [])) (ho : x.e.off[k0]? = some gh.i)
    {st' : Store} {img' : StoreImg2} {vi' : V.Img}
    (hl : PromotedList x.sb x.st gh.st st' [] [])
    (hok' : StoreImgOK2 st' img')
    (hvok' : V.ok st' img' vi') (hgr' : Grow2 gh.img img') (hlr' : LitResOK st' x.lr)
    (hsc' : ScratchOK x.st img'.us (scrW x)) (hsa' : SrcAgree x.st st' x.sb)
    (hdecl' : st'.decl = gh.st.decl)
    (hnw' : ∀ (hh : Handle) (v : NodeN), st'.node? hh = some (.n v) → gh.st.node? hh = none →
      ConLecheX86.F2.Prove.Env.nw img'.us hh = 0)
    (hcz' : F2.Flush.Promote.CacheZero2 st' img'.us gh.st.top)
    (hpz' : ConLecheX86.Model.Store.PadsOK2 st' img'.us) :
    AtDone x (afterR gh k0 (.recInfo v mI rP isK []) st' img' vi' [] [] gh.e.ews) := by
  obtain ⟨hcrec, htl, hfa, hfl, hT⟩ := arm_rec hinv hc ho
  have h6 : kindOf gh.e.ews gh.i = 6 := hcrec.2.2.2.2.1
  have e : CInfoH.mapH (rhoR gh [] []) (.recInfo v mI rP isK []) = .recInfo (v.mapH gh.rho) mI rP isK [] := rfl
  refine rec_inv_core hP hb hinv hc ho h6 hl (fun u hu => by simp at hu) ?_ hok' hvok' hgr' hlr' hsc' hsa'
    hdecl' hnw' rfl (fun q _ _ => rfl) (fun q _ => rfl) (by rw [e]; exact hcrec) (by rw [e]; exact htl) rfl h6
    rfl hfa (arm_named hinv hc ho) hfl hcz' hpz'
  intro u hu
  left
  have hu' : u ∈ v.hs := by simpa [CInfoH.hs] using hu
  exact hu'

end ConLecheX86.F2.Prove.Cap16.RecInv
