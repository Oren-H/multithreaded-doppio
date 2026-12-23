import ConLecheX86.FlushCone.Cap16.RecRegionPure
import ConLecheX86.FlushCone.Cap16.PromoteRecFireStmt
import ConLecheX86.F2.FlushCone.Cap16.PromoteRecFireStmt
import ConLecheX86.FlushCone.Cap16.PromoteRecView
import ConLecheX86.FlushCone.Cap16.PartTopValue
import ConLecheX86.F2.FlushCone.Cap16.PartTopValue
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Env (EnvRep)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom EnvAcc CRecOK crecSize kindOf KindAt u32At)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.F2.Prove.Cap16.RecRegion118
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.RecRegion118
open ConLecheX86.F2.Flush.Promote

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame
open_if_ns ConLecheX86.F2.Prove.Cap16.Top ConLecheX86.F2.Prove.Cap16.EnvFrame ConLecheX86.F2.Prove.Cap16.TopValue ConLecheX86.F2.Prove.Cap16.EnvGate ConLecheX86.F2.Prove.Cap16.GoLeafArms
open_if_ns ConLecheX86.F2.Prove.Cap16
open ConLecheX86.Prove.Cap16.RecInv ConLecheX86.Prove.Cap16.RecMem
open_if_ns ConLecheX86.F2.Prove.Cap16.RecInv ConLecheX86.Prove.Cap16.RecRho ConLecheX86.F2.Prove.Cap16.RecRho

variable [X86WP.XHost]

/-! ## The record is a REC -/

theorem rec_of_kind {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V} (hinv : AtArm x gh)
    {k0 : Nat} {c : CInfoH} (hc : x.fe.base.consts[k0]? = some c) (ho : x.e.off[k0]? = some gh.i)
    (hk6 : kindOf gh.e.ews gh.i = 6) :
    ∃ (v : CValH) (mI rP : Nat) (isK : Bool) (rs : List RecRuleH), c = .recInfo v mI rP isK rs := by
  have hgo : gh.e.off[k0]? = some gh.i := by rw [hinv.off]; exact ho
  have hrow : gh.V.consts[k0]? = some (mapCv gh.rho c) := by
    rw [hinv.view_cur k0 gh.i ho rfl, hc]; rfl
  exact rec_kind hk6 (hinv.rep.crec k0 _ gh.i hrow hgo).2.2.2.2

/-! ## The header word, as two halves -/

/-! ## The bounds -/

theorem rec_facts {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V} (hinv : AtArm x gh) {k0 : Nat} {v : CValH}
    {mI rP : Nat} {isK : Bool} {rs : List RecRuleH}
    (hc : x.fe.base.consts[k0]? = some (.recInfo v mI rP isK rs)) (ho : x.e.off[k0]? = some gh.i) :
    RecFacts gh.e.ews gh.i rs.length := by
  obtain ⟨hcrec, htl, hfa, hfl, hT⟩ := arm_rec hinv hc ho
  have hn := n_eq_len hinv hc ho
  have kt : KTails gh.e.ews gh.i (.recInfo (v.mapH gh.rho) mI rP isK rs) := htl.2.2.1
  simp only [KTails] at kt
  refine ⟨htl.1, hT, hn, fun hpos => ?_, kt.2.2.1, kt.2.2.2⟩
  have h1 := kt.1
  unfold InTile at h1
  have ep : pOf gh.e.ews gh.i = fld (gh.e.ews.getD (gh.i + 4) 0) 32 32 := rfl
  rw [ep]
  omega

/-! ## The guard -/

end ConLecheX86.F2.Prove.Cap16.RecRegion118
