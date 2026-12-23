import ConLecheX86.F2.FlushCone.Cap16.TopIndProj
import ConLecheX86.F2.FlushCone.Cap16.TopListRen
import ConLecheX86.F2.FlushCone.Cap16.TopEnvFrame
import ConLecheX86.F2.FlushCone.Cap16.PartTopValue
import ConLecheX86.F2.FlushCone.Cap16.TopValueInv
import ConLecheX86.F2.FlushCone.Cap16.PromoteArea
import ConLecheX86.F2.FlushCone.Cap16.PromoteCode2
import ConLecheX86.F2.FlushCone.Cap16.PartPromoteGo2
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.FlushCone.Cap16.PromoteTopInv
import ConLecheX86.F2.FlushCone.Cap16.PromoteTopTable
import ConLecheX86.F2.FlushCone.Cap16.PromoteZero
import ConLecheX86.F2.FlushCone.Cap16.TopIndPhase
import ConLecheX86.F2.FlushCone.Cap16.TopIndStep
import ConLecheX86.F2.FlushCone.Cap16.TopIndZ
import ConLecheX86.F2.Flush.TiledS2Flush
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.FlushCone.Cap16.TopIndZero

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Cap16.TopInd
open_if_ns ConLecheX86.Prove.Cap16.TopInd
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.TopInd

open ConLecheX86.Prove.Cap16.Top (curCtors)
open ConLecheX86.F2.Prove.Cap16.Top
open ConLecheX86.F2.Flush.Promote
open_if_ns ConLecheX86.F2.Prove.Cap16 ConLecheX86.F2.Prove.Cap16.Top

variable [X86WP.XHost]

/-- **`ProjZero`**: with no table at the IND at `r12`, the invariant after its constructors is the one after
its table. -/
theorem projZero (V : Tables2) : ProjZero V := by
  intro x gh k0 v caps hwf hb hinv hc ho hz
  have hmono : x.e.off.Pairwise (· < ·) := hinv.off ▸ hinv.rep.off_mono
  have hk : ∀ k o, x.e.off[k]? = some o → o = gh.i → k = k0 := by
    intro k o h1 h2; subst h2; exact ConLecheX86.Prove.Cap16.TopInd.idx_unique hmono h1 ho
  have hc5 : ConLecheX86.Prove.Env.c5Of x.e.ews gh.i = 0 := by
    rw [← hinv.c5_eq k0 gh.i ho]; exact hz
  exact
    { hinv with
      view_cur := by
        intro k o h1 h2
        rw [hinv.view_cur k o h1 h2, hk k o h1 h2, hc]
        all_goals rfl
      tab_cur := by
        intro k c o h1 h2 h3 h4 h5
        subst h3; exact absurd hc5 h5
      tab_ren := by
        intro k c o h1 h2 h3 h4 h5
        rcases h3 with h3 | ⟨h3, _⟩
        · exact hinv.tab_ren k c o h1 h2 (Or.inl h3) h4 h5
        · subst h3; exact absurd hc5 h5 }

end ConLecheX86.F2.Prove.Cap16.TopInd
