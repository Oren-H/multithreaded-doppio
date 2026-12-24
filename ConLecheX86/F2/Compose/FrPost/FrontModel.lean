import ConLecheX86.M4a.Real
import ConLecheX86.M6.BiRunLink
import ConLecheX86.M1.LinkIntern
import ConLecheX86.Prove.F1.Lines
import ConLecheX86.Prove.F10.FrMainC
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F1.Lines

open Kraken.X64

open ConLeche ConLecheX86.Model
open_if_ns ConLecheX86.Model.Builtin
open ConLecheX86.Model.Parse ConLecheX86.Model.Prep
open ConLecheX86.Prove.F1.Lines
open ConLecheX86.Prove.F10.Prep (ofOrder)
open ConLecheX86.Prove.F1 (bytesU)

namespace ConLecheX86.F2.Compose.FrPost
open_if_ns ConLecheX86.Compose.FrPost
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.FrPost

/-- **The pinned table run from the empty slots is `biInitT`**. -/
theorem biInitT_of_run {st : Store} {r : BiSt} (hctx : st.ctx = []) (hwf : st.WF)
    (hr : runStepsF2 biStrs biSteps ⟨st, emptyH, []⟩ = some r) :
    ∃ o : BiOut, biInitTF2 st = some (o, r.st) ∧ o.H = r.H ∧ o.flags = r.flags := by
  have hT := ConLecheX86.Link.biTable_ok
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hT
  obtain ⟨g, hg, v, hv, rfl, -⟩ := hT
  obtain ⟨-, -, hR, -⟩ := ConLecheX86.Link.runSteps_specF2 (r := ⟨st, emptyH, []⟩) (g := ⟨ConLecheX86.Link.emptyG, []⟩) hctx hwf
    (ConLecheX86.Link.rel_empty st) (by simp [ConLecheX86.Link.FRel]) hr hg
  obtain ⟨wk, hwk, -⟩ := ConLecheX86.Link.wkOfH_spec hR hv rfl
  exact ⟨⟨r.H, r.flags, wk⟩, by simp [biInitTF2, hr, hwk], rfl, rfl⟩

end ConLecheX86.F2.Compose.FrPost
