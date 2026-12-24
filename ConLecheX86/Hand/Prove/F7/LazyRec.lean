import ConLecheX86.F2.Prove.F7.Lazy
import ConLecheX86.F2.Prove.F7.StepRec
import ConLecheX86.F2.Prove.F7.StepHead2Base

open Kraken.X64

open ConLeche
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Lazy
open ConLecheX86.F2.Prove.F7.Step (hht)

/-- A side's slots read from another list with the same three words. -/
theorem slots_keep {V : KView} {env : V.Env} {sl sl' : List (BitVec 64)} {u : Bool} {hint : ReducibilityHint} {hd : Handle}
    (h0 : sl'.getD 0 0#64 = sl.getD 0 0#64) (h3 : sl'.getD 3 0#64 = sl.getD 3 0#64) (h4 : sl'.getD 4 0#64 = sl.getD 4 0#64)
    {fe : EnvV} {σ : RState} (h : SlotsOfL V fe σ env sl 0 u hint hd) : SlotsOfL V fe σ env sl' 0 u hint hd := by
  obtain ⟨g0, g3, g4, g5⟩ := h
  exact ⟨h0.trans g0, fun hu => (congrArg (BitVec.setWidth 32) h3).trans (g3 hu), fun hu hc => by
    have g := g4 hu hc
    rw [show 4 + 3 * 0 = 4 from rfl] at g ⊢
    rw [h4]; exact g, fun hu => by
    have g := g5 hu
    rw [show 4 + 3 * 0 = 4 from rfl] at g ⊢
    rw [h4]; exact g⟩

end ConLecheX86.F2.Prove.F7.Lazy
