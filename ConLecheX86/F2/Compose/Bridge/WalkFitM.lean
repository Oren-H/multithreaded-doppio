import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View
open_if_ns ConLecheX86.F2.Prove.F0.LayoutMap

namespace ConLecheX86.F2.Compose.Bridge.WalkFitM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost]

omit [XHost] in
theorem kept_wfitM {M : LMap} {L2 : _} {fe : _} {img : _} {k : KeptW} {σ : _}
    (h : F2.Prove.View.WholeM.keptOKW M L2 fe img k σ) :
    k.wb.toNat + 8 * aWords ≤ 2 ^ 64 :=
  h.2.wfit

theorem hwfit_wholeM (M : LMap) {L2 : _} (L : WholeLaws L2) :
    ∀ fe (x : KImg (F2.Prove.View.WholeM.wholeKView M L)) σ,
      KRep (F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      x.kept.wb.toNat + 8 * aWords ≤ 2 ^ 64 :=
  fun _ _ _ h => kept_wfitM h.2.2.2.2

end ConLecheX86.F2.Compose.Bridge.WalkFitM
