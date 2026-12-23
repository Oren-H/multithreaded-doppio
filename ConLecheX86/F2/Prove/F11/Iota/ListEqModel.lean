import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Iota.ListEqModel

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.Iota.ListEq
open ConLecheX86.Prove.F11.Iota.ListEq (drop_end)

theorem ann_end {I : IndCtx RState} (fe : EnvV) {as bs : List Handle} {i : Nat}
    (hi : i = min as.length bs.length) (σ : RState) :
    (@listAnnEqF2 RState I fe (as.drop i) (bs.drop i) : AM RState Bool) σ =
      .ok (decide (as.length = bs.length), σ) := by
  rcases drop_end hi with ⟨h1, h2, hl⟩ | ⟨b, bs', h1, h2, hl⟩ | ⟨a, as', h1, h2, hl⟩
  · rw [h1, h2, decide_eq_true hl]; rfl
  · rw [h1, h2, decide_eq_false hl]; rfl
  · rw [h1, h2, decide_eq_false hl]; rfl

theorem ann_step {I : IndCtx RState} (fe : EnvV) {as bs : List Handle} {i : Nat} (ha : i < as.length)
    (hb : i < bs.length) :
    (@listAnnEqF2 RState I fe (as.drop i) (bs.drop i) : AM RState Bool) =
      (do if ← @annEqF2 RState I fe coreWalkFuel as[i] bs[i] then
        @listAnnEqF2 RState I fe (as.drop (i + 1)) (bs.drop (i + 1)) else pure false) := by
  rw [List.drop_eq_getElem_cons ha, List.drop_eq_getElem_cons hb]; rfl

end ConLecheX86.F2.Prove.F11.Iota.ListEq
