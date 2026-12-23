import ConLecheX86.FlushCone.Prove.Cap16.RehashStage

open Kraken.X64

namespace ConLecheX86.Prove.Cap16.RehashLaws

open ConLecheX86.Model ConLecheX86.Model.Store

/-- A tiled stretch that starts at or below the top ends at or below it, in a well-formed store. -/
theorem tiles_le_top {st : Store} (hwf : st.WF) {a b : Nat} (ht : st.Tiles a b) (ha : a ≤ st.top) :
    b ≤ st.top := by
  induction ht with
  | refl => exact ha
  | step ent he _ ih => exact ih (hwf.span _ ent he).2

/-- **The promotion top is at or below the store's top**, from the flush's tiling fact. -/
theorem tiledTo_le_top {st : Store} (hwf : st.WF) {PT : Nat} (hT : st.TiledTo PT) : PT ≤ st.top :=
  tiles_le_top hwf hT hwf.top_pos

end ConLecheX86.Prove.Cap16.RehashLaws
