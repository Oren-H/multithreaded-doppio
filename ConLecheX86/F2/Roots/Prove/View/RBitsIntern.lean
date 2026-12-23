import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Model2.RepairResOK
import ConLecheX86.F2.Model2.RepairC2Back
import ConLecheX86.Prove.View.RBitsIntern

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

namespace ConLecheX86.F2.Prove.View

/-- `Grows` along `intern2` (a helper, no record twin): a hit keeps the store; a miss: models' `intern_growsF2`. -/
theorem intern2_grows {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hk : st.KidsOK v)
    (hi : st.intern2 v = some (h, st')) : ConLecheX86.Link.Kept.Grows st st' := by
  cases hm : st.index[v]? with
  | some g =>
    rcases intern2_cases hi with ⟨-, rfl⟩ | ⟨hm', -⟩
    · exact ConLecheX86.Link.Kept.Grows.refl _
    · rw [hm] at hm'; cases hm'
  | none =>
    exact ConLecheX86.Link.Kept.intern_growsF2 hwf hk hi

/-- `View.storeStepR_intern` at `intern2`. -/
theorem storeStepR_intern {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hk : st.KidsOK v)
    (hi : st.intern2 v = some (h, st')) : ConLecheX86.Prove.View.StoreStepR st st' :=
  ConLecheX86.Prove.View.storeStepR_of_grows hwf (intern2_spec hwf hk hi).1 (intern2_grows hwf hk hi)

/-- `View.storeStepR_intern` at `internC2`. -/
theorem storeStepR_internC2 {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hk : st.KidsOK v)
    (hi : st.internC2 v = some (h, st')) : ConLecheX86.Prove.View.StoreStepR st st' :=
  ConLecheX86.Prove.View.storeStepR_of_grows hwf (internC2_spec hwf hk hi).1
    (ConLecheX86.Link.Kept.intern_growsC2 hwf hk hi)

end ConLecheX86.F2.Prove.View
