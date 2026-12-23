import ConLecheX86.Prove.Kept.FreshMeets

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Kept.Fresh

/-- **Only the R set changes.** -/
theorem freshStore_res {st : Store} {V : EnvV} {h : Handle} {st1 : Store} (hs : freshStore st V h = some st1) :
    st1 = { st with res := st1.res } := by
  unfold freshStore at hs
  split at hs
  · rename_i he
    unfold resMarkH at hs
    rw [if_pos he] at hs
    dsimp only at hs
    cases hc : crGo { st with res := {} } V st.natRes st.strRes {} h st.res with
    | none => rw [hc] at hs; simp at hs
    | some p => rw [hc] at hs; simp only [Option.map_some] at hs; cases hs; rfl
  · cases hs; rfl

end ConLecheX86.Prove.Kept.Fresh
