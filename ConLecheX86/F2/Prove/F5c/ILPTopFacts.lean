import ConLecheX86.F2.Prove.F5c.LPModelT

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

namespace ConLecheX86.F2.Prove.F5c.ILPTop

/-- Pair `j` of the lists is an identity pair at `st`: `vsL[j]` is the level node `param ksL[j]`. -/
def IdPair (st : Store) (ksL vsL : List Handle) (j : Nat) : Prop :=
  st.viewL? (vsL.getD j 0) = some (.param (ksL.getD j 0))

/-- The `hasLP` cutoff: `e` and the store. -/
theorem wt_cut {p : MemoPolicy} {st : Store} {ks us : List Handle} {e : Handle} (hl : st.hasLP e = false) :
    instLPWTF2 p st ks us e = some (e, st) := by
  unfold instLPWTF2; simp [hl]

end ConLecheX86.F2.Prove.F5c.ILPTop
