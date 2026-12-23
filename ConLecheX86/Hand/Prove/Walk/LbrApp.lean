import ConLecheX86.F2.Prove.Walk.GoModel

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.Hand.Prove.Walk.LbrApp

/-- An application's range is the larger of its children's. -/
theorem lbr_app {st : Store} (hwf : st.WF) {h f a : Handle} (hv : st.viewE? h = some (.app f a)) :
    st.lbr h = max (st.lbr f) (st.lbr a) := by
  simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf]

/-- An application past the cutoff whose first child is cut has its second child past the cutoff. -/
theorem lbrCut_app_snd {st : Store} (hwf : st.WF) {h f a : Handle} {d : Nat}
    (hv : st.viewE? h = some (.app f a)) (hh : lbrCut st h d = false) (hf : lbrCut st f d = true) :
    lbrCut st a d = false := by
  have e := lbr_app hwf hv
  simp only [lbrCut, e, Bool.and_eq_true, Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not,
    Nat.not_lt, Nat.not_le] at hh hf ⊢
  omega

end ConLecheX86.Hand.Prove.Walk.LbrApp
