import ConLecheX86.F2.Prove.F1.MaskNames
import ConLecheX86.Hand.Lp.Walk

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

namespace ConLecheX86.F2.Prove.F1.Masks

variable {st : Store} {P : List Handle} {h : Handle}

theorem OwnNames.declared (hwf : st.WF) (h' : OwnNames st P h) (hd : (st.decodeE h).isSome) : allLPDefinedH st P h = some true := by
  obtain ⟨N, hN, hs⟩ := h'.used hwf (ConLecheX86.Hand.Lp.usedN_spec hwf) hd
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨v, hv⟩ := ConLecheX86.Link.dE_view he
  rw [ConLecheX86.Hand.Lp.allLP_of_usedN hv hN]
  exact congrArg some (decide_eq_true fun n hn => List.contains_iff_mem.mpr (hs n hn))

end ConLecheX86.F2.Prove.F1.Masks
