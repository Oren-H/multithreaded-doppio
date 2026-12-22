module

public import ConLecheX86.F2.Prove.F9.Sg.StoresStringH
public import ConLecheX86.M4a.NamesLink

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

/-- The name of a decoded constant value is the decode of its name handle. -/
theorem storedName_cv {st : Store} {cv : CValH} {v : ConstantVal} (h : st.decCV cv = some v) :
    st.decodeN cv.name = some v.name := by
  simp only [Store.decCV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨n, hn, _, _, _, _, rfl⟩ := h
  exact hn

/-- The name of a decoded constant record is the decode of its name handle. -/
theorem storedName_ci {st : Store} {ci : CInfoH} {c : ConstantInfo} (h : st.decCI ci = some c) :
    st.decodeN ci.cv.name = some c.name := by
  cases ci <;>
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  case axiomInfo cv => obtain ⟨v, hv, rfl⟩ := h; exact storedName_cv hv
  case defnInfo cv x hint => obtain ⟨v, hv, _, _, rfl⟩ := h; exact storedName_cv hv
  case thmInfo cv => obtain ⟨v, hv, rfl⟩ := h; exact storedName_cv hv
  case indInfo cv caps => obtain ⟨v, hv, _, _, rfl⟩ := h; exact storedName_cv hv
  case ctorInfo cv nP nF T => obtain ⟨v, hv, _, _, rfl⟩ := h; exact storedName_cv hv
  case recInfo cv a b k rules => obtain ⟨v, hv, _, _, rfl⟩ := h; exact storedName_cv hv

/-- The members' names, one by one: the handle test of a decoded block is the test of its names. -/
theorem storesString_any {st : Store} {wk : Wk} (hwf : st.WF) (hwk : WkOK st wk) :
    ∀ {block : List CInfoH} {blk : List ConstantInfo}, block.mapM st.decCI = some blk →
      (block.any fun ci => nameIs wk ci.cv.name .stringName) = blk.any (·.name == stringName)
  | [], blk, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | ci :: block, blk, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨c, hc, cs, hcs, rfl⟩ := h
    simp only [List.any_cons, storesString_any hwf hwk hcs, nameIs_iff hwf hwk (storedName_ci hc)]
    rfl

/-- **On a record that decodes to `D`, `storesStringH` is `declStoresString D`.** -/
theorem storesStringH_eq {st : Store} {wk : Wk} {d : DeclH} {D : Declaration} (hwf : st.WF) (hwk : WkOK st wk)
    (hd : st.decD d = some D) : storesStringH wk d = declStoresString D := by
  cases d <;>
    simp only [Store.decD, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hd
  case axiomDecl cv => obtain ⟨v, hv, rfl⟩ := hd; exact nameIs_iff hwf hwk (storedName_cv hv) _
  case defnDecl cv x hint => obtain ⟨v, hv, _, _, rfl⟩ := hd; exact nameIs_iff hwf hwk (storedName_cv hv) _
  case thmDecl cv x => obtain ⟨v, hv, _, _, rfl⟩ := hd; exact nameIs_iff hwf hwk (storedName_cv hv) _
  case opaqueDecl cv x => obtain ⟨v, hv, _, _, rfl⟩ := hd; exact nameIs_iff hwf hwk (storedName_cv hv) _
  case quotDecl k cv => obtain ⟨v, hv, rfl⟩ := hd; rfl
  case indDecl block nP => obtain ⟨blk, hb, rfl⟩ := hd; exact storesString_any hwf hwk hb

end ConLecheX86.Link
