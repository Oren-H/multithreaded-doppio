import ConLecheX86.Prove.F9.PinView
import ConLecheX86.Prove.F9.PinClosed

open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link

namespace ConLecheX86.Prove.F9.Pin

theorem recG_some {H : Nat → Option BV} {b : Nat} {ci : ConstantInfo} (h : recG H b = some ci) :
    ∃ nm lps ty p, gN H (b + 1) = some nm ∧ gE H (b + 2) = some ty ∧ gR H (b + 3) = some p ∧ p ≤ 2 ∧
      (List.range p).mapM (fun j => gN H (b + 4 + j)) = some lps ∧ ci.toConstantVal = ⟨nm, lps, ty⟩ := by
  delta recG at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨kind, -, nm, hnm, ty, hty, p, hp, h⟩ := h
  split at h
  case isFalse => simp at h
  rename_i hp2
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨lps, hlps, hrest⟩ := h
  refine ⟨nm, lps, ty, p, hnm, hty, hp, hp2, hlps, ?_⟩
  repeat' (first
    | (simp only [Option.some.injEq] at hrest; subst hrest; rfl)
    | (rw [Option.bind_eq_some_iff] at hrest; obtain ⟨_, -, hrest⟩ := hrest)
    | (simp at hrest; done)
    | (split at hrest))

theorem recG_cv {H : Nat → Option BV} {b : Nat} {ci : ConstantInfo} (h : recG H b = some ci) :
    gN H (b + 1) = some ci.toConstantVal.name ∧ gE H (b + 2) = some ci.toConstantVal.type ∧
      gR H (b + 3) = some ci.toConstantVal.levelParams.length ∧
      ∀ j x, ci.toConstantVal.levelParams[j]? = some x → gN H (b + 4 + j) = some x := by
  obtain ⟨nm, lps, ty, p, hnm, hty, hp, -, hlps, hcv⟩ := recG_some h
  rw [hcv]
  have hlen : lps.length = p := by
    have := mapM_some_length hlps
    simpa using this
  refine ⟨hnm, hty, by rw [hlen]; exact hp, fun j x hx => ?_⟩
  have hj : j < p := by
    have := (List.getElem?_eq_some_iff.mp hx).1
    simp only at this; omega
  obtain ⟨y, hy, hry⟩ := mapM_getElem? hlps (List.getElem?_range hj)
  simp only at hx
  rw [hx] at hry
  cases hry
  exact hy

def PinRecAt (st : Store) (hs : List (BitVec 32)) (b : Nat) (cv : ConstantVal) : Prop :=
  st.decodeN (hs.getD (b + 1) 0#32).toNat = some cv.name ∧
  st.decodeE (hs.getD (b + 2) 0#32).toNat = some cv.type ∧
  (hs.getD (b + 3) 0#32).toNat = cv.levelParams.length ∧
  ∀ j x, cv.levelParams[j]? = some x → st.decodeN (hs.getD (b + 4 + j) 0#32).toNat = some x

theorem PinsOK.recAt {st : Store} {hs : List (BitVec 32)} (h : PinsOK st hs) {b : Nat} {ci : ConstantInfo}
    (hr : recG gH b = some ci) (hx : st.ctx = [] ∨ ci.toConstantVal.type.hasFvar = false := by exact Or.inr rfl) : PinRecAt st hs b ci.toConstantVal := by
  obtain ⟨hn, he, hl0, hl⟩ := recG_cv hr
  exact ⟨h.name hn, hx.elim (fun hc => h.exprC hc he) (fun hx => h.expr he hx), h.raw hl0, fun j x hx => h.name (hl j x hx)⟩

end ConLecheX86.Prove.F9.Pin
