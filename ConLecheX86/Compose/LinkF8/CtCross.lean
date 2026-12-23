import ConLecheX86.Compose.LinkF8.Ct
import ConLecheX86.Prove.Kept.ModelGrow

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Kept ConLecheX86.Prove.View

namespace ConLecheX86.Compose.LinkF8

/-- A const node of a store is one of every larger store. -/
theorem IsConstN.ext {st st' : Store} (hext : st ≤ st') {h : Nat} (hC : IsConstN st h) : IsConstN st' h := by
  obtain ⟨n, us, hn⟩ := hC
  refine ⟨n, us, ?_⟩
  change st.nodes[h]?.map Entry.node = _ at hn
  show st'.nodes[h]?.map Entry.node = _
  cases he : st.nodes[h]? with
  | none => rw [he] at hn; cases hn
  | some ent => rw [hext.nodes h ent he]; rw [he] at hn; exact hn

/-- **T8/T9 through a step that keeps them** (the store grows, old const nodes' word 3 is kept, new ones' is `0`). -/
theorem T89Rel.grow {s s' : RState} {ws ws' : List (BitVec 64)} (hr : T89Rel s ws) (h1 : s'.constTy = s.constTy)
    (h2 : s'.constVal = s.constVal) (hext : s.store ≤ s'.store)
    (hold : ∀ h, IsConstN s.store h → ws'.getD (h + 3) 0#64 = ws.getD (h + 3) 0#64)
    (hnew : ∀ h, IsConstN s'.store h → ¬ IsConstN s.store h → ws'.getD (h + 3) 0#64 = 0#64) : T89Rel s' ws' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h hC'
    rw [h1]
    by_cases hC : IsConstN s.store h
    · rw [hold h hC]; exact hr.ty h hC
    · rw [hnew h hC' hC]
      cases hg : s.constTy.get? h with
      | none => rfl
      | some _ => exact absurd (hr.tydom h (by rw [hg]; rfl)) hC
  · intro h hC'
    rw [h2]
    by_cases hC : IsConstN s.store h
    · rw [hold h hC]; exact hr.val h hC
    · rw [hnew h hC' hC]
      cases hg : s.constVal.get? h with
      | none => rfl
      | some _ => exact absurd (hr.valdom h (by rw [hg]; rfl)) hC
  · intro h hs; rw [h1] at hs; exact IsConstN.ext hext (hr.tydom h hs)
  · intro h hs; rw [h2] at hs; exact IsConstN.ext hext (hr.valdom h hs)

end ConLecheX86.Compose.LinkF8
