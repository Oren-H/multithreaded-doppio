import ConLecheX86.Compose.LinkF8.CtCross

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Kept ConLecheX86.Prove.View

namespace ConLecheX86.Compose.LinkF8

/-- **An expression node is not a level node.** -/
theorem e_ne_l {st : Store} {h h' : Nat} (hE : IsE st h) (hL : IsLevelN st h') : h ≠ h' := by
  rintro rfl
  obtain ⟨n, hn⟩ := hE
  obtain ⟨l, hl⟩ := hL
  rw [hn] at hl
  cases hl

/-- A level node of a store is one of every larger store. -/
theorem IsLevelN.ext {st st' : Store} (hext : st ≤ st') {h : Nat} (hL : IsLevelN st h) : IsLevelN st' h := by
  obtain ⟨l, hl⟩ := hL
  refine ⟨l, ?_⟩
  change st.nodes[h]?.map Entry.node = _ at hl
  show st'.nodes[h]?.map Entry.node = _
  cases he : st.nodes[h]? with
  | none => rw [he] at hl; cases hl
  | some ent => rw [hext.nodes h ent he]; rw [he] at hl; exact hl

/-- **T11 through a step that keeps it** (the store grows, old level nodes' word 2 is kept, new ones' is `0`). -/
theorem T11Rel.grow {s s' : RState} {ws ws' : List (BitVec 64)} (hr : T11Rel s ws) (h1 : s'.lsimp = s.lsimp)
    (h2 : s'.lnz = s.lnz) (hext : s.store ≤ s'.store)
    (hold : ∀ h, IsLevelN s.store h → ws'.getD (h + 2) 0#64 = ws.getD (h + 2) 0#64)
    (hnew : ∀ h, IsLevelN s'.store h → ¬ IsLevelN s.store h → ws'.getD (h + 2) 0#64 = 0#64) :
    T11Rel s' ws' := by
  refine ⟨?_, ?_, ?_⟩
  · intro h hL'
    rw [h1]
    by_cases hL : IsLevelN s.store h
    · rw [hold h hL]; exact hr.simp h hL
    · rw [hnew h hL' hL]
      cases hg : s.lsimp.get? h with
      | none => rfl
      | some _ => exact absurd (hr.dom h (by rw [hg]; rfl)) hL
  · intro h hs; rw [h1] at hs; exact IsLevelN.ext hext (hr.dom h hs)
  · intro h; rw [h2]; exact hr.lnz h

/-- **A step that keeps `sideLog`, `ruleC` and `leqvC` keeps `SideRel` (same images).** -/
theorem SideRel.congr {s s' : RState} {r q : DImg} (hr : SideRel s r q) (h0 : s'.sideLog = s.sideLog)
    (h1 : s'.ruleC = s.ruleC) (h2 : s'.leqvC = s.leqvC) : SideRel s' r q := by
  obtain ⟨a, b, c, d, e, f⟩ := hr
  exact ⟨h0 ▸ a, h0 ▸ b, c, d, fun i => by rw [h1]; exact e i, fun i => by rw [h2]; exact f i⟩

end ConLecheX86.Compose.LinkF8
