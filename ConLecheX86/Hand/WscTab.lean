import ConLecheX86.M3a.ScopeLink
import ConLecheX86.Prove.F5.Wscoped2C
import ConLecheX86.Prove.Lvl.LvlC

open Kraken.X64

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Prove.Lvl.LvlC (lo32 hi32)

namespace ConLecheX86.Hand.WscTab

/-- **What a word of the table promises**: a nonzero low half `e` decodes to a term scoped at the high half. -/
def WscOK (st : Store) (ws : List (BitVec 64)) : Prop :=
  ∀ w ∈ ws, lo32 w ≠ 0 → ∃ E : Expr, st.decodeE (lo32 w) = some E ∧ E.wscopedB (hi32 w) = true

theorem WscOK.zero (st : Store) (n : Nat) : WscOK st (List.replicate n 0#64) := by
  intro w hw h0
  rw [List.eq_of_mem_replicate hw] at h0
  exact absurd rfl h0

/-- A store extension keeps every word true. -/
theorem WscOK.ext {st st' : Store} (hx : st.Ext st') {ws : List (BitVec 64)} (h : WscOK st ws) : WscOK st' ws := by
  intro w hw h0
  obtain ⟨E, hd, hb⟩ := h w hw h0
  exact ⟨E, decodeE_ext hx hd, hb⟩

/-- The word at index `i` (`getD`), when its low half is nonzero, is a word of the table. -/
theorem WscOK.getD {st : Store} {ws : List (BitVec 64)} (h : WscOK st ws) (i : Nat)
    (h0 : lo32 (ws.getD i 0#64) ≠ 0) :
    ∃ E : Expr, st.decodeE (lo32 (ws.getD i 0#64)) = some E ∧ E.wscopedB (hi32 (ws.getD i 0#64)) = true := by
  rw [List.getD_eq_getElem?_getD] at h0 ⊢
  cases hx : ws[i]? with
  | none => rw [hx] at h0; exact absurd rfl h0
  | some w => rw [hx] at h0; exact h w (List.mem_of_getElem? hx) h0

/-- **A hit**: a word with low half `e` and a cursor at most `c` answers `true` at `c`. -/
theorem WscOK.hit {st : Store} (hwf : st.WF) {w : BitVec 64} {e c : Nat}
    (hw : ∃ E : Expr, st.decodeE (lo32 w) = some E ∧ E.wscopedB (hi32 w) = true) (he : lo32 w = e)
    (hc : hi32 w ≤ c) : wscopedBW st c e = some true := by
  obtain ⟨E, hd, hb⟩ := hw
  subst he
  have h0 : wscopedBW st (hi32 w) (lo32 w) = some true := by
    rw [wscopedBW_spec hwf E _ _ hd, hb]
  exact ConLecheX86.Prove.F5.Wscoped2.ws_mono _ hc h0

/-- **A write**: a word whose low half `e` decodes and whose high half `c` has the walk's answer `true` keeps the
table true. -/
theorem WscOK.set {st : Store} (hwf : st.WF) {ws : List (BitVec 64)} (h : WscOK st ws) (i : Nat) {w : BitVec 64}
    {E : Expr} (hd : st.decodeE (lo32 w) = some E) (hb : wscopedBW st (hi32 w) (lo32 w) = some true) :
    WscOK st (ws.set i w) := by
  intro x hx h0
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact h x hx h0
  · refine ⟨E, hd, ?_⟩
    rw [wscopedBW_spec hwf E _ _ hd] at hb
    exact Option.some.inj hb

end ConLecheX86.Hand.WscTab
