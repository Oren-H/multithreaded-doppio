import ConLecheX86.M1.LinkHC
import ConLecheX86.M1.LinkHdr
import ConLecheX86.M1.LinkBase
import ConLecheX86.Prove.Store.Views

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Link ConLeche

namespace ConLecheX86.Prove.F10.B3

variable {st : Store}

/-- The head constructor of a level, numbered as `tagOf` numbers level nodes. -/
def tagL : Level → Nat
  | .zero => 16 | .succ _ => 17 | .max .. => 18 | .imax .. => 19 | .param _ => 20

theorem tagL_of_view {h : Handle} {u : Level} {v : NodeL} (hd : st.decodeL h = some u)
    (hv : st.viewL? h = some v) : tagL u = ConLecheX86.Prove.Store.tagOf (.l v) := by
  have h0 := decodeL_inv hd
  cases u with
  | zero => rw [hv] at h0; cases h0; rfl
  | succ _ => obtain ⟨_, h1, -⟩ := h0; rw [hv] at h1; cases h1; rfl
  | max _ _ => obtain ⟨_, _, h1, -⟩ := h0; rw [hv] at h1; cases h1; rfl
  | imax _ _ => obtain ⟨_, _, h1, -⟩ := h0; rw [hv] at h1; cases h1; rfl
  | param _ => obtain ⟨_, h1, -⟩ := h0; rw [hv] at h1; cases h1; rfl

/-- The head constructor of a term (literal kind included), numbered as `tagOf` numbers term nodes. -/
def tagE : Expr → Nat
  | .bvar _ => 1 | .fvar .. => 2 | .sort _ => 3 | .const .. => 4 | .app .. => 5 | .lam .. => 6
  | .forallE .. => 7 | .letE .. => 8 | .lit (.natVal _) => 9 | .lit (.strVal _) => 10 | .lit (.byteArrayVal _) => 10
  | .proj .. => 11

theorem tagE_of_view {h : Handle} {e : Expr} {v : NodeE} (hd : st.decodeE h = some e)
    (hv : st.viewE? h = some v) : tagE e = ConLecheX86.Prove.Store.tagOf (.e v) := by
  cases e with
  | bvar _ => have h1 := decodeE_bvar_inv hd; rw [hv] at h1; cases h1; rfl
  | fvar _ _ => obtain ⟨_, _, -, h1, -⟩ := decodeE_fvar_inv hd; rw [hv] at h1; cases h1; rfl
  | sort _ => obtain ⟨_, h1, -⟩ := decodeE_sort_inv hd; rw [hv] at h1; cases h1; rfl
  | const _ _ => obtain ⟨_, _, h1, -⟩ := decodeE_const_inv hd; rw [hv] at h1; cases h1; rfl
  | app _ _ => obtain ⟨_, _, h1, -⟩ := decodeE_app_inv hd; rw [hv] at h1; cases h1; rfl
  | lam _ _ => obtain ⟨_, _, h1, -⟩ := decodeE_lam_inv hd; rw [hv] at h1; cases h1; rfl
  | forallE _ _ => obtain ⟨_, _, h1, -⟩ := decodeE_forallE_inv hd; rw [hv] at h1; cases h1; rfl
  | letE _ _ _ => obtain ⟨_, _, _, h1, -⟩ := decodeE_letE_inv hd; rw [hv] at h1; cases h1; rfl
  | lit l =>
    cases l with
    | natVal _ => have h1 := decodeE_natLit_inv hd; rw [hv] at h1; cases h1; rfl
    | strVal _ => obtain ⟨_, h1, -⟩ := decodeE_strLit_inv hd; rw [hv] at h1; cases h1; rfl
    | byteArrayVal _ => obtain ⟨_, h1, -⟩ := decodeE_byteLit_inv hd; rw [hv] at h1; cases h1; rfl
  | proj _ _ _ => obtain ⟨_, _, h1, -⟩ := decodeE_proj_inv hd; rw [hv] at h1; cases h1; rfl

/-! Decodes at a known view (no `WF`: the decode itself checks that children are smaller). -/

theorem decodeL_succ_view {h a : Handle} {u : Level} (hv : st.viewL? h = some (.succ a))
    (hd : st.decodeL h = some u) : ∃ ua, u = .succ ua ∧ a < h ∧ st.decodeL a = some ua := by
  rw [ConLecheX86.Model.Store.decodeL.eq_def, hv] at hd
  simp only at hd
  split at hd
  · obtain ⟨ua, h1, rfl⟩ := Option.map_eq_some_iff.1 hd
    exact ⟨ua, rfl, ‹_›, h1⟩
  · cases hd

theorem decodeL_two_view {h a b : Handle} {u : Level} {v : NodeL}
    (hk : v = .max a b ∨ v = .imax a b) (hv : st.viewL? h = some v)
    (hd : st.decodeL h = some u) : ∃ ua ub, a < h ∧ b < h ∧ st.decodeL a = some ua ∧
      st.decodeL b = some ub ∧
      ((v = .max a b ∧ u = .max ua ub) ∨ (v = .imax a b ∧ u = .imax ua ub)) := by
  rcases hk with rfl | rfl
  all_goals
    rw [ConLecheX86.Model.Store.decodeL.eq_def, hv] at hd
    simp only at hd
    split at hd
    · split at hd
      · obtain ⟨ua, ub, h1, h2, rfl⟩ := opt2_eq_some.1 hd
        exact ⟨ua, ub, ‹_›, ‹_›, h1, h2, by simp⟩
      · cases hd
    · cases hd

theorem decodeL_param_view {h a : Handle} {u : Level} (hv : st.viewL? h = some (.param a))
    (hd : st.decodeL h = some u) : ∃ na, u = .param na ∧ a < h ∧ st.decodeN a = some na := by
  rw [ConLecheX86.Model.Store.decodeL.eq_def, hv] at hd
  simp only at hd
  obtain ⟨na, h1, rfl⟩ := Option.map_eq_some_iff.1 hd
  obtain ⟨h2, h3⟩ := below_eq_some.1 h1
  exact ⟨na, rfl, h2, h3⟩

/-- The elements of a decoded list of level handles. -/
theorem decodeLList_getElem : ∀ {hs : List Handle} {us : List Level}, st.decodeLList hs = some us →
    ∀ i (hi : i < hs.length) (hi' : i < us.length), st.decodeL hs[i] = some us[i]
  | [], _, _, i, hi, _ => absurd hi (by simp)
  | u :: hs, us, hd, i, hi, hi' => by
    simp only [ConLecheX86.Model.Store.decodeLList] at hd
    obtain ⟨x, y, hx, hy, rfl⟩ := opt2_eq_some.1 hd
    cases i with
    | zero => simpa using hx
    | succ i =>
      simpa using decodeLList_getElem hy i (by simpa using hi) (by simpa using hi')

/-- Term decodes at a known view (no `WF`); a variable's number is read under what is open. -/
theorem decodeE_fvar_view {h ty : Handle} {i : Nat} {e : Expr} (hv : st.viewE? h = some (.fvar i ty))
    (hd : st.decodeE h = some e) : ∃ et, e = .fvar (ConLecheX86.Model.Store.numIn st.ctx h i) et ∧ ty < h ∧ st.decodeE ty = some et := by
  rw [ConLecheX86.Model.Store.decodeE.eq_def, hv] at hd
  simp only at hd
  split at hd
  · obtain ⟨et, h1, rfl⟩ := Option.map_eq_some_iff.1 hd
    exact ⟨et, rfl, ‹_›, h1⟩
  · cases hd

theorem decodeE_sort_view {h u : Handle} {e : Expr} (hv : st.viewE? h = some (.sort u))
    (hd : st.decodeE h = some e) : ∃ l, e = .sort l ∧ u < h ∧ st.decodeL u = some l := by
  rw [ConLecheX86.Model.Store.decodeE.eq_def, hv] at hd
  simp only at hd
  obtain ⟨l, h1, rfl⟩ := Option.map_eq_some_iff.1 hd
  obtain ⟨h2, h3⟩ := below_eq_some.1 h1
  exact ⟨l, rfl, h2, h3⟩

theorem decodeE_const_view {h n us : Handle} {e : Expr} (hv : st.viewE? h = some (.const n us))
    (hd : st.decodeE h = some e) : ∃ nn ls, e = .const nn ls ∧ n < h ∧ us < h ∧
      st.decodeN n = some nn ∧ st.decodeLs us = some ls := by
  rw [ConLecheX86.Model.Store.decodeE.eq_def, hv] at hd
  simp only at hd
  obtain ⟨nn, ls, h1, h2, rfl⟩ := opt2_eq_some.1 hd
  obtain ⟨h3, h4⟩ := below_eq_some.1 h1
  obtain ⟨h5, h6⟩ := below_eq_some.1 h2
  exact ⟨nn, ls, rfl, h3, h5, h4, h6⟩

theorem decodeE_two_view {h a b : Handle} {e : Expr} {v : NodeE}
    (hk : v = .app a b ∨ v = .lam a b ∨ v = .forallE a b) (hv : st.viewE? h = some v)
    (hd : st.decodeE h = some e) : ∃ ea eb, a < h ∧ b < h ∧ st.decodeE a = some ea ∧
      st.decodeE b = some eb ∧
      ((v = .app a b ∧ e = .app ea eb) ∨ (v = .lam a b ∧ e = .lam ea eb) ∨
        (v = .forallE a b ∧ e = .forallE ea eb)) := by
  rcases hk with rfl | rfl | rfl
  all_goals
    rw [ConLecheX86.Model.Store.decodeE.eq_def, hv] at hd
    simp only at hd
    split at hd
    · split at hd
      · obtain ⟨ea, eb, h1, h2, rfl⟩ := opt2_eq_some.1 hd
        exact ⟨ea, eb, ‹_›, ‹_›, h1, h2, by simp⟩
      · cases hd
    · cases hd

end ConLecheX86.Prove.F10.B3
