import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.GenView2

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

namespace ConLecheX86.F2.Prove.F10.BiInit

/-- `BiInit.intern_lt32_pf` at `intern2`. -/
theorem intern_lt32_pf {st st' : Store} {v : Node} {h : Handle} (hi : st.intern2 v = some (h, st'))
    (hwf' : st'.WF) : h < 2 ^ 32 := by
  rcases intern2_cases hi with ⟨hidx, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
  · exact (ConLecheX86.Prove.Store.handle_bounds hwf' ((hwf'.index v h).mp hidx)).2
  · exact (ConLecheX86.Prove.Store.handle_bounds hwf' (addNode2_node_place st v)).2

/-- `BiInit.intern_lt32_pf` at `internC2` (the image at the present base; `padTop2` keeps the index). -/
theorem intern_lt32_pfC2 {st st' : Store} {v : Node} {h : Handle} (hi : st.internC2 v = some (h, st'))
    (hwf' : st'.WF) : h < 2 ^ 32 := by
  rcases internC2_cases hi with ⟨hidx, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, rfl, rfl⟩
  · exact (ConLecheX86.Prove.Store.handle_bounds hwf' ((hwf'.index v h).mp hidx)).2
  · exact (ConLecheX86.Prove.Store.handle_bounds hwf' ((hwf'.index v h).mp hidx)).2
  · exact (ConLecheX86.Prove.Store.handle_bounds hwf' (addNode2_node_place st v)).2

/-- `BiInit.declword_of_w2_pf` at the unit list: unit `h + 4` of a live name node
is 0 (`NameW2`), so the declaration word reads "not installed", as `declOf` says (all 0). -/
theorem declword_of_w2_pf {st : Store} {us : List (BitVec 32)} {fl : List (Handle × Nat)}
    (hw2 : ConLecheX86.F2.Prove.F10.BiInit.NameW2 st us (ConLecheX86.Model.Builtin.flagT fl))
    (hd : ∀ h, st.declOf h = 0) (_hfl : ∀ p ∈ fl, p.2 < 256) : ConLecheX86.Prove.Store.DeclWordOK2 st us := by
  intro h hn
  rw [ConLecheX86.Prove.Store.u64At_low, (hw2 h hn).1]
  simp [hd h]

/-- `BiInit.bi_fieldsOK_range` at the unit list: `FieldsOK2` reads no unit at or below `h` (the header unit `h` is
`HdrOK`'s) and none at or past `h + v.units`. -/
theorem bi_fieldsOK_range {us us' : List (BitVec 32)} {h : Nat} {v : Node}
    (H : ∀ m, h < m → m < h + v.units → us'.getD m 0 = us.getD m 0)
    (hf : ConLecheX86.Prove.Store.FieldsOK2 us h v) : ConLecheX86.Prove.Store.FieldsOK2 us' h v := by
  have U : ∀ j, h < j → j + 2 ≤ h + v.units → ConLecheX86.Prove.Store.u64At us' j = ConLecheX86.Prove.Store.u64At us j :=
    fun j h1 hj => by
      unfold ConLecheX86.Prove.Store.u64At; rw [H j h1 (by omega), H (j + 1) (by omega) (by omega)]
  rcases v with ((i|⟨i, ty⟩|u|⟨n, ls⟩|⟨f, a⟩|⟨t, b⟩|⟨t, b⟩|⟨t, x, b⟩|x|x|⟨sn, i, e⟩)|
    (_|u|⟨u, w⟩|⟨u, w⟩|n)|hs|(_|⟨p, x⟩|⟨p, k⟩)|x|x)
  all_goals simp only [ConLecheX86.Prove.Store.FieldsOK2] at hf ⊢
  all_goals simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false, ite_true] at H U
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [H _ (by omega) (by omega), H _ (by omega) (by omega)]; exact hf
  · rw [H _ (by omega) (by omega), H _ (by omega) (by omega)]; exact hf
  · rw [H _ (by omega) (by omega), H _ (by omega) (by omega)]; exact hf
  · rw [U (h + 2) (by omega) (by omega), U (h + 6) (by omega) (by omega)]; exact hf
  · intro hx
    have hx' : x < 2 ^ 64 := hx
    simp only [hx', ite_true] at U
    rw [U _ (by omega) (by omega)]; exact hf hx
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [U (h + 2) (by omega) (by omega), U (h + 6) (by omega) (by omega)]; exact hf
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [U _ (by omega) (by omega)]; exact hf
  · refine ⟨by rw [U _ (by omega) (by omega)]; exact hf.1, fun i hi => ?_⟩
    rw [H (h + 4 + i) (by omega) (by omega)]
    exact hf.2 i hi
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [U (h + 2) (by omega) (by omega), U (h + 6) (by omega) (by omega)]; exact hf
  · refine ⟨by rw [U _ (by omega) (by omega)]; exact hf.1, fun j hj => ?_⟩
    rw [U (h + 4 + 2 * j) (by omega) (by omega)]
    exact hf.2 j hj
  · refine ⟨by rw [U _ (by omega) (by omega)]; exact hf.1, fun j hj => ?_⟩
    rw [U (h + 4 + 2 * j) (by omega) (by omega)]
    exact hf.2 j hj

theorem bi_fieldsN_set2 {us : List (BitVec 32)} {h j : Nat} {nv : NodeN} (w : BitVec 32) (hj : j = h + 4 ∨ j = h + 5)
    (hf : ConLecheX86.Prove.Store.FieldsOK2 us h (.n nv)) :
    ConLecheX86.Prove.Store.FieldsOK2 (us.set j w) h (.n nv) := by
  have G : ∀ m, m ≠ j → (us.set j w).getD m 0 = us.getD m 0 := fun m hm =>
    ConLecheX86.Prove.Store.getD_set_ne2 (Ne.symm hm)
  rcases nv with _ | ⟨p, x⟩ | ⟨p, k⟩
  · trivial
  · simp only [ConLecheX86.Prove.Store.FieldsOK2, ConLecheX86.Prove.Store.u64At] at hf ⊢
    rw [G (h + 2) (by omega), G (h + 2 + 1) (by omega)]; exact hf
  · simp only [ConLecheX86.Prove.Store.FieldsOK2, ConLecheX86.Prove.Store.u64At] at hf ⊢
    rw [G (h + 2) (by omega), G (h + 2 + 1) (by omega), G (h + 6) (by omega), G (h + 6 + 1) (by omega)]; exact hf

end ConLecheX86.F2.Prove.F10.BiInit
