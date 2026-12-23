import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.M1.LinkInternAux

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Store

/-- Word 1 of a literal node of a well-formed store: its child lies below the node, so the word is below `2 ^ 33`. -/
theorem lit_bounds {st : Store} (hwf : st.WF2) {h : Handle} {w : Nat} (hv : st.viewE? h = some (.strLit w)) :
    litKid w < h ∧ litKid w < 2 ^ 32 ∧ w < 2 ^ 33 := by
  have hn : st.node? h = some (.e (.strLit w)) := by
    unfold Store.viewE? at hv
    split at hv <;> simp_all
  have hk : litKid w < h := hwf.toWF.kids_lt hn _ (List.mem_singleton.2 rfl)
  obtain ⟨ent, he, -⟩ : ∃ ent, st.nodes[h]? = some ent ∧ ent.node = .e (.strLit w) := by
    unfold Store.node? at hn
    cases he : st.nodes[h]? with
    | none => simp [he] at hn
    | some ent => rw [he] at hn; exact ⟨ent, rfl, by simpa using hn⟩
  have h1 := (hwf.span h ent he).2
  have h2 := hwf.top_le
  have h3 := hwf.cap_le
  have hh : h < 2 ^ 32 := by have := Node.units_pos ent.node; simp only [Handle] at *; omega
  exact ⟨hk, Nat.lt_trans hk hh, hwf.toWF.strLit_lt hv⟩

/-- The high unit of a literal node's word 1 is the kind of the literal. -/
theorem lit_hi {us : List (BitVec 32)} {j w : Nat} (hf : u64At us j = pack w 0) (hw : w < 2 ^ 33) :
    us.getD (j + 1) 0#32 = if w < byteMark then 0#32 else 1#32 := by
  have h1 : (us.getD (j + 1) 0#32).toNat = (u64At us j).toNat / 2 ^ 32 := by
    change (us.getD (j + 1) 0#32).toNat = (us.getD (j + 1) 0#32 ++ us.getD j 0#32).toNat / 2 ^ 32
    have h2 := (us.getD j 0#32).isLt
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt h2, Nat.shiftLeft_eq]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [h1, hf]
  unfold pack
  rw [BitVec.toNat_ofNat]
  split <;> rename_i hm <;> simp only [byteMark] at hm <;> simp only [BitVec.toNat_ofNat] <;> omega

/-- The low unit of a literal node's word 1 is the handle of the STRING node. -/
theorem lit_lo {us : List (BitVec 32)} {j w : Nat} (hf : u64At us j = pack w 0) :
    us.getD j 0#32 = BitVec.ofNat 32 (litKid w) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (u64At us j).toNat % 2 ^ 32 = (us.getD j 0#32).toNat := u64At_low us j
  rw [← h1, hf]
  unfold pack
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  by_cases hm : w < byteMark
  · rw [litKid, ite_eq_left hm]; omega
  · rw [litKid, ite_eq_right hm]; simp only [byteMark] at hm ⊢; omega

end ConLecheX86.F2.Store
