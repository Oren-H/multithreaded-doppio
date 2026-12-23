import ConLecheX86.Prove.Lvl.LvlC
import ConLecheX86.M1.LinkIntern
import ConLecheX86.M1.LinkBase
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.Prove.View.RBitsIntern

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link

namespace ConLecheX86.Prove.Lvl.LvlC

/-! ## Helpers -/

/-- A level node of a grown store is one. -/
theorem IsL.ext {st st' : Store} (hx : st.Ext st') {h : Nat} (hl : IsL st h) : IsL st' h := by
  obtain ⟨v, hv⟩ := hl
  exact ⟨v, hx.viewL? hv⟩

/-- A level node has an entry of a level node. -/
theorem IsL.entry {st : Store} {h : Nat} (hl : IsL st h) :
    ∃ ent : Entry, st.nodes[h]? = some ent ∧ ∃ v, ent.node = .l v := by
  obtain ⟨v, hv⟩ := hl
  unfold Store.viewL? Store.node? at hv
  cases he : st.nodes[h]? with
  | none => simp [he] at hv
  | some ent =>
    refine ⟨ent, rfl, ?_⟩
    simp only [he, Option.map_some] at hv
    cases hn : ent.node with
    | l w => exact ⟨w, rfl⟩
    | _ => simp [hn] at hv

/-- A level node lies below the top with its three words. -/
theorem IsL.span {st : Store} (hwf : st.WF) {h : Nat} (hl : IsL st h) : 1 ≤ h ∧ h + 3 ≤ st.top := by
  obtain ⟨ent, he, v, hv⟩ := hl.entry
  have := hwf.span h ent he
  rw [hv] at this
  exact this

/-- A handle that decodes as a level is a level node. -/
theorem isL_of_decodeL {st : Store} {h : Nat} {l : Level} (hd : st.decodeL h = some l) : IsL st h := by
  have hi := decodeL_inv hd
  cases l with
  | zero => exact ⟨_, hi⟩
  | succ _ => obtain ⟨a, hv, -⟩ := hi; exact ⟨_, hv⟩
  | max _ _ => obtain ⟨a, b, hv, -⟩ := hi; exact ⟨_, hv⟩
  | imax _ _ => obtain ⟨a, b, hv, -⟩ := hi; exact ⟨_, hv⟩
  | param _ => obtain ⟨a, hv, -⟩ := hi; exact ⟨_, hv⟩

/-! ## `LGrow` -/

/-! ## The model's intern -/

/-! ## `LPost` -/

theorem cacheWords_lt' : ∀ (v : Node) (w : Nat), w ∈ ConLecheX86.Prove.F7.cacheWords v → w < v.words
  | .e (.bvar _), w, hw => by have h : w ∈ [2] := hw; show w < 3; simp at h; omega
  | .e (.fvar _ _), w, hw => by have h : w ∈ [2] := hw; show w < 3; simp at h; omega
  | .e (.sort _), w, hw => by have h : w ∈ [2] := hw; show w < 3; simp at h; omega
  | .e (.const _ _), w, hw => by have h : w ∈ [2, 3] := hw; show w < 4; simp at h; omega
  | .e (.app _ _), w, hw => by have h : w ∈ [2] := hw; show w < 3; simp at h; omega
  | .e (.lam _ _), w, hw => by have h : w ∈ [2] := hw; show w < 3; simp at h; omega
  | .e (.forallE _ _), w, hw => by have h : w ∈ [2] := hw; show w < 3; simp at h; omega
  | .e (.letE _ _ _), w, hw => by have h : w ∈ [2] := hw; show w < 4; simp at h; omega
  | .e (.natLit v), w, hw => by
    have h : w ∈ [2] := hw
    show w < (if v < 2 ^ 64 then 3 else 5 + limbs v)
    simp at h; split <;> omega
  | .e (.strLit _), w, hw => by have h : w ∈ [2] := hw; show w < 3; simp at h; omega
  | .e (.proj _ _ _), w, hw => by have h : w ∈ [2] := hw; show w < 4; simp at h; omega
  | .l .zero, w, hw => by have h : w ∈ [2] := hw; show w < 3; simp at h; omega
  | .l (.succ _), w, hw => by have h : w ∈ [2] := hw; show w < 3; simp at h; omega
  | .l (.max _ _), w, hw => by have h : w ∈ [2] := hw; show w < 3; simp at h; omega
  | .l (.imax _ _), w, hw => by have h : w ∈ [2] := hw; show w < 3; simp at h; omega
  | .l (.param _), w, hw => by have h : w ∈ [2] := hw; show w < 3; simp at h; omega
  | .ls _, w, hw => by have h : w ∈ ([] : List Nat) := hw; simp at h
  | .n .anonymous, w, hw => by have h : w ∈ [2] := hw; show w < 3; simp at h; omega
  | .n (.str _ _), w, hw => by have h : w ∈ [2] := hw; show w < 3; simp at h; omega
  | .n (.num _ _), w, hw => by have h : w ∈ [2] := hw; show w < 4; simp at h; omega
  | .s _, w, hw => by have h : w ∈ ([] : List Nat) := hw; simp at h

/-! ## The memo write -/

theorem memo_put_self {t : Memo Handle Handle} {k v : Handle} : (t.put k v).get? k = some v := by
  simp only [Memo.put, Memo.get?, Std.HashMap.getElem?_insert, beq_self_eq_true, ↓reduceIte]

theorem memo_put_ne {t : Memo Handle Handle} {k k' v : Handle} (h : k ≠ k') : (t.put k v).get? k' = t.get? k' := by
  simp only [Memo.put, Memo.get?, Std.HashMap.getElem?_insert]
  have : (k == k') = false := by simp [h]
  simp only [this, Bool.false_eq_true, ↓reduceIte]

end ConLecheX86.Prove.Lvl.LvlC
