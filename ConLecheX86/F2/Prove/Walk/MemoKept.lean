import ConLecheX86.Prove.Walk.Memo

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk
open ConLecheX86.Prove.Walk

/-- **The slots of kind `k` that carry a stamp in `ws'`** carry the same stamp, key and result in `ws`. -/
def KeptBut (k : Nat) (ws ws' : List (BitVec 64)) : Prop :=
  ∀ i, i < kSlots → wGen ws' (kslot k i) ≠ 0#32 →
    wGen ws (kslot k i) = wGen ws' (kslot k i) ∧ wKey ws' (kslot k i) = wKey ws (kslot k i) ∧
      wRes ws' (kslot k i) = wRes ws (kslot k i)

theorem KeptBut.refl (k : Nat) (ws : List (BitVec 64)) : KeptBut k ws ws := fun _ _ _ => ⟨rfl, rfl, rfl⟩

theorem KeptBut.trans {k : Nat} {w0 w1 w2 : List (BitVec 64)} (h1 : KeptBut k w0 w1) (h2 : KeptBut k w1 w2) :
    KeptBut k w0 w2 := by
  intro i hi hg
  obtain ⟨a1, a2, a3⟩ := h2 i hi hg
  obtain ⟨b1, b2, b3⟩ := h1 i hi (by rw [a1]; exact hg)
  exact ⟨b1.trans a1, a2.trans b2, a3.trans b3⟩

/-- A put into another kind. -/
theorem KeptBut.put_ne {k k' : Nat} {ws ws' : List (BitVec 64)} (hl : KeptBut k ws ws') (hk : k ≠ k') {i' : Nat}
    (hi' : i' < kSlots) (key : BitVec 64) (g res : BitVec 32) :
    KeptBut k ws (wPut ws' (kslot k' i') key g res) := by
  intro i hi hg
  have hne := kslot_ne hk hi hi'
  rw [wGen_wPut_ne _ _ _ _ hne] at hg ⊢
  rw [wKey_wPut_ne _ _ _ _ hne, wRes_wPut_ne _ _ _ _ hne]
  exact hl i hi hg

/-- After a wrap no slot carries a stamp. -/
theorem KeptBut.wrap {k : Nat} (hk : k < 16) {ws : List (BitVec 64)} (hlen : ws.length = aWords) :
    KeptBut k ws (clearStamps ws) := by
  intro i hi hg
  exact absurd (wGen_clearStamps ws (by rw [hlen]; unfold kslot aWords kWords kSlots at *; omega)) hg

/-- **A walk's memo at a stamp of its own survives the call**: the slots of kind `k` with the stamp `g`, for a predicate
that only gets weaker (a larger store). -/
theorem MemoOK.keptBut {P P' : BitVec 64 → BitVec 32 → Prop} {k : Nat} {g : BitVec 32} {ws ws' : List (BitVec 64)}
    (hm : MemoOK P k g ws) (hl : KeptBut k ws ws') (hg0 : g ≠ 0#32) (hPP : ∀ key res, P key res → P' key res) :
    MemoOK P' k g ws' := by
  intro i hi hg
  obtain ⟨h1, h2, h3⟩ := hl i hi (by rw [hg]; exact hg0)
  rw [h2, h3]
  exact hPP _ _ (hm i hi (h1.trans hg))

/-- **`LiveFrom` and `KeptBut` together.** -/
structure LiveKept (k : Nat) (gen : BitVec 32) (ws : List (BitVec 64)) (gen' : BitVec 32) (ws' : List (BitVec 64)) :
    Prop where
  live : LiveFrom k gen ws gen' ws'
  kept : KeptBut k ws ws'

theorem LiveKept.refl (k : Nat) (gen : BitVec 32) (ws : List (BitVec 64)) : LiveKept k gen ws gen ws :=
  ⟨LiveFrom.refl k gen ws, KeptBut.refl k ws⟩

theorem LiveKept.trans {k : Nat} {g0 g1 g2 : BitVec 32} {w0 w1 w2 : List (BitVec 64)}
    (h1 : LiveKept k g0 w0 g1 w1) (h2 : LiveKept k g1 w1 g2 w2) : LiveKept k g0 w0 g2 w2 :=
  ⟨h1.live.trans h2.live, h1.kept.trans h2.kept⟩

theorem LiveKept.put_ne {k k' : Nat} {gen gen' : BitVec 32} {ws ws' : List (BitVec 64)}
    (hl : LiveKept k gen ws gen' ws') (hk : k ≠ k') {i' : Nat} (hi' : i' < kSlots) (key : BitVec 64)
    (g res : BitVec 32) : LiveKept k gen ws gen' (wPut ws' (kslot k' i') key g res) :=
  ⟨hl.live.put_ne hk hi' key g res, hl.kept.put_ne hk hi' key g res⟩

theorem LiveKept.bump {k : Nat} (hk : k < 16) {g : BitVec 32} {ws : List (BitVec 64)} (hs : StampsLe g ws)
    (hnc : g.toNat + 1 < 2 ^ 32) : LiveKept k g ws (g + 1#32) ws :=
  ⟨LiveFrom.bump hk hs hnc, KeptBut.refl k ws⟩

theorem LiveKept.wrap {k : Nat} (hk : k < 16) {g : BitVec 32} {ws : List (BitVec 64)} (hlen : ws.length = aWords) :
    LiveKept k g ws 1#32 (clearStamps ws) :=
  ⟨LiveFrom.wrap hk hlen, KeptBut.wrap hk hlen⟩

end ConLecheX86.F2.Prove.Walk
