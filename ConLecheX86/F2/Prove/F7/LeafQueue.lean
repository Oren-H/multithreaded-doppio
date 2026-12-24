import ConLecheX86.Prove.F7.LeafModel
import ConLecheX86.Prove.Walk.Memo
import X86WP.Heap.Store
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.Walk

namespace ConLecheX86.F2.Prove.F7.IotaB.Leaf
open ConLecheX86.Prove.F7.IotaB.Leaf (leafKind)

def QArea (S wb : BitVec 64) (ws : List (BitVec 64)) : SepProp := ((S + 928#64) ↦₆₄ wb) ∗ (wb ↦₆₄* ws)

def qS (i : Nat) : Nat := kslot leafKind i

theorem qS_eq (i : Nat) : qS i = 786432 + i := by unfold qS kslot leafKind kSlots; lia

def qKey (ws : List (BitVec 64)) (i : Nat) : BitVec 64 := wKey ws (qS i)

def qPut (ws : List (BitVec 64)) (i : Nat) (v : BitVec 64) : List (BitVec 64) := ws.set (2 * qS i) v

theorem length_qPut (ws : List (BitVec 64)) (i : Nat) (v : BitVec 64) : (qPut ws i v).length = ws.length := List.length_set

theorem qKey_put {ws : List (BitVec 64)} (hl : ws.length = aWords) {i : Nat} (hi : i < 17) (v : BitVec 64) (j : Nat) : qKey (qPut ws i v) j = if j = i then v else qKey ws j := by
  unfold qKey qPut wKey
  by_cases h : j = i
  · subst h; rw [ite_eq_left rfl]; exact getD_set_same _ _ _ (by rw [hl, qS_eq]; simp only [aWords, kWords]; lia)
  · rw [ite_eq_right h]; exact getD_set_ne _ _ _ (by rw [qS_eq, qS_eq]; lia)

structure QKept (ws ws' : List (BitVec 64)) : Prop where
  len : ws'.length = ws.length
  gen : ∀ j, wGen ws' j = wGen ws j
  key : ∀ j, (j < 786432 ∨ 786449 ≤ j) → wKey ws' j = wKey ws j
  res : ∀ j, wRes ws' j = wRes ws j

theorem QKept.refl (ws : List (BitVec 64)) : QKept ws ws := ⟨rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem QKept.trans {a b c : List (BitVec 64)} (h1 : QKept a b) (h2 : QKept b c) : QKept a c :=
  ⟨h2.len.trans h1.len, fun j => (h2.gen j).trans (h1.gen j), fun j hj => (h2.key j hj).trans (h1.key j hj), fun j => (h2.res j).trans (h1.res j)⟩

theorem QKept.put (ws : List (BitVec 64)) {i : Nat} (hi : i < 17) (v : BitVec 64) : QKept ws (qPut ws i v) := by
  refine ⟨length_qPut _ _ _, fun j => ?_, fun j hj => ?_, fun j => ?_⟩
  · unfold wGen qPut; rw [getD_set_ne _ _ _ (by lia)]
  · unfold wKey qPut; rw [getD_set_ne _ _ _ (by rw [qS_eq]; lia)]
  · unfold wRes qPut; rw [getD_set_ne _ _ _ (by lia)]

theorem QKept.stamps {ws ws' : List (BitVec 64)} (h : QKept ws ws') {gen : BitVec 32} (hs : StampsLe gen ws) : StampsLe gen ws' := fun j hj => by rw [h.gen]; exact hs j hj

def Queue (ws : List (BitVec 64)) (D : Nat → Prop) : Prop :=
  ∃ n, n ≤ 16 ∧ qKey ws n = 0#64 ∧ ∀ i, i < n → ∃ e, qKey ws i = BitVec.ofNat 64 e ∧ e < 2 ^ 32 ∧ D e

def QHas (ws : List (BitVec 64)) (n : Nat) (D : Nat → Prop) : Prop := ∀ i, i < n → ∃ e, qKey ws i = BitVec.ofNat 64 e ∧ e < 2 ^ 32 ∧ D e

theorem QHas.zero (ws : List (BitVec 64)) (D : Nat → Prop) : QHas ws 0 D := fun _ h => absurd h (Nat.not_lt_zero _)

theorem QHas.push {ws : List (BitVec 64)} {n : Nat} {D : Nat → Prop} (h : QHas ws n D) (hl : ws.length = aWords) (hn : n < 16) {e : Nat} (he : e < 2 ^ 32) (hD : D e) :
    QHas (qPut ws n (BitVec.ofNat 64 e)) (n + 1) D := by
  intro i hi
  rw [qKey_put hl (by lia)]
  by_cases hin : i = n
  · subst hin; rw [ite_eq_left rfl]; exact ⟨e, rfl, he, hD⟩
  · rw [ite_eq_right hin]; exact h i (by lia)

theorem QHas.close {ws : List (BitVec 64)} {n : Nat} {D : Nat → Prop} (h : QHas ws n D) (hl : ws.length = aWords) (hn : n ≤ 16) : Queue (qPut ws n 0#64) D := by
  refine ⟨n, hn, by rw [qKey_put hl (by lia), ite_eq_left rfl], fun i hi => ?_⟩
  rw [qKey_put hl (by lia), ite_eq_right (by lia)]; exact h i hi

theorem Queue.mono {ws : List (BitVec 64)} {D D' : Nat → Prop} (h : Queue ws D) (hD : ∀ e, D e → D' e) : Queue ws D' := by
  obtain ⟨n, h1, h2, h3⟩ := h
  exact ⟨n, h1, h2, fun i hi => let ⟨e, a, b, c⟩ := h3 i hi; ⟨e, a, b, hD e c⟩⟩

theorem q_addr (a : BitVec 64) (i : Nat) : a + BitVec.ofNat 64 (16 * i) + 12582912#64 = a + BitVec.ofNat 64 (8 * (2 * qS i)) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, qS_eq, show 16 * i + 12582912 = 8 * (2 * (786432 + i)) by lia]

theorem q_ok [XHost] {a : BitVec 64} (hw : WrOK a (8 * aWords)) {i : Nat} (hi : i < 17) : WrOK (a + BitVec.ofNat 64 (16 * i) + 12582912#64) 8 := by
  rw [q_addr]; exact hw.sub (8 * (2 * qS i)) 8 (by rw [qS_eq]; simp only [aWords, kWords]; lia)

theorem qrd {P F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} (hP : P ⊢ (a ↦₆₄* ws) ∗ F) (hl : ws.length = aWords) {i : Nat} (hi : i < 17) :
    MemRd (Satisfies P) (a + BitVec.ofNat 64 (16 * i) + 12582912#64) .W64 (qKey ws i) := by
  have h := MemRd.of_words64_word (o := 0) (w := .W64) (j := 2 * qS i) hP (by decide) (by rw [hl, qS_eq]; simp only [aWords, kWords]; lia)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  rw [q_addr]; simpa [qKey, wKey] using h

theorem qrd32 {P F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} (hP : P ⊢ (a ↦₆₄* ws) ∗ F) (hl : ws.length = aWords) {i : Nat} (hi : i < 17) :
    MemRd (Satisfies P) (a + BitVec.ofNat 64 (16 * i) + 12582912#64) .W32 (BitVec.setWidth 32 (qKey ws i)) := by
  have h := MemRd.of_words64_word (o := 0) (w := .W32) (j := 2 * qS i) hP (by decide) (by rw [hl, qS_eq]; simp only [aWords, kWords]; lia)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  rw [q_addr]; simpa [qKey, wKey] using h

theorem qwr {P F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} (hP : P ⊢ (a ↦₆₄* ws) ∗ F) (hl : ws.length = aWords) {i : Nat} (hi : i < 17) (v : BitVec 64) :
    MemWr (Satisfies P) (a + BitVec.ofNat 64 (16 * i) + 12582912#64) .W64 v (Satisfies ((a ↦₆₄* qPut ws i v) ∗ F)) := by
  have h := MemWr.of_words64_word64 (j := 2 * qS i) (v := v) hP (by rw [hl, qS_eq]; simp only [aWords, kWords]; lia)
  rw [q_addr]; exact h

end ConLecheX86.F2.Prove.F7.IotaB.Leaf
