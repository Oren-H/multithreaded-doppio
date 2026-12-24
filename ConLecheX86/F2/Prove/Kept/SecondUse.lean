import ConLecheX86.F2.Prove.Kept.SecondX
import ConLecheX86.Prove.Kept.View
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Prove.Kept
open ConLecheX86.Model.FormSets (Sets look at' setOf)

namespace ConLecheX86.F2.Prove.Kept.SecondX

theorem held_intro {S b : BitVec 64} {m : Sets} {i : X2Img} (h : X2Rel i m) (hb : i.base = b) : X2Cells S i ⊢ X2Held S b m := by
  unfold X2Held
  exact entails_trans (pure_intro (φ := X2Rel i m ∧ i.base = b) ⟨h, hb⟩) (Entails.sepExists_intro (P := fun t : X2Img => ⌜X2Rel t m ∧ t.base = b⌝ ∗ X2Cells S t) i)

theorem heldIs_intro {S b : BitVec 64} {off : Bool} {m : Sets} {i : X2Img} (h : X2Is off i m) (hb : i.base = b) : X2Cells S i ⊢ X2HeldIs S b off m := by
  unfold X2HeldIs
  exact entails_trans (pure_intro (φ := X2Is off i m ∧ i.base = b) ⟨h, hb⟩) (Entails.sepExists_intro (P := fun t : X2Img => ⌜X2Is off t m ∧ t.base = b⌝ ∗ X2Cells S t) i)

theorem heldIs_false (S b : BitVec 64) (m : Sets) : X2HeldIs S b false m = X2Held S b m := rfl

def x2Entry (b : BitVec 64) : X2Img := ⟨b, List.replicate (2 ^ x2Lg) 0#64, 1, 0#32⟩

theorem held_entry {S b : BitVec 64} (hb : b.toNat + x2Bytes < 2 ^ 64) : X2Cells S (x2Entry b) ⊢ X2Held S b ∅ :=
  held_intro (X2Rel.empty hb) rfl

theorem X2Rel.off {i : X2Img} {m : Sets} (h : X2Rel i m) (h0 : i.on = 0#32) (n : Nat) : look m n = none := by
  have he : m.isEmpty = true := by
    cases hc : m.isEmpty with
    | true => rfl
    | false => have h1 := h.on; rw [hc, h0] at h1; exact absurd h1 (by decide)
  unfold look at'
  rw [Std.HashMap.getElem?_of_isEmpty he]; rfl

theorem X2Is.awake {off : Bool} {i : X2Img} {m : Sets} (h : X2Is off i m) (h1 : i.on ≠ 0#32) : off = false ∧ X2Rel i m := by
  cases off with
  | false => exact ⟨rfl, h⟩
  | true => exact absurd h.2.1 h1

theorem X2Is.off {off : Bool} {i : X2Img} {m : Sets} (h : X2Is off i m) (h0 : i.on = 0#32) (n : Nat) : look m n = none := by
  cases off with
  | false => exact X2Rel.off h h0 n
  | true => rw [h.2.2.1]; exact ConLecheX86.Model.FormSets.look_empty n

theorem X2Is.core {off : Bool} {i : X2Img} {m : Sets} (h : X2Is off i m) : ∃ m', X2Core i m' ∧ (off = false → m' = m) := by
  cases off with
  | false => exact ⟨m, X2Rel.toX2Core h, fun _ => rfl⟩
  | true => obtain ⟨m', hm⟩ := h.2.2.2; exact ⟨m', hm, fun h => nomatch h⟩

def X1Cells (S : BitVec 64) (t : XImg) : SepProp :=
  ((S + 552#64) ↦₆₄ BitVec.ofNat 64 t.top) ∗ ((S + 560#64) ↦₆₄ BitVec.ofNat 64 ((t.n - 1) * 8)) ∗
    ((S + 568#64) ↦₆₄ t.mark) ∗ ((S + 576#64) ↦₆₄ BitVec.ofNat 64 t.count) ∗
    ((S + 584#64) ↦₆₄ BitVec.ofNat 64 t.limit) ∗ ((S + 880#64) ↦₆₄ t.mbase) ∗ ((S + 888#64) ↦₆₄ t.rbase) ∗
    ((S + 2152#64) ↦₆₄ BitVec.ofNat 64 t.rlim) ∗ (t.mbase ↦₆₄* t.slots) ∗ (t.rbase ↦₆₄* t.recs)

theorem xCells_two (S : BitVec 64) (t : XImg) : XCells S t = (X1Cells S t ∗ X2HeldIs S t.base2 t.off2 t.m2) := by
  unfold XCells X1Cells
  ac_rfl

variable [XHost]

/-- A load that the proof states itself: the stepper finds it among the hypotheses. -/
theorem wpS_rd {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type}
    (hr : X86WP.MemRd (Satisfies P) a w v) (k : X86WP.MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hr

theorem wpS_heldIs {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {S b : BitVec 64} {off : Bool} {m : Sets} {A : SepProp}
    (h : ∀ i : X2Img, X2Is off i m → i.base = b → wpS p Q E s (Satisfies (X2Cells S i ∗ A))) : wpS p Q E s (Satisfies (X2HeldIs S b off m ∗ A)) := by
  intro mm ⟨hh, hp, hk⟩
  unfold X2HeldIs at hp
  rw [sepExists_sepConj] at hp
  obtain ⟨i, hp⟩ := hp
  replace hp : ((⌜X2Is off i m ∧ i.base = b⌝ ∗ X2Cells S i) ∗ A).holds hh := hp
  rw [sepConj_assoc, pure_sepConj] at hp
  exact h i hp.1.1 hp.1.2 mm ⟨hh, hp.2, hk⟩

end ConLecheX86.F2.Prove.Kept.SecondX
