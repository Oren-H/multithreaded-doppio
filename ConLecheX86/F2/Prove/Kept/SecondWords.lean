import ConLecheX86.F2.Prove.Kept.RulePutC
import ConLecheX86.F2.Prove.Kept.SecondImg

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model.FormSets (Sets)

namespace ConLecheX86.F2.Prove.Kept.SecondX

def X2More (S : BitVec 64) (t : X2Img) : SepProp := ((S + 3880#64) ↦₆₄ t.base) ∗ (t.base ↦₆₄* t.ws)

def X2Img.words (t : X2Img) : BitVec 32 × BitVec 32 := (BitVec.ofNat 32 t.top, t.on)

theorem x2_words (S : BitVec 64) (t : X2Img) : X2Cells S t = (XwCells S t.words ∗ X2More S t) := by
  unfold X2Cells XwCells X2More X2Img.words
  ac_rfl

theorem held_words (S b : BitVec 64) (off : Bool) (m : Sets) :
    X2HeldIs S b off m = ∃∗ t : X2Img, ⌜X2Is off t m ∧ t.base = b⌝ ∗ (XwCells S t.words ∗ X2More S t) := by
  unfold X2HeldIs
  simp only [x2_words]

theorem X2Is.places {off : Bool} {t : X2Img} {m : Sets} (h : X2Is off t m) : ∃ m', X2Core t m' := by
  unfold X2Is at h
  split at h
  · exact h.2.2.2
  · exact ⟨m, h.toX2Core⟩

theorem isAsleep {t : X2Img} {m' : Sets} (hc : X2Core t m') : X2Is true { t with top := x2Top, on := 0#32 } ∅ := by
  show _ ∧ _ ∧ _ ∧ _
  exact ⟨rfl, rfl, rfl, m', ⟨hc.len, hc.wrap, hc.key, hc.says⟩⟩

end ConLecheX86.F2.Prove.Kept.SecondX
