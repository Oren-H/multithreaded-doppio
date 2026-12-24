import ConLecheX86.Prove.Kept.Front
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.Prove.Kept.XImg

variable {X : XImg} {h p : Nat}

/-- **The loop stands at `p`.** -/
def At (X : XImg) (h p : Nat) : Prop := Front X h p ∨ p = X.stop h

/-- How many looks are left at most. -/
def left (X : XImg) (h p : Nat) : Nat := if p = X.stop h then 0 else 17 - p % 16

theorem at_home (X : XImg) (h : Nat) : At X h (X.place h 0) := Or.inl (front_home X h)

theorem at_far (X : XImg) (h : Nat) : At X h (X.stop h) := Or.inr rfl

theorem At.front (hfree : Free X) (ha : At X h p) (ho : Other X h p) : Front X h p := ha.resolve_right fun e => stop_dec hfree h (e ▸ ho)

theorem at_next (hfree : Free X) {c : Nat} (hord : X.ord = some c) (h4 : 4 ≤ X.lg) (ha : At X h p) (ho : Other X h p) (hp : (p + 1) % 16 ≠ 0) : At X h (p + 1) :=
  Or.inl (front_next hord h4 (ha.front hfree ho) ho hp)

theorem at_end (hfree : Free X) {c : Nat} (hord : X.ord = some c) (h4 : 4 ≤ X.lg) (ha : At X h p) (ho : Other X h p) (hp : (p + 1) % 16 = 0) : Behind X h :=
  front_end hord h4 (ha.front hfree ho) ho hp

theorem at_stop (ha : At X h p) (hs : ¬ Other X h p) : X.stop h = p := ha.elim (fun hf => front_stop hf hs) Eq.symm

theorem At.lt (ha : At X h p) : p < X.n := ha.elim Front.lt fun e => e ▸ stop_lt X h

theorem left_pos (hfree : Free X) (ho : Other X h p) : 2 ≤ left X h p := by
  unfold left
  split
  · rename_i e; exact absurd (e ▸ ho) (stop_dec hfree h)
  · lia

theorem left_next (hfree : Free X) (ho : Other X h p) (hp : (p + 1) % 16 ≠ 0) : left X h (p + 1) < left X h p := by
  have h1 := left_pos hfree ho
  have h2 : left X h p = 17 - p % 16 := by
    unfold left at h1 ⊢
    split
    · rename_i e; exact absurd (e ▸ ho) (stop_dec hfree h)
    · rfl
  rw [h2]
  unfold left
  split <;> lia

theorem left_far (hfree : Free X) (ho : Other X h p) : left X h (X.stop h) < left X h p := by
  have h1 := left_pos hfree ho
  have h2 : left X h (X.stop h) = 0 := by unfold left; exact dif_pos rfl
  lia

theorem left_le (X : XImg) (h p : Nat) : left X h p ≤ 17 := by unfold left; split <;> lia

/-- The byte offset of the next place. -/
theorem next_bytes {r : BitVec 64} (hr : r.toNat = 8 * p) (hp : p < 2 ^ 31) : (r + 8#64).toNat = 8 * (p + 1) := by
  rw [BitVec.toNat_add, hr, BitVec.toNat_ofNat]; lia

/-- **A step's look**: the walk has found nothing: the place is empty. -/
theorem find_empty (hfree : Free X) (ha : At X h p) (hz : X.slot p = 0#64) : X.find h = none := by
  have e := at_stop ha (not_other.2 (Or.inl hz))
  rw [find_stop hfree, e]; exact ite_eq_left hz

/-- **A step's look**: the walk has found the node. -/
theorem find_here (hfree : Free X) (ha : At X h p) (hnz : X.slot p ≠ 0#64) (hl : lo32 (X.slot p) = h) : X.find h = some p := by
  have e := at_stop ha (not_other.2 (Or.inr hl))
  rw [find_stop hfree, e]; exact ite_eq_right hnz

end ConLecheX86.Prove.Kept.XImg
