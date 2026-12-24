import ConLecheX86.F2.Prove.Kept.SideGet
import ConLecheX86.F2.Prove.Kept.PutView
import ConLecheX86.F2.Prove.Kept.KrFarX
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.Kept (SX smallU)

namespace ConLecheX86.F2.Prove.Kept.FarT2

/-- Where the loop stands. -/
def At (X : XImg) (h : Nat) (far : Bool) (p : Nat) : Prop := if far then p = X.stop h else X.Front h p

/-- The rounds left: the places behind `p`; none behind the place that the leaf gave. -/
def left (X : XImg) (far : Bool) (p : Nat) : Nat := if far then 1 else X.n - p + 2

variable {X : XImg} {h p : Nat} {far : Bool}

theorem left_pos : 0 < left X far p := by unfold left; split <;> lia

theorem At.lt (ha : At X h far p) : p < X.n := by
  cases far with
  | true => rw [show p = X.stop h from ha]; exact XImg.stop_lt X h
  | false => exact XImg.Front.lt ha

/-- **The walk ends here.** -/
theorem At.stop (ha : At X h far p) (hs : ¬ X.Other h p) : X.stop h = p := by
  cases far with
  | true => exact (show p = X.stop h from ha).symm
  | false => exact XImg.front_stop ha hs

/-- At the place that the leaf gave no other node stands. -/
theorem At.near (hfree : X.Free) (ha : At X h far p) (ho : X.Other h p) : far = false ∧ X.Front h p := by
  cases far with
  | true =>
    rw [show p = X.stop h from ha] at ho
    exact absurd ho (XImg.stop_dec hfree h)
  | false => exact ⟨rfl, ha⟩

/-- **One place on.** -/
theorem At.next (hfree : X.Free) {c : Nat} (hord : X.ord = some c) (h4 : 4 ≤ X.lg) (ha : At X h far p) (ho : X.Other h p) (hp : (p + 1) % 16 ≠ 0) :
    At X h false (p + 1) ∧ left X false (p + 1) < left X far p := by
  obtain ⟨rfl, hf⟩ := ha.near hfree ho
  have hlt := hf.lt
  exact ⟨XImg.front_next hord h4 hf ho hp, by simp only [left, Bool.false_eq_true, ↓reduceIte]; lia⟩

/-- **The end of the group.** -/
theorem At.behind (hfree : X.Free) {c : Nat} (hord : X.ord = some c) (h4 : 4 ≤ X.lg) (ha : At X h far p) (ho : X.Other h p) (hp : (p + 1) % 16 = 0) :
    X.Behind h ∧ left X true (X.stop h) < left X far p := by
  obtain ⟨rfl, hf⟩ := ha.near hfree ho
  exact ⟨XImg.front_end hord h4 hf ho hp, by simp only [left, Bool.false_eq_true, ↓reduceIte]; lia⟩

/-- One place on in bytes. -/
theorem step8 {r : BitVec 64} (hr : r.toNat = 8 * p) (hp : p < X.n) (hlg : X.lg ≤ 31) : (r + 8#64).toNat = 8 * (p + 1) := by
  have : X.n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hlg
  rw [BitVec.toNat_add, hr, BitVec.toNat_ofNat]
  lia

/-- The text's 12-byte test (`movzbl`, `subl $5`, `cmpl $2`, `jbe`): the jump is not taken exactly when the tag is not 5, 6 or 7. -/
theorem tag_ult (us : List (BitVec 32)) (j : Nat) : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD j 0#32)) - 5#32) = !smallU us j := by
  unfold smallU
  generalize us.getD j 0#32 = u
  have hb : (BitVec.setWidth 32 (BitVec.setWidth 8 u)).toNat = u.toNat % 256 := by simp only [BitVec.toNat_setWidth]; lia
  rw [BitVec.ult, BitVec.toNat_sub, hb]
  have := Nat.mod_lt u.toNat (show 0 < 256 by decide)
  by_cases h1 : 5 ≤ u.toNat % 256 <;> by_cases h2 : u.toNat % 256 ≤ 7 <;> simp [h1, h2] <;> lia

variable [XHost]

/-- **`kr_far_t2m`'s contract**: T2M's address at `S + 1496`, its mask at `S + 1504`. -/
abbrev farT2C : Contract KrFarX.FarArgs := KrFarX.farC 1496#64 1504#64

omit [XHost] in
/-- T2M has what the walk needs. -/
theorem far_ok {T : SideImg} (h : T2OK T) : KrFarX.FarOK (SX T) := ⟨⟨_, h.ord⟩, h.lg_pos, h.lg_le, h.len, fun i hi hz => by rw [SideGet.lo32_key]; exact h.key_pos i hi hz, SP.free h.toSideOK⟩

omit [XHost] in
/-- The cells of the leaf's call. -/
theorem far_cells (S : BitVec 64) (T : SideImg) :
    KrFarX.FarCells 1496#64 1504#64 S (SX T) = (((S + 1504#64) ↦₆₄ BitVec.ofNat 64 ((T.n - 1) * 8)) ∗ ((S + 1496#64) ↦₆₄ T.base) ∗ (T.base ↦₆₄* T.slots)) := rfl

/-- The leaf's fact out of its post. -/
theorem wpS_post {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {A B C F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ (C ∗ F)))) : wpS p Q E s (Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F))) := by
  rintro m ⟨m1, hh, hk⟩
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact h hh.1 m ⟨m1, hh.2, hk⟩

end ConLecheX86.F2.Prove.Kept.FarT2
