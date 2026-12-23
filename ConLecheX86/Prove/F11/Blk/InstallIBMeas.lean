import ConLecheX86.Prove.F11.Blk.InstallIBCuts

open Kraken.X64

set_option linter.unusedSectionVars false

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.Prove.F11.Blk.IIns

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk

/-- **Two things under `2 ^ k` stay under any higher band**: the shape every band change of this table has. -/
theorem band_lt {k j : Nat} (hk : k + 1 < j) {x y : Nat} (hx : x ≤ 2 ^ k) (hy : y ≤ 2 ^ k) :
    x + y < 2 ^ j := by
  have h2 : (2:Nat) ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
  have h3 : (2:Nat) ^ (k + 1) < 2 ^ j := Nat.pow_lt_pow_right (by omega) hk
  omega

theorem band_150_200 : (2:Nat) ^ 150 + 2 ^ 40 < 2 ^ 200 :=
  band_lt (by omega) (Nat.le_refl _) (Nat.pow_le_pow_right (by omega) (by omega))

theorem band_100_150 : (2:Nat) ^ 100 + 2 * 2 ^ 40 < 2 ^ 150 := by
  refine band_lt (by omega) (Nat.le_refl _) ?_
  have h : (2:Nat) ^ 41 = 2 ^ 40 * 2 := by rw [Nat.pow_succ]
  have : (2:Nat) ^ 41 ≤ 2 ^ 100 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem band_80_100 : (2:Nat) ^ 80 + 2 ^ 40 < 2 ^ 100 :=
  band_lt (by omega) (Nat.le_refl _) (Nat.pow_le_pow_right (by omega) (by omega))

/-! ## `remSteps` -/

/-- One member's share of `remSteps`: its head step and its constructors. -/
theorem remSteps_drop_succ (ms : List MemberShape) (mi : Nat) (h : mi < ms.length) :
    remSteps (ms.drop mi) = 1 + (ms.getD mi default).ctors.length + remSteps (ms.drop (mi + 1)) := by
  have h1 : ms.drop mi = ms[mi] :: ms.drop (mi + 1) := by
    rw [List.drop_eq_getElem_cons h]
  have h2 : (ms.getD mi default) = ms[mi] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rw [h1, h2]
  simp [remSteps]

/-- Past the last member nothing is left. -/
theorem remSteps_drop_length (ms : List MemberShape) : remSteps (ms.drop ms.length) = 0 := by
  simp [remSteps]

/-- Every member costs at least its head step, so the member count is under `remSteps`. -/
theorem length_le_remSteps (ms : List MemberShape) : ms.length ≤ remSteps ms := by
  induction ms with
  | nil => simp [remSteps]
  | cons a rest ih => simp only [List.length_cons, remSteps]; omega

/-- **`remSteps` counted the other way**: one step per member head and one per constructor is exactly the
member count plus the block's constructor count. This is what turns the
SHAPE header's u32 fields into `MidBnd`. -/
theorem remSteps_eq (ms : List MemberShape) : remSteps ms = ms.length + numCtorsOf ms := by
  induction ms with
  | nil => simp [remSteps, numCtorsOf]
  | cons a rest ih => simp only [List.length_cons, remSteps, numCtorsOf]; omega

/-- **`MidBnd` from the SHAPE header**: `SH_K`, `SH_NC` and `SH_NR` are u32 fields, so each is below `2 ^ 32`
and the three together stay below `2 ^ 40`. The entry region proves `MidBnd` with this; every later cut carries
it. -/
theorem midBnd_of_u32 {p : BlockShape} (hk : p.k < 2 ^ 32) (hc : p.numCtors < 2 ^ 32)
    (hr : p.recs.length < 2 ^ 32) : remSteps p.members + p.recs.length < 2 ^ 40 := by
  have h1 : remSteps p.members = p.k + p.numCtors := by
    simpa [BlockShape.k, BlockShape.numCtors] using remSteps_eq p.members
  have h2 : (2:Nat) ^ 32 + 2 ^ 32 + 2 ^ 32 < 2 ^ 40 := by
    have e : (2:Nat) ^ 33 = 2 ^ 32 * 2 := by rw [Nat.pow_succ]
    have e2 : (2:Nat) ^ 34 = 2 ^ 33 * 2 := by rw [Nat.pow_succ]
    have e3 : (2:Nat) ^ 34 < 2 ^ 40 := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  omega

variable [XHost] (T : TierI)

variable {a : IArgs T InA} (hb : remSteps a.a.p.members + a.a.p.recs.length < 2 ^ 40)

include hb

end ConLecheX86.Prove.F11.Blk.IIns
