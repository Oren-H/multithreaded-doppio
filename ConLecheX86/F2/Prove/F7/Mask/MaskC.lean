import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.Hand.F2.Model2.CopyR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Link ConLecheX86.Link.Head
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Mask

def YBelow (y m : Nat) : Prop :=
  y / 2 ^ 24 % 8 ≠ 7 → (∀ i, i < y / 2 ^ 24 % 8 → y / 16 ^ i % 16 < m) ∧ y % 2 ^ 24 < 16 ^ (y / 2 ^ 24 % 8)

/-- The same on the row: at most six numbers, each below `m`. -/
theorem YBelow.row {y m : Nat} (h : YBelow y m) {r : List Nat} (hr : rowR y = some r) :
    r.length = y / 2 ^ 24 % 8 ∧ r.length ≤ 6 ∧ (∀ j ∈ r, j < m) ∧ ∀ i, i < r.length → r[i]? = some (y / 16 ^ i % 16) := by
  unfold rowR at hr
  by_cases h7 : y / 2 ^ 24 % 8 = 7
  · rw [if_pos h7] at hr; cases hr
  rw [if_neg h7] at hr
  have e := Option.some.inj hr
  subst e
  have hl : ((List.range (y / 2 ^ 24 % 8)).map fun i => y / 16 ^ i % 16).length = y / 2 ^ 24 % 8 := by simp
  refine ⟨hl, by rw [hl]; omega, fun j hj => ?_, fun i hi => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    exact (h h7).1 i (List.mem_range.mp hi)
  · rw [hl] at hi
    simp [hi]

/-- No digit stands above the count. -/
theorem YBelow.top {y m : Nat} (h : YBelow y m) {r : List Nat} (hr : rowR y = some r) : y % 2 ^ 24 < 16 ^ (y / 2 ^ 24 % 8) := by
  refine (h fun h7 => ?_).2
  unfold rowR at hr
  rw [if_pos h7] at hr; cases hr

/-- No row is said exactly where 7 stands in the place of the number. -/
theorem rowR_seven {y : Nat} : rowR y = none ↔ y / 2 ^ 24 % 8 = 7 := by
  unfold rowR; split <;> simp_all

variable (V : KView) [XHost]

def maskC (nk m : Nat) : Contract (KArgs V Handle) :=
  rmC V { regs := fun σ W t => t.regs.rdi.toBitVec.toNat = W ∧ t.regs.rsi.toBitVec.toNat = m ∧ LiveE σ.store W
          res := fun y _ s => s.regs.rax.toBitVec.toNat = y ∧ y < 2 ^ 32 ∧ YBelow y m
          need := nk } (fun W fe _ => projMaskHF2 fe W m) fuelTop

/-- **What `proj_field` takes of `proj_mask`.** -/
def MaskMeets (nk : Nat) : Prop := ∀ m, 1 ≤ m → m ≤ 16 → (maskC V nk m).Meets 0 (Kraken.Labels.label! "proj_mask")

end ConLecheX86.F2.Prove.F7.Mask
