import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.Prove.F0.LayoutSpecM
import ConLecheX86.Prove.F0.LayoutFacts

open Kraken.X64

open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full small)

namespace ConLecheX86.Hand.Prove.F0.MemoLayout

/-- The INST table's largest log (`2 ^ IM_LOG16` slots of 16 bytes). -/
def IM_LOG16 : Nat := 21

/-- The address of the slot a memo miss fills, kept across its walk. -/
def S_IM_SLOT : Nat := 3584

/-- The first table's byte mask of a 32-byte slot (`half - 32`). -/
def S_IM_MASK : Nat := 3592

/-- The second table's byte mask of a 64-byte slot (`half - 64`). -/
def S_IM_MASK2 : Nat := 3600

/-- The number of the first table's places less 1: `S_IM_MASK >> 5` (the place of a key's tag byte). -/
def S_IM_IDX : Nat := 3616

/-- The number of the second table's places less 1: `S_IM_MASK2 >> 6`. -/
def S_IM_IDX2 : Nat := 3624

/-- The second table's base (`S_INST_BASE`'s value plus `half`). -/
def S_IM_BASE2 : Nat := 3608

/-- **The INST table's log**: the side tables' log at the map, clamped to `IM_LOG16`. -/
def lgInstM (M : LMap) (inl : Nat) : Nat := min (ConLecheX86.Prove.F0.LayoutM.lgSideM M.toLMap inl) IM_LOG16

theorem lgInstM_le_side (M : LMap) (inl : Nat) :
    lgInstM M inl ≤ ConLecheX86.Prove.F0.LayoutM.lgSideM M.toLMap inl := Nat.min_le_left _ _

theorem lgInstM_le (M : LMap) (inl : Nat) : lgInstM M inl ≤ IM_LOG16 := Nat.min_le_right _ _

/-- The side tables' log of a map whose largest side log is at least the smallest. -/
theorem lgSideM_range {M : LMap} (h : ConLecheX86.F2.Model.Layout.C_SIDE_MINLOG ≤ M.sideMaxLog) (inl : Nat) :
    ConLecheX86.F2.Model.Layout.C_SIDE_MINLOG ≤ ConLecheX86.Prove.F0.LayoutM.lgSideM M.toLMap inl ∧
      ConLecheX86.Prove.F0.LayoutM.lgSideM M.toLMap inl ≤ M.sideMaxLog :=
  ConLecheX86.Prove.F0.Layout.logOf_range _ _ _ (by decide) h

/-- The INST table's log lies between the side tables' smallest log and `IM_LOG16`. -/
theorem lgInstM_range {M : LMap} (h : ConLecheX86.F2.Model.Layout.C_SIDE_MINLOG ≤ M.sideMaxLog) (inl : Nat) :
    ConLecheX86.F2.Model.Layout.C_SIDE_MINLOG ≤ lgInstM M inl ∧ lgInstM M inl ≤ IM_LOG16 :=
  ⟨Nat.le_min.mpr ⟨(lgSideM_range h inl).1, by decide⟩, lgInstM_le M inl⟩

/-- Below the clamp the INST log is the side tables' log. -/
theorem lgInstM_of_le {M : LMap} {inl : Nat} (h : ConLecheX86.Prove.F0.LayoutM.lgSideM M.toLMap inl ≤ IM_LOG16) :
    lgInstM M inl = ConLecheX86.Prove.F0.LayoutM.lgSideM M.toLMap inl := Nat.min_eq_left h

/-- Above the clamp the INST log is `IM_LOG16`. -/
theorem lgInstM_of_gt {M : LMap} {inl : Nat} (h : IM_LOG16 < ConLecheX86.Prove.F0.LayoutM.lgSideM M.toLMap inl) :
    lgInstM M inl = IM_LOG16 := Nat.min_eq_right (Nat.le_of_lt h)

end ConLecheX86.Hand.Prove.F0.MemoLayout
