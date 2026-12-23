module

public import ConLecheX86.M3c.Whnf
public import ConLecheX86.M4a.Names

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c

/-- The class of a flag byte's number. -/
def numCls (b : Nat) : Nat := if b < 8 then 0 else if 24 < b then 25 else b

/-- **The number of a name.** -/
def numH (fe : EnvV) (c : Handle) : Nat :=
  match natBinOpOfH? fe c with
  | some op => op.ctorIdx + 9
  | none =>
    if nameIs fe.wk c .byteArraySizeName then 23
    else if nameIs fe.wk c .byteArrayGetAsNatName then 24
    else if natOpNamesH fe.wk c then 8
    else if byteOpNamesH fe.wk c || ofListGateNamesH fe.wk c then 25
    else 0

theorem op_lt (op : NatBinOp) : op.ctorIdx < 14 := by cases op <;> decide

theorem numCls_le8 (b : Nat) : numCls b ≤ 8 ↔ b ≤ 8 := by unfold numCls; split <;> (try split) <;> omega
theorem numCls_ge8 (b : Nat) : 8 ≤ numCls b ↔ 8 ≤ b := by unfold numCls; split <;> (try split) <;> omega
theorem numCls_gt24 (b : Nat) : 24 < numCls b ↔ 24 < b := by unfold numCls; split <;> (try split) <;> omega
theorem numCls_mid {b : Nat} (h : 8 ≤ b) (h' : b ≤ 24) : numCls b = b := by unfold numCls; split <;> (try split) <;> omega

/-- The numbers 9 to 22 are the operations on two numbers. -/
theorem numH_op {fe : EnvV} {c : Handle} (h : 8 < numH fe c) (h' : numH fe c ≤ 22) : (natBinOpOfH? fe c).isSome = true := by
  unfold numH at h h'
  split at h
  · rename_i he; rw [he]; rfl
  · rename_i he
    rw [he] at h'
    dsimp only at h'
    split at h
    · rename_i h1; rw [ite_eq_left h1] at h'; omega
    · rename_i h1
      rw [ite_eq_right h1] at h'
      split at h
      · rename_i h2; rw [ite_eq_left h2] at h'; omega
      · rename_i h2
        rw [ite_eq_right h2] at h'
        split at h
        · omega
        · rename_i h3
          rw [ite_eq_right h3] at h'
          split at h
          · rename_i h4; rw [ite_eq_left h4] at h'; omega
          · omega

theorem numH_none {fe : EnvV} {c : Handle} (h : numH fe c ≤ 8 ∨ 24 < numH fe c) :
    natBinOpOfH? fe c = none ∧ nameIs fe.wk c .byteArraySizeName = false ∧ nameIs fe.wk c .byteArrayGetAsNatName = false := by
  cases he : natBinOpOfH? fe c with
  | some op =>
    have h1 : numH fe c = op.ctorIdx + 9 := by unfold numH; rw [he]
    have := op_lt op
    omega
  | none =>
    refine ⟨rfl, ?_⟩
    cases hs : nameIs fe.wk c .byteArraySizeName with
    | true =>
      have h1 : numH fe c = 23 := by unfold numH; rw [he]; dsimp only; rw [hs]; rfl
      omega
    | false =>
      refine ⟨rfl, ?_⟩
      cases hg : nameIs fe.wk c .byteArrayGetAsNatName with
      | false => rfl
      | true =>
        have h1 : numH fe c = 24 := by unfold numH; rw [he]; dsimp only; rw [hs, hg]; rfl
        omega

end ConLecheX86.Link.Head
