import ConLecheX86.Prove.Kept.ModelRel
import ConLecheX86.Prove.Kept.ResWalkDefs

open Kraken.X64

open ConLecheX86.Model X86WP.Heap ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Kept

variable {s : RState} {ws : List (BitVec 64)} {h : Nat}

/-- `dec32` of a nonzero `u32`. -/
theorem dec32_some {v : Nat} (hv0 : v ≠ 0) (hv : v < 2 ^ 32) : dec32 (v % 2 ^ 32) = some v := by
  rw [Nat.mod_eq_of_lt hv, dec32_def, ite_eq_right hv0]

/-- A memo read after a memo write. -/
theorem M.get?_put (t : Memo Handle Handle) (k v k' : Handle) :
    (t.put k v).get? k' = if k = k' then some v else t.get? k' := by
  rw [M.get?_def, M.put_map, Std.HashMap.getElem?_insert, M.get?_def]
  by_cases hk : k = k'
  · rw [ite_eq_left hk, ite_eq_left (beq_iff_eq.mpr hk)]
  · rw [ite_eq_right hk, ite_eq_right (fun hb => hk (beq_iff_eq.mp hb))]

/-- The X-record put keeps T1, T2 and the store. -/
theorem M.xPut_parts (s : RState) (k : Handle) (f : XRec → XRec) :
    (s.xPut k f).t1 = s.t1 ∧ (s.xPut k f).t2 = s.t2 ∧ (s.xPut k f).store = s.store ∧
      (s.xPut k f).pair = s.pair ∧ (s.xPut k f).xLog = s.xLog ∧ (s.xPut k f).pairLog = s.pairLog := by
  cases hx : s.xrec[k]? with
  | some x => rw [M.xPut_some hx]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | none =>
    rw [M.xPut_none hx]
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The refresh -/

/-- The R set of the store does not change which handles are expression nodes. -/
theorem IsE_res {st : Store} (r : HSet) (h : Nat) : IsE { st with res := r } h ↔ IsE st h := Iff.rfl

end ConLecheX86.Prove.Kept
