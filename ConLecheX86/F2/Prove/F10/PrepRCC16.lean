-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.F2.Prove.F10.PrepCutsC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.F2.Prove.F10.Prep ConLecheX86.F2.Prove.F10.PrepPure
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.Prove.F1 (GiveUpAt)

namespace ConLecheX86.F2.Prove.F10.PrepareC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.PrepareC16

variable [XHost]

/-! ## Machine words of the loops -/

omit [XHost] in
theorem rc_idx4 (r : BitVec 64) (h : r.toNat < 2 ^ 62) : (r * 4#64).toNat / 4 = r.toNat := by
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem rc_sw64 (v : BitVec 32) : (BitVec.setWidth 64 v).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le v.isLt (by decide))

omit [XHost] in
theorem rc_sw32 (r : BitVec 64) (h : r.toNat < 2 ^ 32) : (BitVec.setWidth 32 r).toNat = r.toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt h

omit [XHost] in
theorem rc_eq_lit {r : BitVec 64} {c : Nat} (h : r.toNat < 2 ^ 32) (hc : c < 2 ^ 32)
    (he : BitVec.setWidth 32 r = BitVec.ofNat 32 c) : r.toNat = c := by
  have := congrArg BitVec.toNat he
  rw [rc_sw32 r h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc] at this
  exact this

omit [XHost] in
theorem rc_ne_lit {r : BitVec 64} {c : Nat} (h : r.toNat < 2 ^ 32) (hc : c < 2 ^ 32)
    (he : (BitVec.setWidth 32 r == BitVec.ofNat 32 c) = false) : r.toNat ≠ c := by
  intro h'
  have : BitVec.setWidth 32 r = BitVec.ofNat 32 c := by
    apply BitVec.eq_of_toNat_eq; rw [rc_sw32 r h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]; exact h'
  rw [this] at he; simp at he

omit [XHost] in
theorem rc_succ32 (r : BitVec 64) (h : r.toNat < 2 ^ 31) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (r + 1#64))).toNat = r.toNat + 1 := by
  rw [rc_sw64, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem rc_succ32b (r : BitVec 64) (h : r.toNat < 2 ^ 31) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r + 1#32)).toNat = r.toNat + 1 := by
  rw [rc_sw64, BitVec.toNat_add, rc_sw32 r (by omega), BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem rc_sw_eq {r : BitVec 64} {v : BitVec 32} (h : r.toNat = v.toNat) : BitVec.setWidth 32 r = v := by
  apply BitVec.eq_of_toNat_eq; rw [rc_sw32 r (by rw [h]; exact v.isLt), h]

omit [XHost] in
theorem rc_mapM_len {α β ε : Type} (f : α → Except ε β) :
    ∀ (l : List α) (l' : List β), l.mapM f = .ok l' → l'.length = l.length
  | [], l', h => by
    rw [List.mapM_nil] at h; cases h; rfl
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    cases hfa : f a with
    | error e => rw [hfa] at h; cases h
    | ok b =>
      cases hl : l.mapM f with
      | error e => rw [hfa, hl] at h; cases h
      | ok bs =>
        rw [hfa, hl] at h
        cases h
        simp [rc_mapM_len f l bs hl]

omit [XHost] in
theorem rc_picks_len {H : HoistSpec} (x : Args H) (hpre5 : x.pre.size = 5)
    (hkeys : keysH x.pre.toList = .ok x.keys) : (picks x).length = 5 := by
  simp only [picks, picksH, List.length_map]
  rw [rc_mapM_len _ _ _ hkeys, Array.length_toList, hpre5]

omit [XHost] in
/-- The machine's collision test passed: no pick collision. -/
theorem rc_nocol {H : HoistSpec} (x : Args H) (cs : List (BitVec 32)) (hpk : PickOK x cs)
    (hlen5 : (picks x).length = 5) (hnc : NoColBelow cs 4) : collides (picks x) = false := by
  have hnd : ((picks x).filterMap id).Nodup := by
    rw [nodup_filterMap_iff]
    intro k j hkj hj he
    rw [hlen5] at hj
    cases hk' : (picks x)[k]? with
    | none => right; rfl
    | some o =>
      cases o with
      | none => left; rfl
      | some i =>
        exfalso
        have e1 := hpk k (by omega)
        have e2 := hpk j hj
        rw [hk'] at e1
        rw [← he, hk'] at e2
        simp only [Option.getD_some, enc] at e1 e2
        have hne : cs.getD k 0#32 ≠ 0#32 := by
          intro h0; rw [h0] at e1; simp at e1 <;> omega
        exact hnc k j (by omega) hkj hj hne (BitVec.eq_of_toNat_eq (by rw [e1, e2]))
  simp [collides, hnd]

omit [XHost] in
theorem rc_cellsB_zero {H : HoistSpec} (x : Args H) (cs : List (BitVec 32)) : cellsB x cs 0 = cs := by
  simp [cellsB, restC, restIdx]

end ConLecheX86.F2.Prove.F10.PrepareC16
