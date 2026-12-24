import ConLecheX86.Prove.Lvl.LeqFacts
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.Prove.Lvl.LeqSplit
import ConLecheX86.Prove.Lvl.LeqR1Keep

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.Lvl.LvlC

namespace ConLecheX86.Prove.Lvl.Leq

namespace Imax1

/-! ## Which rule: `icase` -/

/-! ## The store's facts -/

/-- The children of a decoding `imax` node decode. -/
theorem kids_imax {st : Store} {h a b : Handle} (hv : st.viewL? h = some (.imax a b))
    (hd : (st.decodeL h).isSome) : a < h ∧ b < h ∧ (st.decodeL a).isSome ∧ (st.decodeL b).isSome := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hd
  have hi := decodeL_inv hl
  cases l with
  | imax u1 u2 =>
    obtain ⟨a', b', hv', ha, hb, hda, hdb⟩ := hi
    rw [hv] at hv'
    cases hv'
    exact ⟨ha, hb, by rw [hda]; rfl, by rw [hdb]; rfl⟩
  | zero => rw [hv] at hi; cases hi
  | succ _ => obtain ⟨_, hv', _⟩ := hi; rw [hv] at hv'; cases hv'
  | max _ _ => obtain ⟨_, _, hv', _⟩ := hi; rw [hv] at hv'; cases hv'
  | param _ => obtain ⟨_, hv', _⟩ := hi; rw [hv] at hv'; cases hv'

/-- A decoding level handle has a view. -/
theorem view_of_isSome {st : Store} {h : Handle} (hd : (st.decodeL h).isSome) : ∃ v, st.viewL? h = some v := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hd
  have hi := decodeL_inv hl
  cases l with
  | zero => exact ⟨_, hi⟩
  | succ _ => obtain ⟨_, hv, _⟩ := hi; exact ⟨_, hv⟩
  | max _ _ => obtain ⟨_, _, hv, _⟩ := hi; exact ⟨_, hv⟩
  | imax _ _ => obtain ⟨_, _, hv, _⟩ := hi; exact ⟨_, hv⟩
  | param _ => obtain ⟨_, hv, _⟩ := hi; exact ⟨_, hv⟩

/-! ## The tag reads -/

theorem tagOf_lt (v : NodeL) : tagOf (.l v) < 256 := by cases v <;> simp [tagOf]

/-- The 32-bit compare of a tag held zero-extended in a register. -/
theorem tag32_ne {v : NodeL} {X : BitVec 32} (hX : X = BitVec.ofNat 32 (tagOf (.l v))) {c : Nat}
    (hc : c < 2 ^ 32) (hne : tagOf (.l v) ≠ c) : X ≠ BitVec.ofNat 32 c := by
  rw [hX]; intro he
  have := congrArg BitVec.toNat he
  have h1 := tagOf_lt v
  simp only [BitVec.toNat_ofNat] at this
  lia

theorem tag8_ne {v : NodeL} {X : BitVec 8} (hX : X = BitVec.ofNat 8 (tagOf (.l v))) {c : Nat}
    (hc : c < 256) (hne : tagOf (.l v) ≠ c) : X ≠ BitVec.ofNat 8 c := by
  rw [hX]; intro he
  have := congrArg BitVec.toNat he
  have h1 := tagOf_lt v
  simp only [BitVec.toNat_ofNat] at this
  lia

/-- `eax` holds the tag of a view (`movzbl` then the cut's equation). -/
theorem eax_tag {r : BitVec 64} {v : NodeL} (h : r = BitVec.ofNat 64 (tagOf (.l v))) :
    BitVec.setWidth 32 r = BitVec.ofNat 32 (tagOf (.l v)) := by
  rw [h]
  apply BitVec.eq_of_toNat_eq
  have := tagOf_lt v
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

/-- A tag 19 is an `imax`; a tag 20 is a parameter. -/
theorem tag19 {v : NodeL} (h : tagOf (.l v) = 19) : ∃ a b, v = .imax a b := by
  cases v <;> simp_all [tagOf]

/-- The labels `xrun` stops at besides the cuts. -/
abbrev i1stops : List String := ["lvl_leq_core__none"]

/-- The 24 bytes of locals as six 4-byte regions. -/
theorem split24 {r : BitVec 64} (_hr : r.toNat + 24 ≤ 2 ^ 64) :
    memRegion r 24 = memRegion r 4 ∗ memRegion (r + 4#64) 4 ∗ memRegion (r + 8#64) 4 ∗
      memRegion (r + 12#64) 4 ∗ memRegion (r + 16#64) 4 ∗ memRegion (r + 20#64) 4 := by
  have e1 := memRegion_split r 4 20 (by lia)
  have e2 := memRegion_split (r + BitVec.ofNat 64 4) 4 16 (by lia)
  have e3 := memRegion_split (r + BitVec.ofNat 64 4 + BitVec.ofNat 64 4) 4 12 (by lia)
  have e4 := memRegion_split (r + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 + BitVec.ofNat 64 4) 4 8 (by lia)
  have e5 := memRegion_split (r + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 +
    BitVec.ofNat 64 4) 4 4 (by lia)
  rw [show (24 : Nat) = 4 + 20 from rfl, e1, show (20 : Nat) = 4 + 16 from rfl, e2,
    show (16 : Nat) = 4 + 12 from rfl, e3, show (12 : Nat) = 4 + 8 from rfl, e4,
    show (8 : Nat) = 4 + 4 from rfl, e5]
  have a1 : r + BitVec.ofNat 64 4 = r + 4#64 := rfl
  have a2 : r + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a3 : r + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 = r + 12#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a4 : r + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 = r + 16#64 := by
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a5 : r + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 +
    BitVec.ofNat 64 4 = r + 20#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [a5, a4, a3, a2, a1]

/-- The labels `xrun` stops at in `c3` and `c5`. -/
abbrev i3stops : List String := ["lvl_leq_core__r3do"]
abbrev i5stops : List String := ["lvl_leq_core__r5do"]

end Imax1

open Imax1

variable [XHost]

/-! ## R1: a parameter under the left `imax` -/

/-! ## R3 and R5: an `imax` under an `imax`, two maker calls -/

end ConLecheX86.Prove.Lvl.Leq
