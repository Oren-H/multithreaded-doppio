import ConLecheX86.Prove.F9.PinListPass2Base
import ConLecheX86.Prove.F9.BasisHitAt
import ConLecheX86.Prove.F9.PinLinkOk
import ConLecheX86Text.F9A2
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.F10.B3Read
import ConLecheX86.Prove.F10.B3Words
import ConLecheX86.Prove.F1.DeclView
import X86WP.Heap.Store
import ConLecheX86.M4a.PinnedLink
import X86WP.Loop.Tactic
import ConLecheX86.Prove.F9.LpsEq
import X86WP.Rules.Call

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link
open ConLecheX86.Prove.Store ConLecheX86.Prove.F9.Pin ConLecheX86.Prove.F9.PinsB ConLecheX86.Prove.F1.Decl

namespace ConLecheX86.Prove.F9.PinList

variable [XHost]

/-! ## The first record with a given name -/

omit [XHost] in
theorem lt_find_range_none {p : Nat → Bool} {n : Nat} (h : ∀ q, q < n → p q = false) :
    (List.range n).find? p = none := by
  rw [List.find?_eq_none]
  intro a ha
  simp only [List.mem_range] at ha
  simp [h a ha]

omit [XHost] in
theorem lt_find_range_some {p : Nat → Bool} : ∀ {n t : Nat}, t < n → p t = true →
    (∀ q, q < t → p q = false) → (List.range n).find? p = some t
  | 0, _, ht, _, _ => absurd ht (Nat.not_lt_zero _)
  | n + 1, t, ht, hp, hpre => by
    rw [List.range_succ, List.find?_append]
    rcases Nat.lt_or_ge t n with h | h
    · rw [lt_find_range_some h hp hpre]; rfl
    · have ht' : t = n := by omega
      subst ht'
      rw [lt_find_range_none hpre]
      simp [hp]

omit [XHost] in
/-- No record of the `n` has the name: the search answers nothing. -/
theorem lt_findT_none {hs : List (BitVec 32)} {r0 n v : Nat}
    (h : ∀ q, q < n → (sl hs (recBase (r0 + q) + 1) == v) = false) : findT hs r0 n v = none :=
  lt_find_range_none h

omit [XHost] in
/-- Record `t` has the name and no earlier one does: the search answers `t`. -/
theorem lt_findT_some {hs : List (BitVec 32)} {r0 n v t : Nat} (ht : t < n)
    (hhit : (sl hs (recBase (r0 + t) + 1) == v) = true)
    (hpre : ∀ q, q < t → (sl hs (recBase (r0 + q) + 1) == v) = false) : findT hs r0 n v = some t :=
  lt_find_range_some ht hhit hpre

/-! ## What the views give about member `i` and pin record `i` -/

/-! ## Opening the frame's existential -/

theorem lt_wpS_openTop {α : Type} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {C : α → SepProp}
    (h : ∀ a, X86WP.wpS p Q E s (Satisfies (C a))) :
    X86WP.wpS p Q E s (Satisfies (∃∗ a, C a)) := by
  intro m hm
  obtain ⟨a, hm'⟩ := sat_exists hm
  exact h a m hm'

/-- **A 32-bit read of the high half of a word of BLOCK, inside a `wpS` goal.** The read's fact has to name the
goal's own assertion, and after a call that assertion cannot be written down in a `have` (the frame is a hole
the entailment solver filled). This wrapper hands the fact to the continuation with the assertion unified by
`refine`. -/
theorem lt_with_hi {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {j : Nat}
    (hent : P ⊢ (a ↦₆₄* ws) ∗ F) (hea : ea = a + BitVec.ofNat 64 (8 * j) + 4#64) (hj : j < ws.length)
    (h : X86WP.MemRd (Satisfies P) ea .W32 ((ws.getD j 0#64 >>> 32).setWidth 32) →
      X86WP.wpS p Q E s (Satisfies P)) :
    X86WP.wpS p Q E s (Satisfies P) :=
  h (BlkMember.rd_hi hent hea hj)

/-- **A 64-bit read of a cell whose address the goal writes another way**, inside a `wpS` goal (the state
block's word `1112(%r14)`: the cell is at `x.S + 1112`, the instruction reads at `r14 + 1112`). As
`lt_with_hi`, with the cell's address given by an equation. -/
theorem lt_with_cell {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} {a ea v : BitVec 64}
    (hent : P ⊢ (a ↦₆₄ v) ∗ F) (hea : ea = a)
    (h : X86WP.MemRd (Satisfies P) ea .W64 v → X86WP.wpS p Q E s (Satisfies P)) :
    X86WP.wpS p Q E s (Satisfies P) := by
  refine h ?_
  rw [hea]
  exact X86WP.Heap.MemRd.of_pts64 hent

/-! ## Address arithmetic of the two reads -/

omit [XHost] in
/-- `rcx * 128` as a number, for a record index below `2 ^ 16`. -/
theorem lt_mul128 (c : BitVec 64) (_h : c.toNat < 2 ^ 16) :
    c * 128#64 = BitVec.ofNat 64 (128 * c.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- The rule counter one up, as the next cut's index writes it. -/
theorem lt_j1 (j : Nat) : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- The displacement 12 of a word-index address, as one number (for the access fact). -/
theorem lt_rd12 (a : BitVec 64) (m : Nat) :
    a + BitVec.ofNat 64 (8 * m) + 12#64 = a + BitVec.ofNat 64 (8 * m + 12) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- The high half of word `m + 1` of BLOCK, from a cursor at word `m`. -/
theorem lt_addr_lv (a : BitVec 64) (m : Nat) :
    a + BitVec.ofNat 64 (8 * m) + 12#64 = a + BitVec.ofNat 64 (8 * (m + 1)) + 4#64 := by
  rw [BitVec.add_assoc, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- A 32-bit high half, zero-extended to 64 bits, is the number `hi32` reads. -/
theorem lt_sw_hi (ws : List (BitVec 64)) (k : Nat) :
    BitVec.setWidth 64 ((ws.getD k 0#64 >>> 32).setWidth 32) = BitVec.ofNat 64 (hi32 ws k) := by
  rw [hi32_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  have := (ws.getD k 0#64).isLt
  omega

omit [XHost] in
/-- The scale 8 of `lea (%rdx, %rcx, 8)`, as a word offset. -/
theorem lt_scale8 (v : Nat) : BitVec.ofNat 64 v * 8#64 = BitVec.ofNat 64 (8 * v) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem lt_name_cmp (v : Nat) (w : BitVec 32) (hv : v < 2 ^ 32) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 v) == w) = (w.toNat == v) := by
  have e : BitVec.setWidth 32 (BitVec.ofNat 64 v) = BitVec.ofNat 32 v := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [e, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, PinLinkOk.ofNat32_eq_iff hv]
  exact eq_comm

omit [XHost] in
/-- A 64-bit register value is the literal of its own number. -/
theorem lt_ofNat_toNat (a : BitVec 64) : a = BitVec.ofNat 64 a.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt a.isLt]

/-! ## The region -/

end ConLecheX86.Prove.F9.PinList
