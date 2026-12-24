import ConLecheX86.F2.Again.Outside
import ConLecheX86.F2.Compose.PinsF2MHsuppPE

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Isa.Loose
open ConLecheX86.F2.Walk.Support (Supp supp_sepConj supp_memRegion supp_pure)
open ConLecheX86.F2.Compose.PinsM.HsuppPE (supp_word64 supp_word32 supp_words64 supp_words32T supp_emp)
open ConLecheX86.F2.Compose.PinsM.Hsx (supp_bytes)

namespace ConLecheX86.F2.Again

/-- A cell whose byte is the same at both starts. -/
abbrev Kq (p : Places) : BitVec 64 → HeapCell → Prop := fun x _ => ¬ Outside1 p x.toNat

/-- `n` bytes from the offset `o` on lie in the state block, away from the count words. -/
def inBlk (o n : Nat) : Bool := blockParts.any fun q => q.1 ≤ o && o + n ≤ q.1 + q.2

/-- They lie in one of the areas that are zero again. -/
def inZero (o n : Nat) : Bool := restartAreas.any fun q => q.1 != bvarOff && q.1 ≤ o && o + n ≤ q.1 + q.2

theorem zero_small : ∀ q ∈ restartAreas, q.1 + q.2 < 2 ^ 63 := by decide

theorem blk_small : ∀ q ∈ blockParts, q.1 + q.2 < 2 ^ 63 := by decide

theorem sub_in {x S : BitVec 64} {o n o' n' : Nat} (hx : (x - (S + BitVec.ofNat 64 o)).toNat < n) (h1 : o' ≤ o) (h2 : o + n ≤ o' + n') (h3 : o' + n' < 2 ^ 63) :
    InRegion (S + BitVec.ofNat 64 o') n' x := by
  show (x - (S + BitVec.ofNat 64 o')).toNat < n'
  have e1 : (BitVec.ofNat 64 o).toNat = o := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by lia)
  have e2 : (BitVec.ofNat 64 o').toNat = o' := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by lia)
  generalize BitVec.ofNat 64 o = u at *
  generalize BitVec.ofNat 64 o' = v at *
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- A byte of the state block away from the count words. -/
theorem blk_out {p : Places} {o n : Nat} (h : inBlk o n = true) : ∀ x b, (x - (p.S + BitVec.ofNat 64 o)).toNat < n → Kq p x (.rw b) := by
  intro x b hx
  obtain ⟨q, hq, h⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  refine not_outside1 (q := (p.S + BitVec.ofNat 64 q.1, q.2)) ?_ (sub_in hx h.1 h.2 (blk_small q hq))
  exact List.mem_append_left _ (List.mem_map_of_mem (f := fun q : Nat × Nat => (p.S + BitVec.ofNat 64 q.1, q.2)) (List.mem_append_left _ hq))

/-- A byte of an area that is zero again. -/
theorem zero_out {p : Places} {o n : Nat} (h : inZero o n = true) : ∀ x b, (x - (p.S + BitVec.ofNat 64 o)).toNat < n → Kq p x (.rw b) := by
  intro x b hx
  obtain ⟨q, hq, h⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, bne_iff_ne] at h
  refine not_outside1 (q := (p.S + BitVec.ofNat 64 q.1, q.2)) ?_ (sub_in hx h.1.2 h.2 (zero_small q hq))
  refine List.mem_append_left _ (List.mem_map_of_mem (f := fun q : Nat × Nat => (p.S + BitVec.ofNat 64 q.1, q.2)) (List.mem_append_right _ ?_))
  exact List.mem_filter.mpr ⟨hq, by simpa using h.1.1⟩

/-- A byte of one of the six stretches behind the block and the areas. -/
theorem part_out {p : Places} {b : BitVec 64} {n : Nat} (h : (b, n) ∈ [(p.S + 8192#64, 4 * p.nh), (p.ib, p.n), (p.db, p.dl), (p.bb, p.bl), (p.ob, p.ol), (p.B, 4 * p.top)]) :
    ∀ x c, (x - b).toNat < n → Kq p x (.rw c) :=
  fun _ _ hx => not_outside1 (List.mem_append_right _ h) hx

section Cells

variable {p : Places}

theorem wd (o : Nat) (v : BitVec 64) (h : inBlk o 8 = true) : Supp (Kq p) ((p.S + BitVec.ofNat 64 o) ↦₆₄ v) := supp_word64 _ v (blk_out h)

theorem wd32 (o : Nat) (v : BitVec 32) (h : inBlk o 4 = true) : Supp (Kq p) ((p.S + BitVec.ofNat 64 o) ↦₃₂ v) := supp_word32 _ v (blk_out h)

/-- Words in an area that is zero again. -/
theorem ar (o n : Nat) (ws : List (BitVec 64)) (h : inZero o n = true) (hn : n < 2 ^ 63) (hl : 8 * ws.length ≤ n) : Supp (Kq p) ((p.S + BitVec.ofNat 64 o) ↦₆₄* ws) :=
  supp_words64 ws _ (by lia) fun x b hx => zero_out h x b (by lia)

theorem ar32 (o n : Nat) (ws : List (BitVec 32)) (h : inZero o n = true) (hn : n < 2 ^ 63) (hl : 4 * ws.length ≤ n) :
    Supp (Kq p) (X86WP.Heap.pointsToWords32 (p.S + BitVec.ofNat 64 o) ws) :=
  supp_words32T ws _ (by lia) fun x b hx => zero_out h x b (by lia)

theorem arReg (o n : Nat) (h : inZero o n = true) : Supp (Kq p) (memRegion (p.S + BitVec.ofNat 64 o) n) := supp_memRegion _ _ (zero_out h)

/-- Words in one of the six stretches. -/
theorem pt64 {b : BitVec 64} {n : Nat} (h : (b, n) ∈ [(p.S + 8192#64, 4 * p.nh), (p.ib, p.n), (p.db, p.dl), (p.bb, p.bl), (p.ob, p.ol), (p.B, 4 * p.top)]) (ws : List (BitVec 64))
    (hn : n ≤ 2 ^ 64) (hl : 8 * ws.length ≤ n) : Supp (Kq p) (b ↦₆₄* ws) :=
  supp_words64 ws _ (by lia) fun x c hx => part_out h x c (by lia)

theorem pt32 {b : BitVec 64} {n : Nat} (h : (b, n) ∈ [(p.S + 8192#64, 4 * p.nh), (p.ib, p.n), (p.db, p.dl), (p.bb, p.bl), (p.ob, p.ol), (p.B, 4 * p.top)]) (ws : List (BitVec 32))
    (hn : n ≤ 2 ^ 64) (hl : 4 * ws.length ≤ n) : Supp (Kq p) (X86WP.Heap.pointsToWords32 b ws) :=
  supp_words32T ws _ (by lia) fun x c hx => part_out h x c (by lia)

end Cells

/-! ## Assertions that a later memory still satisfies -/

variable {W : Nat → Prop} {P P' Q Q' : SepProp}

end ConLecheX86.F2.Again
