import ConLecheX86.F2.Store.BvarNeg
import ConLecheX86.F2.Prove.Head.Cuts
import ConLecheX86.F2.Prove.Head.KnotC
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Flush.Rehash.Rd64
import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.Hand.Prove.Walk.LbrApp

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (LiveE)
open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Head

/-! ## Addresses -/

/-- The address `e` is the slot `i`'s first word. -/
structure IsSlot (e b : BitVec 64) (i : Nat) : Prop where
  eq : e = slotAt b i

/-- The address `e` is the slot `i`'s second word. -/
structure IsSlot2 (e b : BitVec 64) (i : Nat) : Prop where
  eq : e = slotAt b i + 4096#64

structure IsRec (e b : BitVec 64) (o k : Nat) : Prop where
  eq : e = b + BitVec.ofNat 64 (o + 4 * k)

/-- The pointer `r` (a register's value) stands at the slot `i`. -/
structure PtrAt (r b : BitVec 64) (i : Nat) : Prop where
  eq : r = slotAt b i

/-- The sum of a pointer and a distance (two registers) is the slot `i`'s address. -/
structure PtrSum (r q b : BitVec 64) (i : Nat) : Prop where
  eq : r + q = slotAt b i

structure PtrRec (r q b : BitVec 64) (o : Nat) : Prop where
  eq : r + q = b + BitVec.ofNat 64 o

/-- The slot below. -/
theorem slotAt_pred {b : BitVec 64} {i : Nat} (hi : 1 ≤ i) : slotAt b i - 4#64 = slotAt b (i - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by lia⟩
  simp only [slotAt, Area.off, Nat.add_sub_cancel]
  rw [show 128 + 4 * (j + 1) = (128 + 4 * j) + 4 by lia, ← BitVec.ofNat_add_ofNat]
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- The address of a variable's slot, from the environment's top and the variable's number taken negative. -/
structure PtrIdx (r q b : BitVec 64) (i : Nat) : Prop where
  eq : r + q * 4#64 - 4#64 = slotAt b i

theorem ptrIdx_var {r b : BitVec 64} {e j : Nat} (h : r = slotAt b e) (hj : j + 1 ≤ e) : PtrIdx r (-BitVec.ofNat 64 j) b (e - 1 - j) := by
  constructor
  obtain ⟨d, rfl⟩ : ∃ d, e = d + j + 1 := ⟨e - 1 - j, by lia⟩
  rw [h, show d + j + 1 - 1 - j = d by lia]
  have h1 : BitVec.ofNat 64 j * 4#64 = BitVec.ofNat 64 (4 * j) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
  rw [BitVec.neg_mul, h1]
  simp only [slotAt, Area.off]
  rw [show 128 + 4 * (d + j + 1) = (128 + 4 * d) + 4 * j + 4 by lia, ← BitVec.ofNat_add_ofNat, ← BitVec.ofNat_add_ofNat]
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

@[xside] theorem IsSlot.idx {r q b : BitVec 64} {i : Nat} (h : PtrIdx r q b i) : IsSlot (r + q * 4#64 - 4#64) b i := ⟨h.eq⟩
@[xside] theorem IsSlot.predSum {r q b : BitVec 64} {i : Nat} (h : PtrSum r q b i) (hi : 1 ≤ i) : IsSlot (r - 4#64 + q) b (i - 1) :=
  ⟨by rw [← slotAt_pred hi, ← h.eq]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)⟩
@[xside] theorem IsSlot.pred {r b : BitVec 64} {i : Nat} (h : PtrAt r b i) (hi : 1 ≤ i) : IsSlot (r - 4#64) b (i - 1) := ⟨by rw [h.eq, slotAt_pred hi]⟩
@[xside] theorem IsSlot.here {r b : BitVec 64} {i : Nat} (h : PtrAt r b i) : IsSlot r b i := ⟨h.eq⟩
@[xside] theorem IsSlot2.idx {r q b : BitVec 64} {i : Nat} (h : PtrIdx r q b i) : IsSlot2 (r + q * 4#64 + 4092#64) b i := ⟨by rw [← h.eq]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)⟩
@[xside] theorem IsSlot2.predSum {r q b : BitVec 64} {i : Nat} (h : PtrSum r q b i) (hi : 1 ≤ i) : IsSlot2 (r - 4#64 + q + 4096#64) b (i - 1) :=
  ⟨by rw [← slotAt_pred hi, ← h.eq]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)⟩
@[xside] theorem IsSlot2.pred {r b : BitVec 64} {i : Nat} (h : PtrAt r b i) (hi : 1 ≤ i) : IsSlot2 (r + 4092#64) b (i - 1) :=
  ⟨by rw [← slotAt_pred hi, h.eq]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)⟩
@[xside] theorem IsSlot2.here {r b : BitVec 64} {i : Nat} (h : PtrAt r b i) : IsSlot2 (r + 4096#64) b i := ⟨by rw [h.eq]⟩

attribute [xside] Area.Wf.setH Area.Wf.setP Area.Wf.setR

/-! ## A word of a list of 32-bit cells -/

theorem rd32 {P F : SepProp} {a ea : BitVec 64} {vs : List (BitVec 32)} {j : Nat} (h : P ⊢ X86WP.Heap.pointsToWords32 a vs ∗ F) (hb : j < vs.length)
    (he : ea = a + BitVec.ofNat 64 (4 * j)) : X86WP.MemRd (Satisfies P) ea .W32 (vs.getD j 0#32) := by
  subst he
  rw [WordList.words32_cell a vs _ hb, sepConj_assoc] at h
  exact MemRd.of_pts32 h

theorem wr32 {P F : SepProp} {a ea : BitVec 64} {vs : List (BitVec 32)} {j : Nat} {v : BitVec 32} (h : P ⊢ X86WP.Heap.pointsToWords32 a vs ∗ F) (hb : j < vs.length)
    (he : ea = a + BitVec.ofNat 64 (4 * j)) : X86WP.MemWr (Satisfies P) ea .W32 v (Satisfies (X86WP.Heap.pointsToWords32 a (vs.set j v) ∗ F)) := by
  subst he
  rw [WordList.words32_cell a vs _ hb, sepConj_assoc] at h
  refine X86WP.Heap.MemWr.weaken (MemWr.of_pts32 (v := v) h) ?_
  intro m hm
  rw [← sepConj_assoc, WordList.words32_cell_set a vs _ hb v] at hm
  exact hm

theorem slotAt_word (b : BitVec 64) (i : Nat) : slotAt b i = b + 128#64 + BitVec.ofNat 64 (4 * i) := by
  simp only [slotAt, Area.off]
  rw [BitVec.add_assoc, show (128#64 : BitVec 64) = BitVec.ofNat 64 128 from rfl, BitVec.ofNat_add_ofNat]

theorem slotAt_word2 (b : BitVec 64) (i : Nat) : slotAt b i + 4096#64 = b + 128#64 + BitVec.ofNat 64 (4 * (Area.nSlots + i)) := by
  rw [slotAt_word, BitVec.add_assoc, show (4096#64 : BitVec 64) = BitVec.ofNat 64 4096 from rfl, BitVec.ofNat_add_ofNat]
  congr 2; simp only [Area.nSlots]; lia

private theorem rec_word (b : BitVec 64) {o k : Nat} (h1 : Area.recLo ≤ o) (h2 : o % 16 = 0) :
    b + BitVec.ofNat 64 (o + 4 * k) = b + 8320#64 + BitVec.ofNat 64 (4 * ((o - Area.recLo) / 4 + k)) := by
  rw [BitVec.add_assoc, show (8320#64 : BitVec 64) = BitVec.ofNat 64 8320 from rfl, BitVec.ofNat_add_ofNat]
  congr 2; simp only [Area.recLo] at h1 ⊢; lia

theorem PtrRec.word {r q b : BitVec 64} {o : Nat} (h : PtrRec r q b o) (k : Nat) : r + q + BitVec.ofNat 64 (4 * k) = b + BitVec.ofNat 64 (o + 4 * k) := by
  rw [h.eq, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

@[xside] theorem IsRec.w0 {r q b : BitVec 64} {o : Nat} (h : PtrRec r q b o) : IsRec (r + q) b o 0 := ⟨by rw [h.eq]; rfl⟩
@[xside] theorem IsRec.w1 {r q b : BitVec 64} {o : Nat} (h : PtrRec r q b o) : IsRec (r + q + 4#64) b o 1 := ⟨h.word 1⟩
@[xside] theorem IsRec.w2 {r q b : BitVec 64} {o : Nat} (h : PtrRec r q b o) : IsRec (r + q + 8#64) b o 2 := ⟨h.word 2⟩
@[xside] theorem IsRec.w3 {r q b : BitVec 64} {o : Nat} (h : PtrRec r q b o) : IsRec (r + q + 12#64) b o 3 := ⟨h.word 3⟩

/-! ## The loads and stores of the area -/

section
variable {P F : SepProp} {ea e b : BitVec 64} {A : Area}

theorem ofNat_h (A : Area) (i : Nat) : BitVec.ofNat 32 (A.h i) = A.hp.getD i 0#32 := by simp only [Area.h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem ofNat_p (A : Area) (i : Nat) : BitVec.ofNat 32 (A.p i) = A.hp.getD (Area.nSlots + i) 0#32 := by
  simp only [Area.p, BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem ofNat_r (A : Area) (o k : Nat) : BitVec.ofNat 32 (A.r o k) = A.rc.getD ((o - Area.recLo) / 4 + k) 0#32 := by
  simp only [Area.r, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem area_split (h : P ⊢ AreaC b A ∗ F) : P ⊢ X86WP.Heap.pointsToWords32 (b + 128#64) A.hp ∗ (X86WP.Heap.pointsToWords32 (b + 8320#64) A.rc ∗ F) := by
  simp only [AreaC, sepConj_assoc] at h; exact h

theorem area_split2 (h : P ⊢ AreaC b A ∗ F) : P ⊢ X86WP.Heap.pointsToWords32 (b + 8320#64) A.rc ∗ (X86WP.Heap.pointsToWords32 (b + 128#64) A.hp ∗ F) := by
  have h := area_split h; rw [sepConj_left_comm] at h; exact h

@[xside] theorem MemRd.slotH {i : Nat} (hk : ea = e) (hs : IsSlot e b i) (h : P ⊢ AreaC b A ∗ F) (hw : A.Wf) (hi : i < 1024) :
    X86WP.MemRd (Satisfies P) ea .W32 (BitVec.ofNat 32 (A.h i)) := by
  subst hk; rw [ofNat_h]
  exact rd32 (area_split h) (by rw [hw.hp]; lia) (hs.eq.trans (slotAt_word b i))

@[xside] theorem MemRd.slotP {i : Nat} (hk : ea = e) (hs : IsSlot2 e b i) (h : P ⊢ AreaC b A ∗ F) (hw : A.Wf) (hi : i < 1024) :
    X86WP.MemRd (Satisfies P) ea .W32 (BitVec.ofNat 32 (A.p i)) := by
  subst hk; rw [ofNat_p]
  exact rd32 (area_split h) (by rw [hw.hp]; simp only [Area.nSlots]; lia) (hs.eq.trans (slotAt_word2 b i))

@[xside] theorem MemWr.slotH {i : Nat} {v : BitVec 32} (hk : ea = e) (hs : IsSlot e b i) (h : P ⊢ AreaC b A ∗ F) (hw : A.Wf) (hi : i < 1024) :
    X86WP.MemWr (Satisfies P) ea .W32 v (Satisfies (AreaC b (A.setH i v.toNat) ∗ F)) := by
  subst hk
  have := wr32 (v := v) (area_split h) (j := i) (by rw [hw.hp]; lia) (hs.eq.trans (slotAt_word b i))
  simp only [AreaC, Area.setH, BitVec.ofNat_toNat, BitVec.setWidth_eq, sepConj_assoc]
  exact this

@[xside] theorem MemWr.slotP {i : Nat} {v : BitVec 32} (hk : ea = e) (hs : IsSlot2 e b i) (h : P ⊢ AreaC b A ∗ F) (hw : A.Wf) (hi : i < 1024) :
    X86WP.MemWr (Satisfies P) ea .W32 v (Satisfies (AreaC b (A.setP i v.toNat) ∗ F)) := by
  subst hk
  have := wr32 (v := v) (area_split h) (j := Area.nSlots + i) (by rw [hw.hp]; simp only [Area.nSlots]; lia) (hs.eq.trans (slotAt_word2 b i))
  simp only [AreaC, Area.setP, BitVec.ofNat_toNat, BitVec.setWidth_eq, sepConj_assoc]
  exact this

/-- A place where a record is or may be made: its words are in the area. -/
structure RecIn (o : Nat) : Prop where
  lo : 8320 ≤ o
  hi : o ≤ 24848
  al : o % 16 = 0

theorem RecIn.of_made {o : Nat} (hw : A.Wf) (h : A.Made o) : RecIn o :=
  ⟨h.lo, by have := h.hi; have := hw.hi; simp only [Area.recHi] at this; lia, h.al⟩

@[xside] theorem MemRd.recW {o k : Nat} (hk : ea = e) (hs : IsRec e b o k) (h : P ⊢ AreaC b A ∗ F) (hw : A.Wf) (ho : RecIn o) (hk4 : k < 4) :
    X86WP.MemRd (Satisfies P) ea .W32 (BitVec.ofNat 32 (A.r o k)) := by
  subst hk; rw [ofNat_r]
  refine rd32 (area_split2 h) (by rw [hw.rc]; have := ho.hi; have := ho.lo; simp only [Area.recLo]; lia) (hs.eq.trans (rec_word b ho.lo ho.al))

@[xside] theorem MemWr.recW {o k : Nat} {v : BitVec 32} (hk : ea = e) (hs : IsRec e b o k) (h : P ⊢ AreaC b A ∗ F) (hw : A.Wf) (ho : RecIn o) (hk4 : k < 4) :
    X86WP.MemWr (Satisfies P) ea .W32 v (Satisfies (AreaC b (A.setR o k v.toNat) ∗ F)) := by
  subst hk
  have := wr32 (v := v) (area_split2 h) (j := (o - Area.recLo) / 4 + k) (by rw [hw.rc]; have := ho.hi; have := ho.lo; simp only [Area.recLo]; lia)
    (hs.eq.trans (rec_word b ho.lo ho.al))
  simp only [AreaC, Area.setR, BitVec.ofNat_toNat, BitVec.setWidth_eq, sepConj_assoc]
  rw [sepConj_left_comm]
  exact this

theorem set2 (l : List (BitVec 32)) (p : Nat) (hb : p + 1 < l.length) :
    ((l.set p 0#32).set (p + 1) 0#32).getD (p + 1) 0#32 = 0#32 ∧ ((l.set p 0#32).set (p + 1) 0#32).getD p 0#32 = 0#32 := by
  constructor
  · rw [getD_set_u32, ite_eq_left ⟨rfl, by rw [List.length_set]; exact hb⟩]
  · rw [getD_set_u32, ite_eq_right (by lia), getD_set_u32, ite_eq_left ⟨rfl, by lia⟩]

@[xside] theorem MemWr.recZ {o : Nat} {v : BitVec 64} (hk : ea = e) (hs : IsRec e b o 2) (h : P ⊢ AreaC b A ∗ F) (hv : v = 0#64) (hw : A.Wf) (ho : RecIn o) :
    X86WP.MemWr (Satisfies P) ea .W64 v (Satisfies (AreaC b ((A.setR o 2 0).setR o 3 0) ∗ F)) := by
  subst hk; subst hv
  have hl := ho.lo; have hh := ho.hi
  have h1 := area_split2 h
  have hb2 : (o - Area.recLo) / 4 + 2 < A.rc.length := by rw [hw.rc]; simp only [Area.recLo]; lia
  have hb3 : (o - Area.recLo) / 4 + 2 + 1 < A.rc.length := by rw [hw.rc]; simp only [Area.recLo]; lia
  rw [ConLecheX86.F2.Flush.Rehash.words32_pair _ _ _ hb3, sepConj_assoc] at h1
  have e1 : ea = b + 8320#64 + BitVec.ofNat 64 (4 * ((o - Area.recLo) / 4 + 2)) := hs.eq.trans (rec_word b ho.lo ho.al)
  rw [← e1] at h1
  refine X86WP.Heap.MemWr.weaken (MemWr.of_pts64 (v := 0#64) h1) ?_
  intro m hm
  simp only [AreaC, Area.setR, sepConj_assoc]
  rw [sepConj_left_comm]
  have hl2 : ((A.rc.set ((o - Area.recLo) / 4 + 2) (BitVec.ofNat 32 0)).set ((o - Area.recLo) / 4 + 3) (BitVec.ofNat 32 0)).length = A.rc.length := by
    simp only [List.length_set]
  rw [ConLecheX86.F2.Flush.Rehash.words32_pair (b + 8320#64) _ ((o - Area.recLo) / 4 + 2) (by rw [hl2]; exact hb3), sepConj_assoc, ← e1]
  have t1 : ((A.rc.set ((o - Area.recLo) / 4 + 2) (BitVec.ofNat 32 0)).set ((o - Area.recLo) / 4 + 3) (BitVec.ofNat 32 0)).take ((o - Area.recLo) / 4 + 2) =
      A.rc.take ((o - Area.recLo) / 4 + 2) := by
    rw [List.take_set_of_le (by lia), List.take_set_of_le (by lia)]
  have t2 : ((A.rc.set ((o - Area.recLo) / 4 + 2) (BitVec.ofNat 32 0)).set ((o - Area.recLo) / 4 + 3) (BitVec.ofNat 32 0)).drop ((o - Area.recLo) / 4 + 2 + 1 + 1) =
      A.rc.drop ((o - Area.recLo) / 4 + 2 + 1 + 1) := by
    rw [List.drop_set_of_lt (by lia), List.drop_set_of_lt (by lia)]
  have t3 := set2 A.rc ((o - Area.recLo) / 4 + 2) hb3
  rw [t1, t2, show (o - Area.recLo) / 4 + 3 = (o - Area.recLo) / 4 + 2 + 1 from rfl, show BitVec.ofNat 32 0 = 0#32 from rfl, t3.1, t3.2]
  refine Satisfies.mono ?_ hm
  rw [show (0#32 : BitVec 32) ++ 0#32 = 0#64 from rfl]
  xent

@[xside] theorem MemRd.rec64 {o : Nat} (hk : ea = e) (hs : IsRec e b o 2) (h : P ⊢ AreaC b A ∗ F) (hw : A.Wf) (ho : RecIn o) :
    X86WP.MemRd (Satisfies P) ea .W64 (BitVec.ofNat 64 (A.r o 2 + 2 ^ 32 * A.r o 3)) := by
  subst hk
  have hl := ho.lo; have hh := ho.hi
  have h1 := area_split2 h
  have hb3 : (o - Area.recLo) / 4 + 2 + 1 < A.rc.length := by rw [hw.rc]; simp only [Area.recLo]; lia
  rw [ConLecheX86.F2.Flush.Rehash.words32_pair _ _ _ hb3, sepConj_assoc] at h1
  have e1 : ea = b + 8320#64 + BitVec.ofNat 64 (4 * ((o - Area.recLo) / 4 + 2)) := hs.eq.trans (rec_word b ho.lo ho.al)
  rw [← e1] at h1
  have := MemRd.of_pts64 h1
  have e2 : A.rc.getD ((o - Area.recLo) / 4 + 2 + 1) 0#32 ++ A.rc.getD ((o - Area.recLo) / 4 + 2) 0#32 = BitVec.ofNat 64 (A.r o 2 + 2 ^ 32 * A.r o 3) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_append_eq_mul_add, BitVec.toNat_ofNat]
    simp only [Area.r]
    have g1 := (A.rc.getD ((o - Area.recLo) / 4 + 2) 0#32).isLt
    have g2 := (A.rc.getD ((o - Area.recLo) / 4 + 3) 0#32).isLt
    rw [show (o - Area.recLo) / 4 + 2 + 1 = (o - Area.recLo) / 4 + 3 by lia]
    lia
  rw [e2] at this
  exact this

end

/-! ## Copies -/

namespace Area

theorem copy_eq (A : Area) (i j : Nat) : (A.setH i (A.h j)).setP i (A.p j) = A.copy i j := rfl

theorem h_val (A : Area) (i : Nat) : (BitVec.ofNat 32 (A.h i)).toNat = A.h i := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (BitVec.isLt _)
theorem p_val (A : Area) (i : Nat) : (BitVec.ofNat 32 (A.p i)).toNat = A.p i := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (BitVec.isLt _)
theorem r_val (A : Area) (o k : Nat) : (BitVec.ofNat 32 (A.r o k)).toNat = A.r o k := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (BitVec.isLt _)

theorem wf_copy {A : Area} (h : A.Wf) (i j : Nat) : (A.copy i j).Wf := (h.setH _ _).setP _ _

theorem wf_copyDown {A : Area} (h : A.Wf) (i j n : Nat) : (A.copyDown i j n).Wf := by
  induction n generalizing A i j with
  | zero => exact h
  | succ n ih => exact ih (wf_copy h _ _) _ _

theorem copyDown_nx (A : Area) (i j n : Nat) : (A.copyDown i j n).nx = A.nx := by
  induction n generalizing A i j with
  | zero => rfl
  | succ n ih => rw [Area.copyDown, ih]; rfl

/-- A write below a slot does not touch it. -/
theorem h_setH_ne (A : Area) {i j v : Nat} (h : i ≠ j) : (A.setH i v).h j = A.h j := by
  simp only [Area.h, Area.setH, getD_set_u32]
  rw [ite_eq_right (by lia)]

theorem h_copy_ne (A : Area) {i j m : Nat} (h : i ≠ m) (hm : m < 1024) : (A.copy i j).h m = A.h m := by
  show ((A.setH i (A.h j)).setP i (A.p j)).h m = _
  rw [Area.h_setP (by simp only [Area.nSlots]; lia), h_setH_ne _ h]

theorem h_copyDown (A : Area) {i j n m : Nat} (h : i ≤ m) (hn : n ≤ i) (hm : m < 1024) : (A.copyDown i j n).h m = A.h m := by
  induction n generalizing A i j with
  | zero => rfl
  | succ n ih => rw [Area.copyDown, ih _ (by lia) (by lia), h_copy_ne _ (by lia) hm]

theorem copyDown_snoc (A : Area) (i j n : Nat) : A.copyDown i j (n + 1) = (A.copyDown i j n).copy (i - n - 1) (j - n - 1) := by
  induction n generalizing A i j with
  | zero => simp only [Area.copyDown, Nat.sub_zero]
  | succ n ih =>
    rw [Area.copyDown, ih (A.copy (i - 1) (j - 1)) (i - 1) (j - 1)]
    rw [show i - 1 - n - 1 = i - (n + 1) - 1 by lia, show j - 1 - n - 1 = j - (n + 1) - 1 by lia]
    rfl

theorem h_lt (A : Area) (i : Nat) : A.h i < 2 ^ 32 := BitVec.isLt _
theorem p_lt (A : Area) (i : Nat) : A.p i < 2 ^ 32 := BitVec.isLt _
theorem r_lt (A : Area) (o k : Nat) : A.r o k < 2 ^ 32 := BitVec.isLt _

end Area

/-! ## A node's words -/

theorem _root_.ConLecheX86.Link.Head.view_of_decode {st : Store} {h : Handle} {X : ConLeche.Expr} (hd : st.decodeE h = some X) : ∃ v, st.viewE? h = some v := by
  rw [Store.decodeE.eq_def] at hd
  cases hv : st.viewE? h with
  | none => rw [hv] at hd; simp at hd
  | some v => exact ⟨v, rfl⟩

section
variable {st : Store} {img : StoreImg2}

/-- Where a node stands, and its tag. -/
theorem nodeTag (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE} (hv : st.viewE? h = some v) :
    (img.us.getD h 0#32).toNat % 256 = tagOf (.e v) ∧ h + 3 ≤ img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨h1, -, h2, h3, h4⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  refine ⟨?_, h3, h4⟩
  simp only [ConLecheX86.Prove.Store.fld, hdrAt, BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one] at h1
  rw [show (0 : BitVec 32) = 0#32 from rfl] at h1
  have := (img.us.getD h 0#32).isLt
  rw [Nat.mod_eq_of_lt (by lia : (img.us.getD h 0#32).toNat < 2 ^ 64)] at h1
  exact h1

/-- Its stored range. -/
theorem nodeLbr (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE} (hv : st.viewE? h = some v) :
    (img.us.getD h 0#32).toNat / 2 ^ 16 = st.lbr h ∧ st.lbr h < 2 ^ 16 := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hok.wf hv)
  have h1 := ConLecheX86.F2.Prove.Walk.hdr_lbr hok hE
  rw [show (0 : BitVec 32) = 0#32 from rfl] at h1
  have := (img.us.getD h 0#32).isLt
  lia

/-- Its mark 'has level names'. -/
theorem nodeLP (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE} (hv : st.viewE? h = some v) :
    (img.us.getD h 0#32).toNat / 2 ^ 9 % 2 = (st.hasLP h).toNat := by
  obtain ⟨ent, he, hn⟩ := ConLecheX86.Prove.F7.Arm.node_of_viewE hv
  have h1 := (hok.arena.node h ent he).1.lp
  have h2 : st.hasLP h = ent.hdr.lp := by
    show ((st.nodes[h]?.map Entry.hdr).getD {}).lp = _
    rw [he]; rfl
  simp only [ConLecheX86.Prove.Store.fld, hdrAt, BitVec.toNat_setWidth, Nat.pow_one] at h1
  rw [show (0 : BitVec 32) = 0#32 from rfl] at h1
  have := (img.us.getD h 0#32).isLt
  rw [Nat.mod_eq_of_lt (by lia : (img.us.getD h 0#32).toNat < 2 ^ 64)] at h1
  rw [h2]
  cases hb : ent.hdr.lp
  · rw [hb] at h1
    have : ¬ ((img.us.getD h 0#32).toNat / 2 ^ 9 % 2 = 1) := by rw [h1]; simp
    show _ = 0
    lia
  · rw [hb] at h1
    show _ = 1
    rw [h1]

/-- An application's children. -/
theorem nodeApp (hok : StoreImgOK2 st img) {h f x : Nat} (hv : st.viewE? h = some (.app f x)) :
    (img.us.getD (h + 1) 0#32).toNat = f ∧ (img.us.getD (h + 2) 0#32).toNat = x ∧ LiveE st f ∧ LiveE st x ∧ f < h := by
  obtain ⟨-, ⟨h1, h2⟩, -, -, -⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  obtain ⟨hf, hx, hlf, hlx⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  obtain ⟨vx, hvx⟩ := Option.isSome_iff_exists.mp hlx
  have h1' : img.us.getD (h + 1) 0#32 = BitVec.ofNat 32 f := h1
  have h2' : img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 x := h2
  refine ⟨?_, ?_, hlf, hlx, hf⟩
  · rw [h1', BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (nodeTag hok hvf).2.2
  · rw [h2', BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (nodeTag hok hvx).2.2

/-- A lambda's body. -/
theorem nodeLam (hok : StoreImgOK2 st img) {h ty b : Nat} (hv : st.viewE? h = some (.lam ty b)) :
    (img.us.getD (h + 2) 0#32).toNat = b ∧ LiveE st b := by
  obtain ⟨-, ⟨-, h2⟩, -, -, -⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hok.wf hv)
  obtain ⟨F, X, hF, hX, -⟩ := ConLecheX86.Link.opt2_eq_some.mp (((ConLecheX86.Link.decodeE_of_view hok.wf hv).symm.trans hE))
  obtain ⟨w, hw⟩ := ConLecheX86.Link.Head.view_of_decode hX
  have h2' : img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 b := h2
  refine ⟨?_, by show (st.viewE? b).isSome; rw [hw]; rfl⟩
  rw [h2', BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (nodeTag hok hw).2.2

/-- A let's value and body. -/
theorem nodeLet (hok : StoreImgOK2 st img) {h ty v b : Nat} (hv : st.viewE? h = some (.letE ty v b)) :
    (img.us.getD (h + 3) 0#32).toNat = v ∧ (img.us.getD (h + 6) 0#32).toNat = b ∧ LiveE st v ∧ LiveE st b ∧ h + 8 ≤ img.us.length := by
  obtain ⟨-, ⟨h1, h2⟩, -, -, -⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hok.wf hv)
  obtain ⟨T, V, B, hT, hV, hB, -⟩ := ConLecheX86.Link.opt3_eq_some.mp (((ConLecheX86.Link.decodeE_of_view hok.wf hv).symm.trans hE))
  obtain ⟨wt, hwt⟩ := ConLecheX86.Link.Head.view_of_decode hT
  obtain ⟨wv, hwv⟩ := ConLecheX86.Link.Head.view_of_decode hV
  obtain ⟨wb, hwb⟩ := ConLecheX86.Link.Head.view_of_decode hB
  have g1 := ConLecheX86.Prove.Store.u64At_pack h1 (nodeTag hok hwt).2.2 (nodeTag hok hwv).2.2
  have g2 := ConLecheX86.Prove.Store.u64At_pack h2 (nodeTag hok hwb).2.2 (by decide)
  have e1 : img.us.getD (h + 3) 0#32 = BitVec.ofNat 32 v := g1.2
  have e2 : img.us.getD (h + 6) 0#32 = BitVec.ofNat 32 b := g2.1
  refine ⟨?_, ?_, by show (st.viewE? v).isSome; rw [hwv]; rfl, by show (st.viewE? b).isSome; rw [hwb]; rfl, ?_⟩
  · rw [e1, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (nodeTag hok hwv).2.2
  · rw [e2, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (nodeTag hok hwb).2.2
  · have := (ConLecheX86.Prove.Store.live_facts2 hok hv).2.2.2.1
    simpa [Node.units, Node.small, Node.words] using this

theorem nodeBvar (hok : StoreImgOK2 st img) {h j : Nat} (hv : st.viewE? h = some (.bvar j)) (hj : j < 65536) :
    (img.us.getD (h + 1) 0#32).signExtend 64 = -BitVec.ofNat 64 j ∧ h + 4 ≤ img.us.length := by
  refine ⟨ConLecheX86.F2.Store.BvarNeg.neg_of_view hok.arena hv hj, ?_⟩
  have := (ConLecheX86.Prove.Store.live_facts2 hok hv).2.2.2.1
  have h2 : 4 ≤ (Node.e (NodeE.bvar j)).units := by simp [Node.units, Node.small, Node.words]
  lia

theorem bvar_small (hwf : st.WF) {h j : Nat} (hv : st.viewE? h = some (.bvar j)) (hs : st.lbr h < satLbr) : j < 65536 := by
  have h1 : st.lbr h = min (j + 1) satLbr := by simp only [Store.lbr, ConLecheX86.Link.hdrD_of_viewE hwf hv, hdrOf, lbrSucc]
  have h2 : satLbr = 65535 := rfl
  lia

end

/-! ## Values in registers -/

section
variable [XHost]

theorem wpS_rbx {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {v : BitVec 64} (h : s.regs.rbx.toBitVec = v)
    (hw : wpS p Q E { s with regs := { s.regs with rbx := { toBitVec := v } } } M) : wpS p Q E s M := by
  have e : s = { s with regs := { s.regs with rbx := { toBitVec := v } } } := by subst h; rfl
  rw [e]; exact hw

theorem wpS_rcx {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {v : BitVec 64} (h : s.regs.rcx.toBitVec = v)
    (hw : wpS p Q E { s with regs := { s.regs with rcx := { toBitVec := v } } } M) : wpS p Q E s M := by
  have e : s = { s with regs := { s.regs with rcx := { toBitVec := v } } } := by subst h; rfl
  rw [e]; exact hw

theorem wpS_rdx {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {v : BitVec 64} (h : s.regs.rdx.toBitVec = v)
    (hw : wpS p Q E { s with regs := { s.regs with rdx := { toBitVec := v } } } M) : wpS p Q E s M := by
  have e : s = { s with regs := { s.regs with rdx := { toBitVec := v } } } := by subst h; rfl
  rw [e]; exact hw

end

/-- A 32-bit word loaded. -/
theorem zext {w : BitVec 32} {x : Nat} (h : w.toNat = x) : BitVec.setWidth 64 w = BitVec.ofNat 64 x := by
  subst h; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

/-- The stored range loaded. -/
theorem rangeW {w : BitVec 32} {x : Nat} (h : w.toNat / 2 ^ 16 = x) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (w >>> 16))) = BitVec.ofNat 64 x := by
  subst h; apply BitVec.eq_of_toNat_eq
  have := w.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  lia

theorem ofNat64_toNat {x : Nat} (h : x < 2 ^ 32) : (BitVec.ofNat 64 x).toNat = x := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by lia)

/-- The stored range compared with 0. -/
theorem range0 {w : BitVec 32} : BitVec.setWidth 16 (w >>> 16) = 0#16 ↔ w.toNat / 2 ^ 16 = 0 := by
  have := w.isLt
  constructor
  · intro h; have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this; lia
  · intro h; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; lia

/-- The mark 'has level names' tested. -/
theorem bit9 {w : BitVec 32} : w &&& 512#32 = 0#32 ↔ w.toNat / 2 ^ 9 % 2 = 0 := by
  have h512 : (512#32 : BitVec 32) = BitVec.twoPow 32 9 := by decide
  rw [h512, BitVec.and_twoPow, ← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : w.toNat / 2 ^ 9 % 2 = 1
  · simp [h]; decide
  · have h0 : w.toNat / 2 ^ 9 % 2 = 0 := by lia
    simp [h0]

/-- The two words of a slot are apart. -/
theorem _root_.ConLecheX86.Link.Head.Area.setP_setH (A : Area) {i h p : Nat} (hi : i < 1024) : (A.setP i p).setH i h = (A.setH i h).setP i p := by
  simp only [Area.setP, Area.setH]
  rw [List.set_comm]
  simp only [Area.nSlots]; lia

/-- A distance of `n` slots taken off a pointer (`shlq $2`, `negq`, `addq`). -/
theorem neg_shift (x : BitVec 64) (n : Nat) : x + -BitVec.ofNat 64 n <<< 2 = x - BitVec.ofNat 64 (4 * n) := by
  have : BitVec.ofNat 64 n <<< 2 = BitVec.ofNat 64 (4 * n) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    lia
  rw [this, BitVec.sub_eq_add_neg]

/-- A small number is 0. -/
theorem zero32 {n : Nat} (h : n < 2 ^ 32) : BitVec.setWidth 32 (BitVec.ofNat 64 n) = 0#32 ↔ n = 0 := by
  constructor
  · intro h1; have := congrArg BitVec.toNat h1; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this; lia
  · rintro rfl; rfl

/-- The tag's test. -/
theorem tag8 {w : BitVec 32} {c : Nat} (hc : c < 256) : BitVec.setWidth 8 w = BitVec.ofNat 8 c ↔ w.toNat % 256 = c := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this; lia
  · intro h; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia

theorem isLam {v : NodeE} (h : tagOf (.e v) = 6) : ∃ ty b, v = .lam ty b := by cases v <;> simp [tagOf] at h ⊢
/-- `movzbl` of the tag. -/
theorem tag32 {w : BitVec 32} {c : Nat} (h : w.toNat % 256 = c) : BitVec.setWidth 32 (BitVec.setWidth 8 w) = BitVec.ofNat 32 c := by
  subst h; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

theorem isBvar {v : NodeE} (h : tagOf (.e v) = 1) : ∃ j, v = .bvar j := by cases v <;> simp [tagOf] at h ⊢
theorem isApp {v : NodeE} (h : tagOf (.e v) = 5) : ∃ f x, v = .app f x := by cases v <;> simp [tagOf] at h ⊢

end ConLecheX86.F2.Prove.Head
