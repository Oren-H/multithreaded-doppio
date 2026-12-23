import ConLecheX86.F2.Prove.Head.FrBase

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head.POpen

/-! ## Addresses -/

/-- The address `e` is the slot `i`'s first word. -/
structure IsSlot (e b : BitVec 64) (i : Nat) : Prop where
  eq : e = slotAt b i

/-- The address `e` is the slot `i`'s second word. -/
structure IsSlot2 (e b : BitVec 64) (i : Nat) : Prop where
  eq : e = slotAt b i + 4096#64

structure IsRec (e b : BitVec 64) (o k : Nat) : Prop where
  eq : e = b + BitVec.ofNat 64 (o + 4 * k)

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
  congr 2; simp only [Area.nSlots]; omega

theorem rec_word (b : BitVec 64) {o k : Nat} (h1 : Area.recLo ≤ o) (h2 : o % 16 = 0) :
    b + BitVec.ofNat 64 (o + 4 * k) = b + 8320#64 + BitVec.ofNat 64 (4 * ((o - Area.recLo) / 4 + k)) := by
  rw [BitVec.add_assoc, show (8320#64 : BitVec 64) = BitVec.ofNat 64 8320 from rfl, BitVec.ofNat_add_ofNat]
  congr 2; simp only [Area.recLo] at h1 ⊢; omega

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
  exact rd32 (area_split h) (by rw [hw.hp]; omega) (hs.eq.trans (slotAt_word b i))

@[xside] theorem MemRd.slotP {i : Nat} (hk : ea = e) (hs : IsSlot2 e b i) (h : P ⊢ AreaC b A ∗ F) (hw : A.Wf) (hi : i < 1024) :
    X86WP.MemRd (Satisfies P) ea .W32 (BitVec.ofNat 32 (A.p i)) := by
  subst hk; rw [ofNat_p]
  exact rd32 (area_split h) (by rw [hw.hp]; simp only [Area.nSlots]; omega) (hs.eq.trans (slotAt_word2 b i))

@[xside] theorem MemWr.slotH {i : Nat} {v : BitVec 32} (hk : ea = e) (hs : IsSlot e b i) (h : P ⊢ AreaC b A ∗ F) (hw : A.Wf) (hi : i < 1024) :
    X86WP.MemWr (Satisfies P) ea .W32 v (Satisfies (AreaC b (A.setH i v.toNat) ∗ F)) := by
  subst hk
  have := wr32 (v := v) (area_split h) (j := i) (by rw [hw.hp]; omega) (hs.eq.trans (slotAt_word b i))
  simp only [AreaC, Area.setH, BitVec.ofNat_toNat, BitVec.setWidth_eq, sepConj_assoc]
  exact this

@[xside] theorem MemWr.slotP {i : Nat} {v : BitVec 32} (hk : ea = e) (hs : IsSlot2 e b i) (h : P ⊢ AreaC b A ∗ F) (hw : A.Wf) (hi : i < 1024) :
    X86WP.MemWr (Satisfies P) ea .W32 v (Satisfies (AreaC b (A.setP i v.toNat) ∗ F)) := by
  subst hk
  have := wr32 (v := v) (area_split h) (j := Area.nSlots + i) (by rw [hw.hp]; simp only [Area.nSlots]; omega) (hs.eq.trans (slotAt_word2 b i))
  simp only [AreaC, Area.setP, BitVec.ofNat_toNat, BitVec.setWidth_eq, sepConj_assoc]
  exact this

/-- A place where a record is or may be made: its words are in the area. -/
structure RecIn (o : Nat) : Prop where
  lo : 8320 ≤ o
  hi : o ≤ 24848
  al : o % 16 = 0

theorem RecIn.of_made {o : Nat} (hw : A.Wf) (h : A.Made o) : RecIn o :=
  ⟨h.lo, by have := h.hi; have := hw.hi; simp only [Area.recHi] at this; omega, h.al⟩

@[xside] theorem MemRd.recW {o k : Nat} (hk : ea = e) (hs : IsRec e b o k) (h : P ⊢ AreaC b A ∗ F) (hw : A.Wf) (ho : RecIn o) (hk4 : k < 4) :
    X86WP.MemRd (Satisfies P) ea .W32 (BitVec.ofNat 32 (A.r o k)) := by
  subst hk; rw [ofNat_r]
  refine rd32 (area_split2 h) (by rw [hw.rc]; have := ho.hi; have := ho.lo; simp only [Area.recLo]; omega) (hs.eq.trans (rec_word b ho.lo ho.al))

@[xside] theorem MemWr.recW {o k : Nat} {v : BitVec 32} (hk : ea = e) (hs : IsRec e b o k) (h : P ⊢ AreaC b A ∗ F) (hw : A.Wf) (ho : RecIn o) (hk4 : k < 4) :
    X86WP.MemWr (Satisfies P) ea .W32 v (Satisfies (AreaC b (A.setR o k v.toNat) ∗ F)) := by
  subst hk
  have := wr32 (v := v) (area_split2 h) (j := (o - Area.recLo) / 4 + k) (by rw [hw.rc]; have := ho.hi; have := ho.lo; simp only [Area.recLo]; omega)
    (hs.eq.trans (rec_word b ho.lo ho.al))
  simp only [AreaC, Area.setR, BitVec.ofNat_toNat, BitVec.setWidth_eq, sepConj_assoc]
  rw [sepConj_left_comm]
  exact this

end

theorem h_lt (A : Area) (i : Nat) : A.h i < 2 ^ 32 := BitVec.isLt _
theorem p_lt (A : Area) (i : Nat) : A.p i < 2 ^ 32 := BitVec.isLt _
theorem r_lt (A : Area) (o k : Nat) : A.r o k < 2 ^ 32 := BitVec.isLt _

/-! ## The accesses -/

theorem slotAt_toNat {b : BitVec 64} (hb : b.toNat + 24880 < 2 ^ 64) {i : Nat} (hi : i ≤ 1024) : (slotAt b i).toNat = b.toNat + 128 + 4 * i := by
  simp only [slotAt, Area.off, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem slot_wr [XHost] {b e : BitVec 64} (ha : AreaAcc b) {i : Nat} (hi : i < 1024) (h : IsSlot e b i) : WrOK e 4 := by
  refine ha.1.within ?_
  rw [h.eq]
  have h1 := slotAt_toNat ha.2 (show i ≤ 1024 by omega)
  have h2 := (slotAt b i).isLt
  simp only [BitVec.toNat_sub, h1]
  omega

theorem slot2_wr [XHost] {b e : BitVec 64} (ha : AreaAcc b) {i : Nat} (hi : i < 1024) (h : IsSlot2 e b i) : WrOK e 4 := by
  refine ha.1.within ?_
  rw [h.eq]
  have h1 := slotAt_toNat ha.2 (show i ≤ 1024 by omega)
  have h3 := ha.2
  simp only [BitVec.toNat_sub, BitVec.toNat_add, h1, BitVec.toNat_ofNat]
  omega

theorem rec_wr [XHost] {b e : BitVec 64} (ha : AreaAcc b) {o k : Nat} (ho : RecIn o) (hk : k < 4) (h : IsRec e b o k) : WrOK e 4 := by
  refine ha.1.within ?_
  rw [h.eq]
  have h1 := ho.hi
  have h3 := ha.2
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem rec_at (b : BitVec 64) (o k : Nat) {c : BitVec 64} (hc : c = BitVec.ofNat 64 (4 * k)) : IsRec (b + BitVec.ofNat 64 o + c) b o k :=
  ⟨by rw [hc, BitVec.add_assoc, BitVec.ofNat_add_ofNat]⟩

theorem rec_at0 (b : BitVec 64) (o : Nat) : IsRec (b + BitVec.ofNat 64 o) b o 0 := ⟨rfl⟩

end ConLecheX86.F2.Prove.Head.POpen
