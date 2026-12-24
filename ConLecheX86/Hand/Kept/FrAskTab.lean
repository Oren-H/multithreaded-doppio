import ConLecheX86.M3k.Model
import ConLecheX86.Hand.Kept.FrRkTab
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Hand.Prove.F0.CellsLayout
import X86WP.Heap.Store
import X86WP.Heap.Words

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model
open ConLecheX86.Prove.F0.Layout (zeroAreas at' words64_zero)
open ConLecheX86.Hand.Prove.F0.CellsLayout (W_HOT C_HOT_BYTES HOT_WORDS hot_bytes)

namespace ConLecheX86.Hand.Kept.FrAsk

/-! ## The words by eight and by four bytes -/

/-- The two halves of each word, the low one first. -/
def halves : List (BitVec 64) → List (BitVec 32)
  | [] => []
  | v :: vs => v.extractLsb' 0 32 :: v.extractLsb' 32 32 :: halves vs

/-- Two words of four bytes make one of eight. -/
def pairs : List (BitVec 32) → List (BitVec 64)
  | a :: b :: r => (b ++ a) :: pairs r
  | _ => []

theorem halves_length : ∀ ws : List (BitVec 64), (halves ws).length = 2 * ws.length
  | [] => rfl
  | _ :: vs => by simp only [halves, List.length_cons, halves_length vs]; omega

theorem lo_append (a b : BitVec 32) : (b ++ a).extractLsb' 0 32 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

theorem hi_append (a b : BitVec 32) : (b ++ a).extractLsb' 32 32 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

theorem halves_pairs : ∀ us : List (BitVec 32), us.length % 2 = 0 → halves (pairs us) = us
  | [], _ => rfl
  | [_], h => absurd h (by simp)
  | a :: b :: r, h => by
    simp only [pairs, halves, lo_append, hi_append]
    rw [halves_pairs r (by simp only [List.length_cons] at h; omega)]

theorem pairs_length {us : List (BitVec 32)} (h : us.length % 2 = 0) : 2 * (pairs us).length = us.length := by
  rw [← halves_length, halves_pairs us h]

theorem halves_zero : ∀ n : Nat, halves (List.replicate n 0#64) = List.replicate (2 * n) 0#32
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ, halves, halves_zero n, show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]
    rfl

/-- **The cells by eight bytes are the cells by four.** -/
theorem words_halves : ∀ (a : BitVec 64) (ws : List (BitVec 64)), (a ↦₆₄* ws) = X86WP.Heap.pointsToWords32 a (halves ws)
  | _, [] => rfl
  | a, v :: vs => by
    have e3 : a + 4#64 + 4#64 = a + 8#64 := by rw [BitVec.add_assoc]; rfl
    rw [pointsToWords64_cons, halves, pointsToWords32_cons, pointsToWords32_cons, words_halves (a + 8#64) vs, pointsTo64_halves, sepConj_assoc, e3]

/-! ## A place, and the table -/

/-- **The sixteen words from `16 * p` on say `o`.** An argument is a node, so no 0: the first 0 ends the arguments. -/
def SlotAt (us : List (BitVec 32)) (p : Nat) : Option AskSlot → Prop
  | none => (us.getD (16 * p) 0#32).toNat = 0
  | some s => s.c ≠ 0 ∧ (us.getD (16 * p) 0#32).toNat = s.c ∧ (us.getD (16 * p + 1) 0#32).toNat = s.e ∧ s.args.length ≤ 14 ∧
      (∀ i a, s.args[i]? = some a → a ≠ 0 ∧ (us.getD (16 * p + 2 + i) 0#32).toNat = a) ∧
      (s.args.length < 14 → (us.getD (16 * p + 2 + s.args.length) 0#32).toNat = 0)

/-- The number of places. -/
@[irreducible] def PLACES : Nat := 524288

theorem PLACES_eq : PLACES = 524288 := by unfold PLACES; rfl

/-- The table's words of eight bytes. -/
@[irreducible] def ASK_WORDS : Nat := 4194304

theorem ASK_WORDS_eq : ASK_WORDS = 4194304 := by unfold ASK_WORDS; rfl

/-- **The words stand for the map `g`.** -/
structure AskTab (g : Nat → Option AskSlot) (us : List (BitVec 32)) : Prop where
  len : us.length = 8388608
  slot : ∀ p, p < PLACES → SlotAt us p (g p)

/-- **The leaf's comparison is exact**: the constant, the `k` arguments, and a 0 behind them or no fifteenth. -/
theorem SlotAt.same_iff {us : List (BitVec 32)} {p : Nat} {o : Option AskSlot} (h : SlotAt us p o) {c : Handle} {as : List Handle}
    (hc : c ≠ 0) (ha : ∀ a ∈ as, a ≠ 0) (hl : as.length ≤ 14) :
    ((us.getD (16 * p) 0#32).toNat = c ∧ (∀ i a, as[i]? = some a → (us.getD (16 * p + 2 + i) 0#32).toNat = a) ∧
      (as.length < 14 → (us.getD (16 * p + 2 + as.length) 0#32).toNat = 0)) ↔ ∃ e, o = some ⟨c, e, as⟩ := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    cases o with
    | none => exact absurd (h0.symm.trans h) hc
    | some s =>
      obtain ⟨-, g0, -, gl, g1, g2⟩ := h
      have hlen : s.args.length = as.length := by
        rcases Nat.lt_trichotomy s.args.length as.length with hlt | he | hgt
        · have hs : as[s.args.length]? = some as[s.args.length] := List.getElem?_eq_getElem hlt
          exact absurd ((h1 _ _ hs).symm.trans (g2 (Nat.lt_of_lt_of_le hlt hl))) (ha _ (List.getElem_mem hlt))
        · exact he
        · have hs : s.args[as.length]? = some s.args[as.length] := List.getElem?_eq_getElem hgt
          exact absurd ((g1 _ _ hs).2.symm.trans (h2 (Nat.lt_of_lt_of_le hgt gl))) (g1 _ _ hs).1
      have hargs : s.args = as := by
        apply List.ext_getElem hlen
        intro i hi hi'
        exact (g1 i _ (List.getElem?_eq_getElem hi)).2.symm.trans (h1 i _ (List.getElem?_eq_getElem hi'))
      refine ⟨s.e, ?_⟩
      cases s
      exact congrArg some (by simp only [AskSlot.mk.injEq]; exact ⟨g0.symm.trans h0, trivial, hargs⟩)
  · rintro ⟨e, rfl⟩
    exact ⟨h.2.1, fun i a hi => (h.2.2.2.2.1 i a hi).2, h.2.2.2.2.2⟩

/-- A place is what its sixteen words are. -/
theorem SlotAt.congr {us us' : List (BitVec 32)} {p : Nat} {o : Option AskSlot} (h : SlotAt us p o)
    (hw : ∀ j, j / 16 = p → us'.getD j 0#32 = us.getD j 0#32) : SlotAt us' p o := by
  have e : ∀ i, i < 16 → us'.getD (16 * p + i) 0#32 = us.getD (16 * p + i) 0#32 := fun i hi => hw _ (by omega)
  cases o with
  | none => exact (congrArg BitVec.toNat (e 0 (by decide))).trans h
  | some s =>
    obtain ⟨g, g0, ge, gl, g1, g2⟩ := h
    refine ⟨g, (congrArg BitVec.toNat (e 0 (by decide))).trans g0, (congrArg BitVec.toNat (e 1 (by decide))).trans ge, gl, fun i a hi => ?_, fun hlt => ?_⟩
    · have hil : i < s.args.length := (List.getElem?_eq_some_iff.mp hi).1
      refine ⟨(g1 i a hi).1, ?_⟩
      rw [Nat.add_assoc, e (2 + i) (by omega), ← Nat.add_assoc]; exact (g1 i a hi).2
    · rw [Nat.add_assoc, e (2 + s.args.length) (by omega), ← Nat.add_assoc]; exact g2 hlt

/-- **One place written**: its words say `s`, every other place's words are as before. -/
theorem AskTab.put {g : Nat → Option AskSlot} {us us' : List (BitVec 32)} (h : AskTab g us) {p : Nat} {s : AskSlot} (hl : us'.length = us.length)
    (hs : SlotAt us' p (some s)) (ho : ∀ j, j / 16 ≠ p → us'.getD j 0#32 = us.getD j 0#32) :
    AskTab (fun q => if q = p then some s else g q) us' where
  len := hl.trans h.len
  slot q hq := by
    by_cases he : q = p
    · subst he; simpa using hs
    · simp only [he, ite_false]
      exact (h.slot q hq).congr fun j hj => ho j (by rw [hj]; exact he)

/-- **Another term at the same state**: the place's second word alone. -/
theorem AskTab.putE {g : Nat → Option AskSlot} {us : List (BitVec 32)} (h : AskTab g us) {p : Nat} (hp : p < PLACES) {s : AskSlot} (hs : g p = some s)
    (e : BitVec 32) : AskTab (fun q => if q = p then some { s with e := e.toNat } else g q) (us.set (16 * p + 1) e) := by
  have h0 := h.slot p hp
  rw [hs] at h0
  rw [PLACES_eq] at hp
  have hlt : 16 * p + 1 < us.length := by rw [h.len]; omega
  have hne : ∀ j, 16 * p + 1 ≠ j → (us.set (16 * p + 1) e).getD j 0#32 = us.getD j 0#32 := fun j hj => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hj]
  have heq : (us.set (16 * p + 1) e).getD (16 * p + 1) 0#32 = e := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hlt, Option.getD_some]
  obtain ⟨g1, g2, -, g4, g5, g6⟩ := h0
  refine h.put (List.length_set ..) ⟨g1, by rw [hne _ (by omega)]; exact g2, by rw [heq], g4, fun i a hi => ?_, fun hl => ?_⟩
    fun j hj => hne j fun hc => hj (by omega)
  · rw [hne _ (by omega)]; exact g5 i a hi
  · rw [hne _ (by omega)]; exact g6 hl

/-- The map at the same places. -/
theorem AskTab.congr {g g' : Nat → Option AskSlot} {us : List (BitVec 32)} (h : AskTab g us) (hg : ∀ p, p < PLACES → g' p = g p) : AskTab g' us :=
  ⟨h.len, fun p hp => by rw [hg p hp]; exact h.slot p hp⟩

/-- **The empty table**: every word 0. -/
theorem AskTab.empty : AskTab (fun _ => none) (halves (List.replicate ASK_WORDS 0#64)) where
  len := by rw [halves_length, List.length_replicate, ASK_WORDS_eq]
  slot p _ := by
    show ((halves (List.replicate ASK_WORDS 0#64)).getD (16 * p) 0#32).toNat = 0
    rw [halves_zero, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl

/-! ## The tenant's image and cells -/

/-- The tenant's image: the table's address and its words; the words of the kept answers about recursors. -/
structure Img where
  base : BitVec 64
  ws : List (BitVec 64)
  rk : List (BitVec 64)
  hot : List (BitVec 64)
  deriving Inhabited

/-- The words by four bytes, as the leaf reads and writes them. -/
def Img.us (f : Img) : List (BitVec 32) := halves f.ws

/-- The image with other words. -/
def Img.setUs (f : Img) (us : List (BitVec 32)) : Img := { f with ws := pairs us }

theorem Img.setUs_us (f : Img) {us : List (BitVec 32)} (h : us.length = f.us.length) : (f.setUs us).us = us :=
  halves_pairs us (by rw [h, Img.us, halves_length]; omega)

theorem Img.setUs_length (f : Img) {us : List (BitVec 32)} (h : us.length = f.us.length) : (f.setUs us).ws.length = f.ws.length := by
  have h1 : us.length = 2 * f.ws.length := by rw [h, Img.us, halves_length]
  have h2 : 2 * (pairs us).length = us.length := pairs_length (by omega)
  show (pairs us).length = f.ws.length
  omega

/-- The place of the kept answers about recursors. -/
def rkBase (S : BitVec 64) : BitVec 64 := at' S FrRk.W_RK

/-- The cells of the kept answers about recursors. -/
def rkCells (S : BitVec 64) (f : Img) : SepProp := rkBase S ↦₆₄* f.rk

/-- The place of the table of the heads that come back. -/
def hotBase (S : BitVec 64) : BitVec 64 := at' S W_HOT

/-- Its cells. -/
def hotCells (S : BitVec 64) (f : Img) : SepProp := hotBase S ↦₆₄* f.hot

/-- The tenant's cells at the state block `S`: the word that holds the table's address, the table; the kept answers about recursors; the heads that come back. -/
def cells (S : BitVec 64) (f : Img) : SepProp := ((S + 3688#64) ↦₆₄ f.base) ∗ (f.base ↦₆₄* f.ws) ∗ rkCells S f ∗ hotCells S f

/-- **The cells as the leaf uses them**, by four bytes. -/
theorem cells_us (S : BitVec 64) (f : Img) : cells S f = (((S + 3688#64) ↦₆₄ f.base) ∗ X86WP.Heap.pointsToWords32 f.base f.us ∗ rkCells S f ∗ hotCells S f) := by
  rw [cells, words_halves]; rfl

theorem cells_noro (S : BitVec 64) (f : Img) : (cells S f).NoRO := NoRO.sepConj (NoRO.pointsTo64 _ _) (NoRO.sepConj (NoRO.pointsToWords64 _ _) (NoRO.sepConj (NoRO.pointsToWords64 _ _) (NoRO.pointsToWords64 _ _)))

/-- What a knot call keeps: the table's address and the three lengths. -/
def Same (a b : Img) : Prop := a.base = b.base ∧ a.ws.length = b.ws.length ∧ a.rk.length = b.rk.length ∧ a.hot.length = b.hot.length

theorem Same.refl (f : Img) : Same f f := ⟨rfl, rfl, rfl, rfl⟩

theorem Same.trans {a b c : Img} (h1 : Same a b) (h2 : Same b c) : Same a c := ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
  h1.2.2.2.trans h2.2.2.2⟩

theorem Same.setUs (f : Img) {us : List (BitVec 32)} (h : us.length = f.us.length) : Same f (f.setUs us) := ⟨rfl, (Img.setUs_length f h).symm, rfl, rfl⟩

theorem Same.setRk (f : Img) {ws : List (BitVec 64)} (h : ws.length = f.rk.length) : Same f { f with rk := ws } := ⟨rfl, rfl, h.symm, rfl⟩

theorem Same.setHot (f : Img) {ws : List (BitVec 64)} (h : ws.length = f.hot.length) : Same f { f with hot := ws } := ⟨rfl, rfl, rfl, h.symm⟩

/-- The image behind the flush's zero side: every word 0. -/
def zero (f : Img) : Img := { f with ws := List.replicate f.ws.length 0#64, rk := List.replicate f.rk.length 0#64, hot := List.replicate f.hot.length 0#64 }

theorem Same.zero (f : Img) : Same f (FrAsk.zero f) := ⟨rfl, (List.length_replicate ..).symm, (List.length_replicate ..).symm, (List.length_replicate ..).symm⟩

/-- The image at the entry: the table at `b`, every word 0. -/
def entry (b : BitVec 64) : Img := ⟨b, List.replicate ASK_WORDS 0#64, List.replicate FrRk.RK_WORDS 0#64, List.replicate HOT_WORDS 0#64⟩

/-- **The clause over the map `g`**: the table stands for `g`, has its length and does not wrap. -/
def TabOK (g : Nat → Option AskSlot) (f : Img) : Prop := AskTab g f.us ∧ f.ws.length = ASK_WORDS ∧ f.base.toNat + 8 * f.ws.length < 2 ^ 64

/-- Any emptied table is the empty map's. -/
theorem TabOK.zero {g : Nat → Option AskSlot} {f : Img} (h : TabOK g f) : TabOK (fun _ => none) (FrAsk.zero f) := by
  refine ⟨?_, (List.length_replicate ..).trans h.2.1, ?_⟩
  · show AskTab _ (halves (List.replicate f.ws.length 0#64))
    rw [h.2.1]; exact AskTab.empty
  · show f.base.toNat + 8 * (List.replicate f.ws.length 0#64).length < 2 ^ 64
    rw [List.length_replicate]; exact h.2.2

/-- The entry's table is the empty map's, at an address where it does not wrap. -/
theorem TabOK.entry {b : BitVec 64} (hb : b.toNat + 33554432 < 2 ^ 64) : TabOK (fun _ => none) (FrAsk.entry b) := by
  refine ⟨AskTab.empty, List.length_replicate .., ?_⟩
  show b.toNat + 8 * (List.replicate ASK_WORDS 0#64).length < 2 ^ 64
  rw [List.length_replicate, ASK_WORDS_eq]; omega

/-- The leaf's writes. -/
theorem TabOK.setUs {g g' : Nat → Option AskSlot} {f : Img} (h : TabOK g f) {us : List (BitVec 32)} (hl : us.length = f.us.length) (ht : AskTab g' us) :
    TabOK g' (f.setUs us) := by
  refine ⟨by rw [Img.setUs_us f hl]; exact ht, (Img.setUs_length f hl).trans h.2.1, ?_⟩
  rw [Img.setUs_length f hl]; exact h.2.2

/-! ## The entry's cells -/

/-- What the entry gives beside the table's zero words: the word of the state block with the table's address, and the zero words of the kept answers about recursors and
of the heads that come back. -/
def entryExtra (S b : BitVec 64) : SepProp := ((S + 3688#64) ↦₆₄ b) ∗ (rkBase S ↦₆₄* List.replicate FrRk.RK_WORDS 0#64) ∗
  (hotBase S ↦₆₄* List.replicate HOT_WORDS 0#64)

/-- **The entry image's cells** from the table's zero words and the address's word. -/
theorem cells_entry (S b : BitVec 64) : (b ↦₆₄* List.replicate ASK_WORDS 0#64) ∗ entryExtra S b ⊢ cells S (FrAsk.entry b) ∗ anyHeap := by
  refine entails_trans (Entails.of_eq (show _ = cells S (FrAsk.entry b) ∗ emp by
    rw [sepConj_emp]; unfold entryExtra; exact sepConj_left_comm _ _ _)) (sepConj_mono_right (entails_anyHeap _))

/-! ## Access facts -/

variable [XHost]

/-- The table is writable and its address is a multiple of 8; the other two tables are writable. -/
def Acc (S : BitVec 64) (f : Img) : Prop := WrOK f.base (8 * f.ws.length) ∧ f.base.toNat % 8 = 0 ∧ WrOK (rkBase S) (8 * f.rk.length) ∧
  WrOK (hotBase S) (8 * f.hot.length)

theorem Acc.same {S : BitVec 64} {a b : Img} (hs : Same a b) (h : Acc S a) : Acc S b :=
  ⟨by rw [← hs.1, ← hs.2.1]; exact h.1, by rw [← hs.1]; exact h.2.1, by rw [← hs.2.2.1]; exact h.2.2.1, by rw [← hs.2.2.2]; exact h.2.2.2⟩

/-- The entry's access facts. -/
theorem Acc.entry {S b : BitVec 64} (hw : WrOK b 33554432) (hal : b.toNat % 8 = 0) (hk : WrOK (rkBase S) 1048576) (hh : WrOK (hotBase S) C_HOT_BYTES) : Acc S (FrAsk.entry b) := by
  refine ⟨?_, hal, ?_, ?_⟩
  · show WrOK b (8 * (List.replicate ASK_WORDS 0#64).length)
    rw [List.length_replicate, ASK_WORDS_eq]; exact hw
  · show WrOK (rkBase S) (8 * (List.replicate FrRk.RK_WORDS 0#64).length)
    rw [List.length_replicate, FrRk.RK_WORDS_eq]; exact hk
  · show WrOK (hotBase S) (8 * (List.replicate HOT_WORDS 0#64).length)
    rw [List.length_replicate, ← hot_bytes]; exact hh

end ConLecheX86.Hand.Kept.FrAsk
