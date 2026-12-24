import ConLecheX86.Hand.Kept.FlushKeep
import ConLecheX86.M3k.Model
import ConLecheX86.Hand.Kept.HmWords
import ConLecheX86.M4a.Env
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Hand.Prove.F0.CellsLayout

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.F2.Prove.Kept.MemoTable (FlushKeep)
open ConLecheX86.Prove.F0.Layout (zeroAreas at' words64_zero)
open ConLecheX86.Hand.Prove.F0.CellsLayout

namespace ConLecheX86.Hand.Kept.FrXs

/-- The tenant's image: the stack's top and limit, the counts' table's words, the masks' table's words, and the single words. -/
structure Img where
  top : BitVec 64
  lim : BitVec 64
  cnt : List (BitVec 64)
  mask : List (BitVec 64)
  w : HmWords
  deriving Inhabited

/-- The stack's free bytes. -/
def Img.room (f : Img) : Nat := f.lim.toNat - f.top.toNat

/-- The stack's cells at the state block `S`: the top's word, the limit's word, the free bytes. -/
def stkCells (S : BitVec 64) (f : Img) : SepProp :=
  ((S + 680#64) ↦₆₄ f.top) ∗ ((S + 688#64) ↦₆₄ f.lim) ∗ memRegion f.top (f.lim.toNat - f.top.toNat)

/-- The counts' table's cells at the state block `S`. -/
def cntCells (S : BitVec 64) (f : Img) : SepProp := at' S W_LVCNT ↦₆₄* f.cnt

/-- The masks' table's cells at the state block `S`. -/
def maskCells (S : BitVec 64) (f : Img) : SepProp := at' S W_FMASK ↦₆₄* f.mask

/-- The two tables' and the single words' cells. -/
def tabCells (S : BitVec 64) (f : Img) : SepProp := cntCells S f ∗ maskCells S f ∗ HmW.cells S f.w

/-- The tenant's cells: the two tables, the single words and the stack. -/
def cells (S : BitVec 64) (f : Img) : SepProp := tabCells S f ∗ stkCells S f

theorem stkCells_noro (S : BitVec 64) (f : Img) : (stkCells S f).NoRO :=
  NoRO.sepConj (NoRO.pointsTo64 _ _) (NoRO.sepConj (NoRO.pointsTo64 _ _) (NoRO.memRegion _ _))

theorem cntCells_noro (S : BitVec 64) (f : Img) : (cntCells S f).NoRO := NoRO.pointsToWords64 _ _

theorem maskCells_noro (S : BitVec 64) (f : Img) : (maskCells S f).NoRO := NoRO.pointsToWords64 _ _

theorem cells_noro (S : BitVec 64) (f : Img) : (cells S f).NoRO :=
  NoRO.sepConj (NoRO.sepConj (cntCells_noro S f) (NoRO.sepConj (maskCells_noro S f) (HmW.cells_noro S f.w))) (stkCells_noro S f)

/-- What a knot call keeps: the top, the limit, and the tables' lengths. The single words are the state's (`OK`). -/
def Same (a b : Img) : Prop := b.top = a.top ∧ b.lim = a.lim ∧ b.cnt.length = a.cnt.length ∧ b.mask.length = a.mask.length

/-- **What a word of the masks' table holds**: its low half names a node; above it stand up to six numbers of four bits, their count (bits 56 to 58,
7 = no answer) and the number of the arguments (from bit 59). Every number is below the number of the arguments: a routine uses it as an index
without a test. No digit stands above the count, so a routine that shifts the row down ends on 0. The word 0 has it. -/
def RowBelow (x : BitVec 64) : Prop :=
  x.toNat / 2 ^ 56 % 8 ≠ 7 → (∀ i, i < x.toNat / 2 ^ 56 % 8 → x.toNat / 2 ^ 32 / 16 ^ i % 16 < x.toNat / 2 ^ 59) ∧
    x.toNat / 2 ^ 32 % 2 ^ 24 < 16 ^ (x.toNat / 2 ^ 56 % 8)

theorem RowBelow.zero : RowBelow 0#64 := fun _ => ⟨fun i hi => absurd hi (Nat.not_lt_zero i), by decide⟩

/-- An empty table's words. -/
theorem rowBelow_replicate (n : Nat) : ∀ x ∈ List.replicate n 0#64, RowBelow x := fun x hx => by
  rw [List.eq_of_mem_replicate hx]; exact RowBelow.zero

/-- One place written. -/
theorem rowBelow_set {ws : List (BitVec 64)} (h : ∀ x ∈ ws, RowBelow x) (i : Nat) {v : BitVec 64} (hv : RowBelow v) :
    ∀ x ∈ ws.set i v, RowBelow x := fun x hx => by
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact h x hx
  · exact hv

/-- **The clause**: the state's counts and masks are the tables' words, its room is the stack's free bytes and its single words are the image's, the tables
have their `LVCNT_WORDS` and `FMASK_WORDS` words, and each word of the masks' table is `RowBelow`. -/
def OK (_fe : EnvV) (σ : RState) (f : Img) : Prop :=
  (σ.hm.counts = f.cnt ∧ σ.hm.mask = f.mask ∧ σ.hm.room = f.room ∧ σ.hm.w = f.w) ∧ f.cnt.length = LVCNT_WORDS ∧ f.mask.length = FMASK_WORDS ∧
    ∀ x ∈ f.mask, RowBelow x

/-- The flush's zero side empties the masks' table. -/
def zero (f : Img) : Img := { f with mask := List.replicate f.mask.length 0#64 }

/-- The entry's image: the stack from `xb` to `xl`, the tables and the single words zero. -/
def entry (xb xl : BitVec 64) : Img := ⟨xb, xl, List.replicate LVCNT_WORDS 0#64, List.replicate FMASK_WORDS 0#64, {}⟩

/-- The zero words of the state block that the entry gives. -/
def entryExtra (S : BitVec 64) : SepProp := HmW.zeros S

/-- **The entry's zero areas of the two tables and its zero words are the entry image's.** -/
theorem cnt_entry (S xb xl : BitVec 64) :
    zeroAreas S [(W_LVCNT, C_LVCNT_BYTES), (W_FMASK, C_FMASK_BYTES)] ∗ entryExtra S = tabCells S (entry xb xl) := by
  rw [zeroAreas, zeroAreas, zeroAreas, sepConj_emp, lvcnt_bytes, fmask_bytes, ← words64_zero, ← words64_zero, sepConj_assoc, entryExtra, HmW.zeros_eq]
  rfl

theorem Same.refl (f : Img) : Same f f := ⟨rfl, rfl, rfl, rfl⟩

theorem Same.trans {a b c : Img} (h1 : Same a b) (h2 : Same b c) : Same a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

theorem Same.zero (f : Img) : Same f (FrXs.zero f) := ⟨rfl, rfl, rfl, List.length_replicate⟩

/-- **A step that keeps the state's words of the head machine keeps the clause**: every law below is this one. -/
theorem OK.of_hm {fe fe' : EnvV} {σ σ' : RState} {f : Img} (h : OK fe σ f) (hhm : σ'.hm = σ.hm) : OK fe' σ' f :=
  ⟨by rw [hhm]; exact h.1, h.2⟩

/-- The same where the clause's own words alone are kept: it does not read the states met before. -/
theorem OK.of_words {fe fe' : EnvV} {σ σ' : RState} {f : Img} (h : OK fe σ f) (hc : σ'.hm.counts = σ.hm.counts) (hm : σ'.hm.mask = σ.hm.mask)
    (hr : σ'.hm.room = σ.hm.room) (hw : σ'.hm.w = σ.hm.w) : OK fe' σ' f :=
  ⟨⟨hc.trans h.1.1, hm.trans h.1.2.1, hr.trans h.1.2.2.1, hw.trans h.1.2.2.2⟩, h.2⟩

/-- The room of the state is the free bytes. -/
theorem OK.room {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) : σ.hm.room = f.lim.toNat - f.top.toNat := h.1.2.2.1

/-- The counts of the state are the table's words. -/
theorem OK.counts {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) : σ.hm.counts = f.cnt := h.1.1

/-- The masks of the state are the table's words. -/
theorem OK.masks {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) : σ.hm.mask = f.mask := h.1.2.1

/-- The single words. -/
theorem OK.words {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) : σ.hm.w = f.w := h.1.2.2.2

/-- **The flush**: the image with the masks' table emptied stands for a state whose words are the old state's with the masks emptied. -/
theorem OK.zero {fe fe' : EnvV} {σ σ' : RState} {f : Img} (h : OK fe σ f) (hhm : σ'.hm = σ.hm.flush) : OK fe' σ' (FrXs.zero f) := by
  refine ⟨⟨by rw [hhm]; exact h.1.1, ?_, by rw [hhm]; exact h.1.2.2⟩, h.2.1, List.length_replicate.trans h.2.2.1, rowBelow_replicate _⟩
  rw [hhm]
  show List.replicate 32768 0#64 = List.replicate f.mask.length 0#64
  rw [h.2.2.1]; rfl

/-- **Another top**: the image with the stack's bounds replaced stands for the state whose room is that stack's. -/
theorem OK.setStk {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) (a l : BitVec 64) :
    OK fe { σ with hm := { σ.hm with room := l.toNat - a.toNat } } { f with top := a, lim := l } := by
  exact ⟨⟨h.1.1, h.1.2.1, rfl, h.1.2.2.2⟩, h.2⟩

/-- **Other counts**: the image with the table's words replaced stands for the state whose counts are those words. -/
theorem OK.setCnt {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) {ws : List (BitVec 64)}
    (hl : ws.length = f.cnt.length) : OK fe { σ with hm := { σ.hm with counts := ws } } { f with cnt := ws } := by
  exact ⟨⟨rfl, h.1.2.1, h.1.2.2⟩, hl.trans h.2.1, h.2.2⟩

/-- **Other masks**: the image with that table's words replaced stands for the state whose masks are those words, each `RowBelow`. -/
theorem OK.setMask {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) {ws : List (BitVec 64)}
    (hl : ws.length = f.mask.length) (hr : ∀ x ∈ ws, RowBelow x) :
    OK fe { σ with hm := { σ.hm with mask := ws } } { f with mask := ws } := by
  exact ⟨⟨h.1.1, rfl, h.1.2.2⟩, h.2.1, hl.trans h.2.2.1, hr⟩

/-- **Other single words.** -/
theorem OK.setW {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) (w : HmWords) : OK fe { σ with hm := { σ.hm with w := w } } { f with w := w } :=
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, rfl⟩, h.2⟩

/-- The entry's image holds the clause at a state whose words are the entry's. -/
theorem OK.entry {xb xl : BitVec 64} (fe : EnvV) {σ : RState} (hhm : σ.hm = HmSt.entry (xl.toNat - xb.toNat)) :
    OK fe σ (FrXs.entry xb xl) :=
  ⟨⟨by rw [hhm]; rfl, by rw [hhm]; rfl, by rw [hhm]; rfl, by rw [hhm]; rfl⟩, List.length_replicate, List.length_replicate, rowBelow_replicate _⟩

/-- No stack stands below this address: a routine compares the top less a term's range, scaled, without a wrap. -/
def LOW : Nat := 266240

variable [XHost]

/-- The access facts: the top is not above the limit, not below `LOW` and a multiple of 8; the limit is not at the end of the
addresses (a routine compares the top plus an area's bytes, or plus 65,536 and four times up to `2 ^ 24`, with it); the free bytes and the two tables are writable. -/
def Acc (S : BitVec 64) (f : Img) : Prop :=
  (f.top.toNat ≤ f.lim.toNat ∧ WrOK f.top (f.lim.toNat - f.top.toNat) ∧ LOW ≤ f.top.toNat ∧ f.top.toNat % 8 = 0 ∧ f.lim.toNat + 134217728 ≤ 2 ^ 64) ∧
    WrOK (at' S W_LVCNT) (8 * f.cnt.length) ∧ WrOK (at' S W_FMASK) (8 * f.mask.length)

theorem Acc.same {S : BitVec 64} {a b : Img} (hs : Same a b) (h : Acc S a) : Acc S b := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  unfold Acc
  rw [h1, h2, h3, h4]
  exact h

/-- The entry's access facts: the tables lie in `[S, S + CELLS_END)`, which is writable; the stack's area is. -/
theorem Acc.entry {S xb xl : BitVec 64} (hw : WrOK S CELLS_END) (hle : xb.toNat ≤ xl.toNat)
    (hxw : WrOK xb (xl.toNat - xb.toNat)) (hlow : LOW ≤ xb.toNat) (h8 : xb.toNat % 8 = 0) (hend : xl.toNat + 134217728 ≤ 2 ^ 64) : Acc S (FrXs.entry xb xl) := by
  refine ⟨⟨hle, hxw, hlow, h8, hend⟩, ?_, ?_⟩
  · show WrOK (at' S W_LVCNT) (8 * (List.replicate LVCNT_WORDS 0#64).length)
    rw [List.length_replicate]
    exact WrOK.sub hw W_LVCNT _ (by decide)
  · show WrOK (at' S W_FMASK) (8 * (List.replicate FMASK_WORDS 0#64).length)
    rw [List.length_replicate]
    exact WrOK.sub hw W_FMASK _ (by decide)

end ConLecheX86.Hand.Kept.FrXs
