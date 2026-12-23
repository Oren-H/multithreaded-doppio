import ConLecheX86.Hand.Kept.FlushKeep
import ConLecheX86.M3k.Model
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

/-- The tenant's image: the stack's top and limit, the counts' table's words. -/
structure Img where
  top : BitVec 64
  lim : BitVec 64
  cnt : List (BitVec 64)
  deriving Inhabited

/-- The stack's free bytes. -/
def Img.room (f : Img) : Nat := f.lim.toNat - f.top.toNat

/-- The stack's cells at the state block `S`: the top's word, the limit's word, the free bytes. -/
def stkCells (S : BitVec 64) (f : Img) : SepProp :=
  ((S + 680#64) ↦₆₄ f.top) ∗ ((S + 688#64) ↦₆₄ f.lim) ∗ memRegion f.top (f.lim.toNat - f.top.toNat)

/-- The counts' table's cells at the state block `S`. -/
def cntCells (S : BitVec 64) (f : Img) : SepProp := at' S W_LVCNT ↦₆₄* f.cnt

/-- The tenant's cells: the counts' table and the stack. -/
def cells (S : BitVec 64) (f : Img) : SepProp := cntCells S f ∗ stkCells S f

theorem stkCells_noro (S : BitVec 64) (f : Img) : (stkCells S f).NoRO :=
  NoRO.sepConj (NoRO.pointsTo64 _ _) (NoRO.sepConj (NoRO.pointsTo64 _ _) (NoRO.memRegion _ _))

theorem cntCells_noro (S : BitVec 64) (f : Img) : (cntCells S f).NoRO := NoRO.pointsToWords64 _ _

theorem cells_noro (S : BitVec 64) (f : Img) : (cells S f).NoRO :=
  NoRO.sepConj (cntCells_noro S f) (stkCells_noro S f)

/-- What a knot call keeps: the top, the limit, and the table's length. -/
def Same (a b : Img) : Prop := b.top = a.top ∧ b.lim = a.lim ∧ b.cnt.length = a.cnt.length

/-- **The clause**: the state's words of the head machine are the table's words and the stack's free bytes, and the table
has its `LVCNT_WORDS` words. -/
def OK (_fe : EnvV) (σ : RState) (f : Img) : Prop :=
  σ.hm = { counts := f.cnt, room := f.room } ∧ f.cnt.length = LVCNT_WORDS

/-- The flush's zero side leaves the tenant as it is. -/
def zero (f : Img) : Img := f

/-- The entry's image: the stack from `xb` to `xl`, the table zero. -/
def entry (xb xl : BitVec 64) : Img := ⟨xb, xl, List.replicate LVCNT_WORDS 0#64⟩

/-- **The entry's zero area of the table is the entry image's table.** -/
theorem cnt_entry (S xb xl : BitVec 64) : zeroAreas S [(W_LVCNT, C_LVCNT_BYTES)] = cntCells S (entry xb xl) := by
  rw [zeroAreas, zeroAreas, sepConj_emp, lvcnt_bytes, ← words64_zero]
  rfl

theorem Same.refl (f : Img) : Same f f := ⟨rfl, rfl, rfl⟩

theorem Same.trans {a b c : Img} (h1 : Same a b) (h2 : Same b c) : Same a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem Same.zero (f : Img) : Same f (FrXs.zero f) := Same.refl f

/-- **A step that keeps the state's words of the head machine keeps the clause**: every law below is this one. -/
theorem OK.of_hm {fe fe' : EnvV} {σ σ' : RState} {f : Img} (h : OK fe σ f) (hhm : σ'.hm = σ.hm) : OK fe' σ' f :=
  ⟨hhm.trans h.1, h.2⟩

/-- The room of the state is the free bytes. -/
theorem OK.room {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) : σ.hm.room = f.lim.toNat - f.top.toNat := by
  rw [h.1]; rfl

/-- The counts of the state are the table's words. -/
theorem OK.counts {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) : σ.hm.counts = f.cnt := by rw [h.1]

/-- **Another top**: the image with the stack's bounds replaced stands for the state whose room is that stack's. -/
theorem OK.setStk {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) (a l : BitVec 64) :
    OK fe { σ with hm := { σ.hm with room := l.toNat - a.toNat } } { f with top := a, lim := l } := by
  refine ⟨?_, h.2⟩
  show ({ σ.hm with room := l.toNat - a.toNat } : HmSt) = _
  rw [h.1]; rfl

/-- **Other counts**: the image with the table's words replaced stands for the state whose counts are those words. -/
theorem OK.setCnt {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) {ws : List (BitVec 64)}
    (hl : ws.length = f.cnt.length) : OK fe { σ with hm := { σ.hm with counts := ws } } { f with cnt := ws } := by
  refine ⟨?_, hl.trans h.2⟩
  show ({ σ.hm with counts := ws } : HmSt) = _
  rw [h.1]; rfl

/-- The entry's image holds the clause at a state whose words are the entry's. -/
theorem OK.entry {xb xl : BitVec 64} (fe : EnvV) {σ : RState} (hhm : σ.hm = HmSt.entry (xl.toNat - xb.toNat)) :
    OK fe σ (FrXs.entry xb xl) :=
  ⟨hhm.trans rfl, List.length_replicate⟩

/-- No stack stands below this address: a routine compares the top less a term's range, scaled, without a wrap. -/
def LOW : Nat := 266240

variable [XHost]

/-- The access facts: the top is not above the limit, not below `LOW` and a multiple of 8; the limit is not at the end of the
addresses (a routine compares the top plus an area's bytes with it); the free bytes and the table are writable. -/
def Acc (S : BitVec 64) (f : Img) : Prop :=
  (f.top.toNat ≤ f.lim.toNat ∧ WrOK f.top (f.lim.toNat - f.top.toNat) ∧ LOW ≤ f.top.toNat ∧ f.top.toNat % 8 = 0 ∧ f.lim.toNat + 65536 ≤ 2 ^ 64) ∧ WrOK (at' S W_LVCNT) (8 * f.cnt.length)

theorem Acc.same {S : BitVec 64} {a b : Img} (hs : Same a b) (h : Acc S a) : Acc S b := by
  obtain ⟨h1, h2, h3⟩ := hs
  unfold Acc
  rw [h1, h2, h3]
  exact h

/-- The entry's access facts: the table lies in `[S, S + CELLS_END)`, which is writable; the stack's area is. -/
theorem Acc.entry {S xb xl : BitVec 64} (hw : WrOK S CELLS_END) (hle : xb.toNat ≤ xl.toNat)
    (hxw : WrOK xb (xl.toNat - xb.toNat)) (hlow : LOW ≤ xb.toNat) (h8 : xb.toNat % 8 = 0) (hend : xl.toNat + 65536 ≤ 2 ^ 64) : Acc S (FrXs.entry xb xl) := by
  refine ⟨⟨hle, hxw, hlow, h8, hend⟩, ?_⟩
  show WrOK (at' S W_LVCNT) (8 * (List.replicate LVCNT_WORDS 0#64).length)
  rw [List.length_replicate]
  exact WrOK.sub hw W_LVCNT _ (by decide)

end ConLecheX86.Hand.Kept.FrXs
