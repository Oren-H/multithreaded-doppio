import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.Hand.Kept.FrXs

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7

/-- The explicit stack: its top and its limit, as the two words of the state block hold them. -/
structure XStk where
  top : BitVec 64
  lim : BitVec 64

namespace XStk

/-- The two words and the bytes from the top to the limit. -/
def cells (S : BitVec 64) (k : XStk) : SepProp :=
  ((S + 680#64) ↦₆₄ k.top) ∗ ((S + 688#64) ↦₆₄ k.lim) ∗ memRegion k.top (k.lim.toNat - k.top.toNat)

/-- The free bytes. -/
def room (k : XStk) : Nat := k.lim.toNat - k.top.toNat

/-- The top is not above the limit; the bytes between them may be read and written; the top is not below 266,240 and is a multiple of 8; the top
plus an area's bytes does not wrap. -/
def acc [XHost] (k : XStk) : Prop :=
  k.top.toNat ≤ k.lim.toNat ∧ WrOK k.top (k.lim.toNat - k.top.toNat) ∧ ConLecheX86.Hand.Kept.FrXs.LOW ≤ k.top.toNat ∧ k.top.toNat % 8 = 0 ∧
    k.lim.toNat + 65536 ≤ 2 ^ 64

/-- The top `n` bytes higher. -/
def raise (k : XStk) (n : Nat) : XStk := { k with top := k.top + BitVec.ofNat 64 n }

theorem raise_toNat {k : XStk} {n : Nat} (h : k.top.toNat + n ≤ k.lim.toNat) :
    (k.top + BitVec.ofNat 64 n).toNat = k.top.toNat + n := by
  have := k.lim.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- **The area opened**: the two words, the first `n` bytes, the bytes above them. -/
theorem region_raise {k : XStk} {n : Nat} (h : k.top.toNat + n ≤ k.lim.toNat) :
    memRegion k.top (k.lim.toNat - k.top.toNat) =
      memRegion k.top n ∗ memRegion (k.raise n).top ((k.raise n).lim.toNat - (k.raise n).top.toNat) := by
  have hl := k.lim.isLt
  show _ = memRegion k.top n ∗ memRegion (k.top + BitVec.ofNat 64 n) (k.lim.toNat - (k.top + BitVec.ofNat 64 n).toNat)
  rw [raise_toNat h, show k.lim.toNat - k.top.toNat = n + (k.lim.toNat - (k.top.toNat + n)) by omega]
  exact memRegion_split _ _ _ (by omega)

/-- What the raised area may access. -/
theorem acc_raise [XHost] {k : XStk} {n : Nat} (h : k.top.toNat + n ≤ k.lim.toNat) (hn : n % 8 = 0) (ha : k.acc) :
    (k.raise n).acc ∧ WrOK k.top n := by
  obtain ⟨_, hw, hlow, h8, hend⟩ := ha
  refine ⟨⟨?_, ?_, ?_, ?_, hend⟩, ?_⟩
  · show (k.top + BitVec.ofNat 64 n).toNat ≤ k.lim.toNat
    rw [raise_toNat h]; exact h
  · show WrOK (k.top + BitVec.ofNat 64 n) (k.lim.toNat - (k.top + BitVec.ofNat 64 n).toNat)
    rw [raise_toNat h]
    exact hw.sub n _ (by omega)
  · show _ ≤ (k.top + BitVec.ofNat 64 n).toNat
    rw [raise_toNat h]; omega
  · show (k.top + BitVec.ofNat 64 n).toNat % 8 = 0
    rw [raise_toNat h]; omega
  · have := hw.sub 0 n (by omega)
    simpa using this

end XStk

/-- The counts' table's place. -/
def cntAt (S : BitVec 64) : BitVec 64 :=
  ConLecheX86.Prove.F0.Layout.at' S ConLecheX86.Hand.Prove.F0.CellsLayout.W_LVCNT

theorem cntAt_eq (S : BitVec 64) : cntAt S = S + 2785280#64 := rfl

/-- **The view `W` holds the explicit stack and the counts' table in its kept part.** -/
structure KView.Stk [XHost] (W : KView) where
  get : W.Kept → XStk
  set : W.Kept → XStk → W.Kept
  rest : BitVec 64 → BitVec 64 → W.Kept → SepProp
  cells : ∀ S B k, W.keptCells S B k = (rest S B k ∗ (get k).cells S)
  rest_set : ∀ S B k s, rest S B (set k s) = rest S B k
  get_set : ∀ k s, get (set k s) = s
  set_get : ∀ k, set k (get k) = k
  set_set : ∀ k s s', set (set k s) s' = set k s'
  /-- the image with another area stands for the state with that area's room -/
  ok_set : ∀ {fe img k σ} s, W.keptOK fe img k σ → W.keptOK fe img (set k s) { σ with hm := { σ.hm with room := s.room } }
  /-- the state's room is the area's -/
  ok_room : ∀ {fe img k σ}, W.keptOK fe img k σ → σ.hm.room = (get k).room
  acc : ∀ {S B k}, W.keptAcc S B k → (get k).acc
  acc_set : ∀ {S B k s}, W.keptAcc S B k → s.acc → W.keptAcc S B (set k s)
  geom : ∀ {k k'}, W.keptGeom k k' → get k' = get k
  geom_set : ∀ {k k' s}, W.keptGeom (set k s) k' → W.keptGeom k (set k' (get k))
  /-- the counts' table's words -/
  cnt : W.Kept → List (BitVec 64)
  setCnt : W.Kept → List (BitVec 64) → W.Kept
  restC : BitVec 64 → BitVec 64 → W.Kept → SepProp
  cellsC : ∀ S B k, W.keptCells S B k = (restC S B k ∗ (cntAt S ↦₆₄* cnt k))
  restC_set : ∀ S B k ws, restC S B (setCnt k ws) = restC S B k
  cnt_set : ∀ k ws, cnt (setCnt k ws) = ws
  /-- the state's counts are the table's words, 8,192 of them -/
  ok_cnt : ∀ {fe img k σ}, W.keptOK fe img k σ → σ.hm.counts = cnt k ∧ (cnt k).length = 8192
  /-- the image with other words stands for the state with those counts -/
  ok_setCnt : ∀ {fe img k σ ws}, W.keptOK fe img k σ → ws.length = (cnt k).length →
    W.keptOK fe img (setCnt k ws) { σ with hm := { σ.hm with counts := ws } }
  accC : ∀ {S B k}, W.keptAcc S B k → WrOK (cntAt S) (8 * (cnt k).length)
  accC_set : ∀ {S B k ws}, W.keptAcc S B k → ws.length = (cnt k).length → W.keptAcc S B (setCnt k ws)
  geomC_set : ∀ {k ws}, ws.length = (cnt k).length → W.keptGeom k (setCnt k ws)
  /-- the two do not touch each other -/
  get_setCnt : ∀ k ws, get (setCnt k ws) = get k
  cnt_setStk : ∀ k s, cnt (set k s) = cnt k

namespace KView.Stk

variable [XHost] {W : KView} (hs : W.Stk)

/-- The explicit stack of an image. -/
def stk (x : KImg (KView.withEnv W)) : XStk := hs.get x.kept

/-- The image with another top. -/
def setTop (x : KImg (KView.withEnv W)) (a : BitVec 64) : KImg (KView.withEnv W) :=
  { x with kept := hs.set x.kept { hs.get x.kept with top := a } }

/-- The image's cells without the explicit stack. -/
def kRest (S B : BitVec 64) (x : KImg (KView.withEnv W)) : SepProp :=
  StoreCells2 B S x.img ∗ W.T.cells S x.tv ∗ ConLecheX86.Prove.Env.EnvCells S x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ hs.rest S B x.kept

/-- **The image's cells are the rest beside the explicit stack.** -/
theorem kcells_eq (S B : BitVec 64) (x : KImg (KView.withEnv W)) :
    KCells (KView.withEnv W) S B x = (hs.kRest S B x ∗ (hs.stk x).cells S) := by
  show (StoreCells2 B S x.img ∗ W.T.cells S x.tv ∗ ConLecheX86.Prove.Env.EnvCells S x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ W.keptCells S B x.kept) = _
  have e : W.keptCells S B x.kept = (hs.rest S B x.kept ∗ (hs.get x.kept).cells S) := hs.cells S B x.kept
  rw [e]
  simp only [kRest, stk, sepConj_assoc]

theorem stk_setTop (x : KImg (KView.withEnv W)) (a : BitVec 64) : hs.stk (hs.setTop x a) = { hs.stk x with top := a } :=
  hs.get_set _ _

theorem kRest_setTop (S B : BitVec 64) (x : KImg (KView.withEnv W)) (a : BitVec 64) :
    hs.kRest S B (hs.setTop x a) = hs.kRest S B x :=
  congrArg (fun z => (StoreCells2 B S x.img ∗ W.T.cells S x.tv ∗ ConLecheX86.Prove.Env.EnvCells S x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ z : SepProp)) (hs.rest_set S B x.kept _)

/-- **The image at another top stands for the state with that top's room.** -/
theorem krep_setTop {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState} (a : BitVec 64)
    (h : KRep (KView.withEnv W) fe x σ) :
    KRep (KView.withEnv W) fe (hs.setTop x a)
      { σ with hm := { σ.hm with room := (hs.stk x).lim.toNat - a.toNat } } := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3, h4, hs.ok_set _ h5⟩

/-- The state's room is the image's. -/
theorem krep_room {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState} (h : KRep (KView.withEnv W) fe x σ) :
    σ.hm.room = (hs.stk x).lim.toNat - (hs.stk x).top.toNat := by
  obtain ⟨-, -, -, -, h5⟩ := h
  exact hs.ok_room h5

/-- A call keeps the explicit stack. -/
theorem stk_geom {x x' : KImg (KView.withEnv W)} (h : KGeom (KView.withEnv W) x x') : hs.stk x' = hs.stk x := by
  obtain ⟨-, -, -, -, h5⟩ := h
  exact hs.geom h5

/-- **What a call at another top keeps, the image at the old top keeps.** -/
theorem kgeom_setTop {x x' : KImg (KView.withEnv W)} {a : BitVec 64} (h : KGeom (KView.withEnv W) (hs.setTop x a) x') :
    KGeom (KView.withEnv W) x (hs.setTop x' (hs.stk x).top) ∧ hs.stk x' = { hs.stk x with top := a } := by
  have hk := (hs.stk_geom h).trans (hs.stk_setTop x a)
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨⟨h1, h2, h3, h4, ?_⟩, hk⟩
  have e : ({ hs.get x'.kept with top := (hs.get x.kept).top } : XStk) = hs.get x.kept := by
    rw [show hs.get x'.kept = { hs.get x.kept with top := a } from hk]
  have h6 := hs.geom_set h5
  rw [← e] at h6
  exact h6

/-- The access facts at the raised top, and those of the bytes below it. -/
theorem kacc_setTop {S B : BitVec 64} {x : KImg (KView.withEnv W)} {n : Nat}
    (h : (hs.stk x).top.toNat + n ≤ (hs.stk x).lim.toNat) (hn : n % 8 = 0) (ha : KAcc (KView.withEnv W) S B x) :
    KAcc (KView.withEnv W) S B (hs.setTop x ((hs.stk x).top + BitVec.ofNat 64 n)) ∧ WrOK (hs.stk x).top n := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ha
  obtain ⟨g1, g2⟩ := XStk.acc_raise h hn (hs.acc h5)
  exact ⟨⟨h1, h2, h3, h4, hs.acc_set h5 g1⟩, g2⟩

/-- **The image's cells with the first `n` bytes of the area taken out**: the rest, the two words, the taken bytes, the
bytes above. -/
theorem kcells_open {S B : BitVec 64} {x : KImg (KView.withEnv W)} {n : Nat}
    (h : (hs.stk x).top.toNat + n ≤ (hs.stk x).lim.toNat) :
    KCells (KView.withEnv W) S B x =
      (hs.kRest S B x ∗ ((S + 680#64) ↦₆₄ (hs.stk x).top) ∗ ((S + 688#64) ↦₆₄ (hs.stk x).lim) ∗ memRegion (hs.stk x).top n ∗
        memRegion ((hs.stk x).top + BitVec.ofNat 64 n)
          ((hs.stk x).lim.toNat - ((hs.stk x).top + BitVec.ofNat 64 n).toNat)) := by
  rw [hs.kcells_eq, XStk.cells, XStk.region_raise h]; rfl

/-- The image's cells at a raised top, from the parts `kcells_open` gives once the top's word is written. -/
theorem kcells_raised (S B : BitVec 64) (x : KImg (KView.withEnv W)) (a : BitVec 64) :
    KCells (KView.withEnv W) S B (hs.setTop x a) =
      (hs.kRest S B x ∗ ((S + 680#64) ↦₆₄ a) ∗ ((S + 688#64) ↦₆₄ (hs.stk x).lim) ∗
        memRegion a ((hs.stk x).lim.toNat - a.toNat)) := by
  rw [hs.kcells_eq, hs.kRest_setTop, hs.stk_setTop]; rfl

/-! ### The counts' table -/

/-- The counts of an image. -/
def words (x : KImg (KView.withEnv W)) : List (BitVec 64) := hs.cnt x.kept

/-- The image with other counts. -/
def setWords (x : KImg (KView.withEnv W)) (ws : List (BitVec 64)) : KImg (KView.withEnv W) :=
  { x with kept := hs.setCnt x.kept ws }

/-- The image's cells without the counts' table. -/
def kRestC (S B : BitVec 64) (x : KImg (KView.withEnv W)) : SepProp :=
  StoreCells2 B S x.img ∗ W.T.cells S x.tv ∗ ConLecheX86.Prove.Env.EnvCells S x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ hs.restC S B x.kept

/-- **The image's cells are the rest beside the counts' table.** -/
theorem kcells_cnt (S B : BitVec 64) (x : KImg (KView.withEnv W)) :
    KCells (KView.withEnv W) S B x = (hs.kRestC S B x ∗ (cntAt S ↦₆₄* hs.words x)) := by
  show (StoreCells2 B S x.img ∗ W.T.cells S x.tv ∗ ConLecheX86.Prove.Env.EnvCells S x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ W.keptCells S B x.kept) = _
  have e : W.keptCells S B x.kept = (hs.restC S B x.kept ∗ (cntAt S ↦₆₄* hs.cnt x.kept)) := hs.cellsC S B x.kept
  rw [e]
  simp only [kRestC, words, sepConj_assoc]

theorem words_setWords (x : KImg (KView.withEnv W)) (ws : List (BitVec 64)) : hs.words (hs.setWords x ws) = ws :=
  hs.cnt_set _ _

theorem kRestC_setWords (S B : BitVec 64) (x : KImg (KView.withEnv W)) (ws : List (BitVec 64)) :
    hs.kRestC S B (hs.setWords x ws) = hs.kRestC S B x :=
  congrArg (fun z => (StoreCells2 B S x.img ∗ W.T.cells S x.tv ∗ ConLecheX86.Prove.Env.EnvCells S x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ z : SepProp)) (hs.restC_set S B x.kept _)

/-- The state's counts are the image's, 8,192 of them. -/
theorem krep_words {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState} (h : KRep (KView.withEnv W) fe x σ) :
    σ.hm.counts = hs.words x ∧ (hs.words x).length = 8192 := by
  obtain ⟨-, -, -, -, h5⟩ := h
  exact hs.ok_cnt h5

/-- **The image with other counts stands for the state with those counts.** -/
theorem krep_setWords {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState} {ws : List (BitVec 64)}
    (h : KRep (KView.withEnv W) fe x σ) (hl : ws.length = (hs.words x).length) :
    KRep (KView.withEnv W) fe (hs.setWords x ws) { σ with hm := { σ.hm with counts := ws } } := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3, h4, hs.ok_setCnt h5 hl⟩

end KView.Stk

end ConLecheX86.F2.Prove.F7
