import ConLecheX86.Hand.Kept.FreeRange
import ConLecheX86.Hand.Memo.MemoTable
import ConLecheX86.Hand.Memo.LongKind
import ConLecheX86.Hand.Kept.LrTab
import ConLecheX86.Hand.Kept.NumTab
import ConLecheX86.Hand.Kept.DoorEach
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Link2

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Kept.MemoTable

/-- **The kept memo tables' image**: the first table's base word, the slot word (of any value), the first table's
mask word and words, the zero side's mask word of the area, the second table's mask word, base word and words, the
third table's words. -/
structure TblImg where
  base : BitVec 64
  slot : BitVec 64
  mask : BitVec 64
  ws : List (BitVec 64)
  zmask : BitVec 64
  mask2 : BitVec 64
  base2 : BitVec 64
  ws2 : List (BitVec 64)
  /-- the third table's words -/
  ws3 : List (BitVec 64)
  /-- the free range's tenants -/
  fr : FrImg
  /-- the numbered walk's counter and table -/
  num : ConLecheX86.F2.Prove.Walk.Wn.NumK

@[irreducible] def LONG_WORDS : Nat := 18432

theorem LONG_WORDS_eq : LONG_WORDS = 18432 := by unfold LONG_WORDS; rfl

/-- The first table's cells at the state block `S`, with the slot word. -/
def tbl1Cells (S : BitVec 64) (m : TblImg) : SepProp :=
  ((S + 920#64) ↦₆₄ m.base) ∗ ((S + 3584#64) ↦₆₄ m.slot) ∗ ((S + 3592#64) ↦₆₄ m.mask) ∗ (m.base ↦₆₄* m.ws)

/-- The second table's cells at the state block `S`. -/
def tbl2Cells (S : BitVec 64) (m : TblImg) : SepProp :=
  ((S + 3600#64) ↦₆₄ m.mask2) ∗ ((S + 3608#64) ↦₆₄ m.base2) ∗ (m.base2 ↦₆₄* m.ws2)

/-- The third table's cells at the state block `S`. -/
def tbl3Cells (S : BitVec 64) (m : TblImg) : SepProp := (S + 2490368#64) ↦₆₄* m.ws3

def tagCells (S : BitVec 64) (m : TblImg) : SepProp :=
  ((S + 3616#64) ↦₆₄ (m.mask >>> 5)) ∗ ((S + 3624#64) ↦₆₄ (m.mask2 >>> 6)) ∗ memRegion (S + 276828160#64) 524288 ∗
    memRegion (S + 277352448#64) 262144

def tblCells (S : BitVec 64) (m : TblImg) : SepProp :=
  tbl1Cells S m ∗ tbl2Cells S m ∗ tbl3Cells S m ∗ tagCells S m ∗ ConLecheX86.Hand.Kept.WkTab.doorCells S ∗ ConLecheX86.F2.Prove.Walk.Wn.NumCells S m.num.1

def tblCellsD (S : BitVec 64) (m : TblImg) : SepProp :=
  tbl1Cells S m ∗ tbl2Cells S m ∗ tbl3Cells S m ∗ tagCells S m

/-- The memo code's cells without the numbered walk's. -/
def tblCells0 (S : BitVec 64) (m : TblImg) : SepProp :=
  ConLecheX86.Hand.Kept.WkTab.doorCells S ∗ tblCellsD S m

def tblCellsE (S : BitVec 64) (m : TblImg) (e : BitVec 32) : SepProp :=
  ConLecheX86.Hand.Kept.WkTab.doorCellsE S e ∗ tblCellsD S m

/-- **The number's cells apart.** -/
theorem tblCells_split (S : BitVec 64) (m : TblImg) :
    tblCells S m = tblCells0 S m ∗ ConLecheX86.F2.Prove.Walk.Wn.NumCells S m.num.1 := by
  unfold tblCells tblCells0 tblCellsD
  ac_rfl

/-- The cells without the number's do not name it. -/
theorem tblCells0_num (S : BitVec 64) (m : TblImg) (c : ConLecheX86.F2.Prove.Walk.Wn.NumK) : tblCells0 S { m with num := c } = tblCells0 S m := rfl

theorem tblCellsD_noro (S : BitVec 64) (m : TblImg) : (tblCellsD S m).NoRO :=
  NoRO.sepConj
    (NoRO.sepConj (NoRO.pointsTo64 _ _) (NoRO.sepConj (NoRO.pointsTo64 _ _)
      (NoRO.sepConj (NoRO.pointsTo64 _ _) (NoRO.pointsToWords64 _ _))))
    (NoRO.sepConj (NoRO.sepConj (NoRO.pointsTo64 _ _) (NoRO.sepConj (NoRO.pointsTo64 _ _) (NoRO.pointsToWords64 _ _)))
      (NoRO.sepConj (NoRO.pointsToWords64 _ _) (NoRO.sepConj (NoRO.pointsTo64 _ _) (NoRO.sepConj (NoRO.pointsTo64 _ _)
        (NoRO.sepConj (NoRO.memRegion _ _) (NoRO.memRegion _ _))))))

theorem tblCells0_noro (S : BitVec 64) (m : TblImg) : (tblCells0 S m).NoRO := NoRO.sepConj (ConLecheX86.Hand.Kept.WkTab.doorCells_noro S) (tblCellsD_noro S m)

theorem tblCellsE_noro (S : BitVec 64) (m : TblImg) (e : BitVec 32) : (tblCellsE S m e).NoRO := NoRO.sepConj (ConLecheX86.Hand.Kept.WkTab.doorCellsE_noro S e) (tblCellsD_noro S m)

theorem tblCells_noro (S : BitVec 64) (m : TblImg) : (tblCells S m).NoRO := by
  rw [tblCells_split]
  exact NoRO.sepConj (tblCells0_noro S m) (ConLecheX86.F2.Prove.Walk.Wn.numCells_noro S _)

/-- The cells besides the memo code's: the zero side's mask word (`S + 640`) and the free range's tenants. -/
def tblRest (S : BitVec 64) (m : TblImg) : SepProp :=
  ((S + 640#64) ↦₆₄ m.zmask) ∗ frCells S m.fr

theorem tblRest_noro (S : BitVec 64) (m : TblImg) : (tblRest S m).NoRO :=
  NoRO.sepConj (NoRO.pointsTo64 _ _) (frCells_noro S m.fr)

/-- **All the field's cells** at the state block `S`: the memo code's, then the rest. -/
def tblAll (S : BitVec 64) (m : TblImg) : SepProp :=
  tblCells S m ∗ tblRest S m

theorem tblAll_noro (S : BitVec 64) (m : TblImg) : (tblAll S m).NoRO :=
  NoRO.sepConj (tblCells_noro S m) (tblRest_noro S m)

/-- **Their place**: the first table's base 8-aligned, its mask a multiple of a slot's bytes (32) with a slot's room
below the end of its words; the same of the second (64-byte slots); the second's words right after the first's, as
many, and the whole area not wrapping; and what the zero side asks of the area (in its own words: a positive
multiple of 8 words, the byte count the text computes from the zero side's mask word). -/
def TblGeom (m : TblImg) : Prop :=
  m.base.toNat % 8 = 0 ∧
    m.mask.toNat % (8 * keptMemoW) = 0 ∧ m.mask.toNat + 8 * keptMemoW ≤ 8 * m.ws.length ∧
    m.mask2.toNat % (8 * keptMemoW2) = 0 ∧ m.mask2.toNat + 8 * keptMemoW2 ≤ 8 * m.ws2.length ∧
    m.base2.toNat = m.base.toNat + 8 * m.ws.length ∧ m.ws2.length = m.ws.length ∧
    m.base.toNat + 8 * (m.ws.length + m.ws2.length) ≤ 2 ^ 64 ∧
    (∃ n : Nat, 1 ≤ n ∧ m.ws.length + m.ws2.length = 8 * n) ∧
    (((m.zmask >>> 4) + 1#64) <<< 4).toNat = 8 * (m.ws.length + m.ws2.length)

/-- **The same place**: every word of the image but the slot word and the tables' words unchanged, and as many words
(a call writes slots in place). -/
def TblSame (m m' : TblImg) : Prop :=
  m'.base = m.base ∧ m'.mask = m.mask ∧ m'.zmask = m.zmask ∧ m'.mask2 = m.mask2 ∧ m'.base2 = m.base2 ∧
    m'.ws.length = m.ws.length ∧ m'.ws2.length = m.ws2.length

theorem TblSame.refl (m : TblImg) : TblSame m m := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem TblSame.trans {a b c : TblImg} (h1 : TblSame a b) (h2 : TblSame b c) : TblSame a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2⟩

/-- A write of the slot word and of the tables' words in place keeps the place. -/
theorem TblSame.put (m : TblImg) (s : BitVec 64) {ws ws2 : List (BitVec 64)} (h1 : ws.length = m.ws.length)
    (h2 : ws2.length = m.ws2.length) : TblSame m { m with slot := s, ws := ws, ws2 := ws2 } :=
  ⟨rfl, rfl, rfl, rfl, rfl, h1, h2⟩

/-- The place is a fact of the words that `TblSame` keeps alone. -/
theorem TblGeom.of_same {m m' : TblImg} (hg : TblGeom m) (hs : TblSame m m') : TblGeom m' := by
  obtain ⟨hb, hm, hz, hm2, hb2, hl, hl2⟩ := hs
  unfold TblGeom at hg ⊢
  rw [hb, hm, hz, hm2, hb2, hl, hl2]
  exact hg

/-- The third table's clause: its length and its invariant. -/
def LongOK (st : Store) (ws : List (BitVec 64)) : Prop := ws.length = LONG_WORDS ∧ LongInv st ws

theorem LongOK.zero (st : Store) : LongOK st (List.replicate LONG_WORDS 0) :=
  ⟨List.length_replicate, LongInv.replicate st _⟩

theorem LongOK.len {st : Store} {ws : List (BitVec 64)} (h : LongOK st ws) : ws.length = 18432 := h.1.trans LONG_WORDS_eq

theorem LongOK.ext {st t : Store} {ws : List (BitVec 64)} (h : LongOK st ws) (hwf : st.WF) (hx : Ext st t) : LongOK t ws :=
  ⟨h.1, h.2.ext hwf hx⟩

/-- **The kept memo tables' clause** at the store: the tables' invariants and the first two's place. -/
def TblOK (st : Store) (m : TblImg) : Prop :=
  TblInvW keptMemo keptMemoW st m.ws ∧ TblInvW keptMemo2 keptMemoW2 st m.ws2 ∧ TblGeom m ∧ LongOK st m.ws3

theorem TblOK.inv1 {st : Store} {m : TblImg} (h : TblOK st m) : TblInvW keptMemo keptMemoW st m.ws := h.1
theorem TblOK.inv2 {st : Store} {m : TblImg} (h : TblOK st m) : TblInvW keptMemo2 keptMemoW2 st m.ws2 := h.2.1
theorem TblOK.geom {st : Store} {m : TblImg} (h : TblOK st m) : TblGeom m := h.2.2.1
theorem TblOK.long {st : Store} {m : TblImg} (h : TblOK st m) : LongOK st m.ws3 := h.2.2.2

/-- Every growth of a well-formed store keeps the clause. -/
theorem TblOK.ext {st t : Store} {m : TblImg} (h : TblOK st m) (hwf : st.WF) (hx : Ext st t) : TblOK t m :=
  ⟨h.1.ext hwf hx, h.2.1.ext hwf hx, h.2.2.1, h.2.2.2.ext hwf hx⟩

/-- Zero tables in place hold the clause (the first call; every flush). -/
theorem TblOK.replicate {st : Store} {m : TblImg} {n n2 : Nat} (hw : m.ws = List.replicate n 0)
    (hw2 : m.ws2 = List.replicate n2 0) (hw3 : m.ws3 = List.replicate LONG_WORDS 0) (hg : TblGeom m) :
    TblOK st m := by
  refine ⟨?_, ?_, hg, by rw [hw3]; exact LongOK.zero st⟩
  · rw [hw]; exact TblInvW.replicate keptMemo keptMemoW st n
  · rw [hw2]; exact TblInvW.replicate keptMemo2 keptMemoW2 st n2

/-- The words zeroed in place (what the flush's zero side leaves): the same place, and the clause at any store. -/
theorem TblOK.zero (st : Store) {m : TblImg} (hg : TblGeom m) :
    TblOK st { m with
      ws := List.replicate m.ws.length 0, ws2 := List.replicate m.ws2.length 0, ws3 := List.replicate LONG_WORDS 0 } :=
  TblOK.replicate rfl rfl rfl (hg.of_same ⟨rfl, rfl, rfl, rfl, rfl, List.length_replicate, List.length_replicate⟩)

/-- One `intern2` grows a well-formed store. -/
theorem intern2_ext {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hi : st.intern2 v = some (h, st')) :
    Ext st st' := by
  rcases intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, rfl, rfl⟩
  · exact Ext.refl _
  · exact addNode2_ext hwf v

variable [XHost]

/-- The third table's access facts at the state block `S`: its bytes are writable and do not wrap, and it is 8-aligned. -/
def LongAcc (S : BitVec 64) : Prop :=
  WrOK (S + 2490368#64) 147456 ∧ S.toNat + 2490368 + 151552 ≤ 2 ^ 64 ∧ S.toNat % 8 = 0

/-- The access facts of the tag bytes and of the numbered walk's table: the two arrays are writable, there is a byte for each slot (at most
`2^21` words a table), and the walk's table is writable and in its place. -/
def TagAcc (S : BitVec 64) (m : TblImg) : Prop :=
  WrOK (S + 276828160#64) 524288 ∧ WrOK (S + 277352448#64) 262144 ∧ m.ws.length ≤ 2097152 ∧ ConLecheX86.F2.Prove.Walk.Wn.NumAcc S

/-- The kept memo tables' access facts at the state block `S`: their words writable. -/
def TblAcc (S : BitVec 64) (m : TblImg) : Prop :=
  WrOK m.base (8 * m.ws.length) ∧ WrOK m.base2 (8 * m.ws2.length) ∧ LongAcc S ∧ TagAcc S m

theorem TblAcc.num {S : BitVec 64} {m : TblImg} (h : TblAcc S m) : ConLecheX86.F2.Prove.Walk.Wn.NumAcc S := h.2.2.2.2.2.2

omit [XHost] in
/-- **What a call of a memo top level keeps of the image `g` it is given**: the place, and `inst_lr`'s entries of the second table. -/
def TblKeep (g m : TblImg) : Prop := TblSame g m ∧ LrKeep g.ws2 m.ws2

omit [XHost] in
theorem TblKeep.refl (m : TblImg) : TblKeep m m := ⟨TblSame.refl m, LrKeep.refl m.ws2⟩

omit [XHost] in
theorem TblKeep.trans {a b c : TblImg} (h1 : TblKeep a b) (h2 : TblKeep b c) : TblKeep a c :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

omit [XHost] in
/-- The second table's words unchanged. -/
theorem TblKeep.of_ws2 {a b : TblImg} (h : TblSame a b) (h2 : b.ws2 = a.ws2) : TblKeep a b :=
  ⟨h, by rw [h2]; exact LrKeep.refl _⟩

/-- **The view `V` with the kept memo table**, taken at the image `g` of the call. -/
def imT (V : Tables2) (g : TblImg) : Tables2 where
  Img := V.Img × TblImg
  cells S x := V.cells S x.1 ∗ tblCells S x.2
  ok st img x := V.ok st img x.1 ∧ TblOK st x.2 ∧ TblKeep g x.2
  acc S x := V.acc S x.1 ∧ TblAcc S x.2
  noro S x := NoRO.sepConj (V.noro S x.1) (tblCells_noro S x.2)

/-- **The same view without the number's cells**: for a caller that hands them beside (they need not hold `NumOK` there). -/
def imT0 (V : Tables2) (g : TblImg) : Tables2 where
  Img := V.Img × TblImg
  cells S x := V.cells S x.1 ∗ tblCells0 S x.2
  ok st img x := V.ok st img x.1 ∧ TblOK st x.2 ∧ TblKeep g x.2
  acc S x := V.acc S x.1 ∧ TblAcc S x.2
  noro S x := NoRO.sepConj (V.noro S x.1) (tblCells0_noro S x.2)

def imTD (V : Tables2) (g : TblImg) : Tables2 where
  Img := V.Img × TblImg
  cells S x := V.cells S x.1 ∗ tblCellsD S x.2
  ok st img x := V.ok st img x.1 ∧ TblOK st x.2 ∧ TblKeep g x.2
  acc S x := V.acc S x.1 ∧ TblAcc S x.2
  noro S x := NoRO.sepConj (V.noro S x.1) (tblCellsD_noro S x.2)

def imT0E (V : Tables2) (g : TblImg) (e : BitVec 32) : Tables2 where
  Img := V.Img × TblImg
  cells S x := V.cells S x.1 ∗ tblCellsE S x.2 e
  ok st img x := V.ok st img x.1 ∧ TblOK st x.2 ∧ TblKeep g x.2
  acc S x := V.acc S x.1 ∧ TblAcc S x.2
  noro S x := NoRO.sepConj (V.noro S x.1) (tblCellsE_noro S x.2 e)

theorem imT0E_eq (V : Tables2) (g : TblImg) (e : BitVec 32) : imT0E V g e = ConLecheX86.Hand.Kept.WkTab.doorT (imTD V g) e := by
  have h : (imT0E V g e).cells = (ConLecheX86.Hand.Kept.WkTab.doorT (imTD V g) e).cells := by
    funext S x
    exact sepConj_left_comm _ _ _
  unfold imT0E ConLecheX86.Hand.Kept.WkTab.doorT at h ⊢
  simp only at h
  congr 1

/-- **The field's access and place facts** at the state block `S`: the two tables' and the tenants'. -/
def MemAcc (S : BitVec 64) (m : TblImg) : Prop := TblAcc S m ∧ FrAcc S m.fr

omit [XHost] in
/-- **What a knot call keeps of the field**: the two tables' place and the tenants'. -/
def MemSame (a b : TblImg) : Prop := TblSame a b ∧ FrSame a.fr b.fr

omit [XHost] in
theorem MemSame.refl (m : TblImg) : MemSame m m := ⟨TblSame.refl m, FrSame.refl m.fr⟩

omit [XHost] in
theorem MemSame.trans {a b c : TblImg} (h1 : MemSame a b) (h2 : MemSame b c) : MemSame a c :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem TblAcc.same {S : BitVec 64} {a b : TblImg} (hs : TblSame a b) (h : TblAcc S a) : TblAcc S b := by
  obtain ⟨hb, -, -, -, hb2, hl, hl2⟩ := hs
  exact ⟨by rw [hb, hl]; exact h.1, by rw [hb2, hl2]; exact h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    by rw [hl]; exact h.2.2.2.2.2.1, h.num⟩

/-- The field with another second home of the pairs' table. -/
def TblImg.setHome (m : TblImg) (h : ConLecheX86.Hand.Kept.FrHome.Img) : TblImg := { m with fr := { m.fr with home := h } }

def tblNoLen (S : BitVec 64) (m : TblImg) : SepProp :=
  tblCells S m ∗ ((S + 640#64) ↦₆₄ m.zmask) ∗ ConLecheX86.Hand.Kept.FrLpu.cells S m.fr.lpu ∗ ConLecheX86.Hand.Kept.FrLx.cells S m.fr.lx ∗
    ConLecheX86.Hand.Kept.FrWsc.cells S m.fr.wsc ∗ ConLecheX86.Hand.Kept.FrLlq.cells S m.fr.llq ∗ ConLecheX86.Hand.Kept.FrPwm.cells S m.fr.pwm ∗
    ConLecheX86.Hand.Kept.FrXs.cells S m.fr.xs ∗ ConLecheX86.Hand.Kept.FrCtx.cells S m.fr.ctx ∗ ConLecheX86.Hand.Kept.FrAsk.cells S m.fr.ask ∗ ConLecheX86.Hand.Kept.FrLater.cells S m.fr.later

/-- All the field's cells but the second home's. -/
def tblNoHome (S : BitVec 64) (m : TblImg) : SepProp := ((S + 3888#64) ↦₃₂ m.fr.len) ∗ tblNoLen S m

def TblImg.setLen (m : TblImg) (w : BitVec 32) : TblImg := { m with fr := { m.fr with len := w } }

omit [XHost] in
/-- **The second home's cells apart.** -/
theorem tblAll_home (S : BitVec 64) (m : TblImg) : tblAll S m = ConLecheX86.F2.Prove.Kept.PairHome.HCells S m.fr.home ∗ tblNoHome S m := by
  show tblCells S m ∗ ((S + 640#64) ↦₆₄ m.zmask) ∗ ConLecheX86.Hand.Kept.FrLpu.cells S m.fr.lpu ∗ ConLecheX86.Hand.Kept.FrLx.cells S m.fr.lx ∗
    ConLecheX86.Hand.Kept.FrWsc.cells S m.fr.wsc ∗ ConLecheX86.Hand.Kept.FrLlq.cells S m.fr.llq ∗ ConLecheX86.Hand.Kept.FrPwm.cells S m.fr.pwm ∗
    ConLecheX86.Hand.Kept.FrXs.cells S m.fr.xs ∗ ConLecheX86.Hand.Kept.FrCtx.cells S m.fr.ctx ∗ ConLecheX86.Hand.Kept.FrAsk.cells S m.fr.ask ∗
    ConLecheX86.F2.Prove.Kept.PairHome.HCells S m.fr.home ∗ ConLecheX86.Hand.Kept.FrLater.cells S m.fr.later ∗ ((S + 3888#64) ↦₃₂ m.fr.len) = _
  unfold tblNoHome tblNoLen
  ac_rfl

omit [XHost] in
/-- Another second home in the same place is the same place. -/
theorem MemSame.setHome (m : TblImg) {h : ConLecheX86.Hand.Kept.FrHome.Img} (hb : h.base = m.fr.home.base) (hl : h.ws.length = m.fr.home.ws.length) : MemSame m (m.setHome h) :=
  ⟨TblSame.refl m, (FrSame.refl m.fr).1, (FrSame.refl m.fr).2.1, (FrSame.refl m.fr).2.2.1, (FrSame.refl m.fr).2.2.2.1, (FrSame.refl m.fr).2.2.2.2.1,
    (FrSame.refl m.fr).2.2.2.2.2.1, (FrSame.refl m.fr).2.2.2.2.2.2.1, (FrSame.refl m.fr).2.2.2.2.2.2.2.1, ⟨hb, hl⟩, rfl⟩

/-- The field with another list of the questions asked later. -/
def TblImg.setLater (m : TblImg) (l : ConLecheX86.Hand.Kept.FrLater.Img) : TblImg := { m with fr := { m.fr with later := l } }

omit [XHost] in
/-- Another list in the same room is the same place. -/
theorem MemSame.setLater (m : TblImg) {l : ConLecheX86.Hand.Kept.FrLater.Img} (hl : l.ws.length = m.fr.later.ws.length) : MemSame m (m.setLater l) :=
  ⟨TblSame.refl m, (FrSame.refl m.fr).1, (FrSame.refl m.fr).2.1, (FrSame.refl m.fr).2.2.1, (FrSame.refl m.fr).2.2.2.1, (FrSame.refl m.fr).2.2.2.2.1,
    (FrSame.refl m.fr).2.2.2.2.2.1, (FrSame.refl m.fr).2.2.2.2.2.2.1, (FrSame.refl m.fr).2.2.2.2.2.2.2.1, (FrSame.refl m.fr).2.2.2.2.2.2.2.2.1, hl⟩

omit [XHost] in
theorem MemSame.setLen (m : TblImg) (w : BitVec 32) : MemSame m (m.setLen w) := ⟨TblSame.refl m, FrSame.refl m.fr⟩

/-- A knot call keeps the access facts. -/
theorem MemAcc.same {S : BitVec 64} {a b : TblImg} (hs : MemSame a b) (h : MemAcc S a) : MemAcc S b :=
  ⟨h.1.same hs.1, FrAcc.same hs.2 h.2⟩

/-- **The kept view's clause of the field**, at the state: the tables' clause at its store with the meaning of `inst_lr`'s entries of
the second table, and the tenants'. -/
def KeptTblOK (fe : EnvV) (σ : RState) (m : TblImg) : Prop :=
  (TblOK σ.store m ∧ LrInv (ConLecheX86.Hand.Kept.LrTab.Means fe σ.store) m.ws2) ∧ FrOK fe σ m.fr

omit [XHost] in
/-- The clause says nothing of the second home. -/
theorem KeptTblOK.setHome {fe : EnvV} {σ : RState} {m : TblImg} (h : KeptTblOK fe σ m) (x : ConLecheX86.Hand.Kept.FrHome.Img) : KeptTblOK fe σ (m.setHome x) := h

omit [XHost] in
theorem KeptTblOK.setLen {fe : EnvV} {σ : RState} {m : TblImg} (h : KeptTblOK fe σ m) (w : BitVec 32) : KeptTblOK fe σ (m.setLen w) := h

omit [XHost] in
theorem KeptTblOK.tbl {fe : EnvV} {σ : RState} {m : TblImg} (h : KeptTblOK fe σ m) : TblOK σ.store m := h.1.1

omit [XHost] in
/-- A store step of the knot (a growth of the well-formed store, the environment unchanged) keeps the clause. -/
theorem KeptTblOK.ext {fe : EnvV} {σ : RState} {st' : Store} {m : TblImg} (h : KeptTblOK fe σ m)
    (hwf : σ.store.WF) (hx : Ext σ.store st') (hd : st'.decl = σ.store.decl) :
    KeptTblOK fe { σ with store := st' } m :=
  ⟨⟨TblOK.ext h.1.1 hwf hx, h.1.2.mono fun _ _ hM => hM.ext hwf hx hd⟩, FrOK.ext h.2 hwf hx hd⟩

omit [XHost] in
theorem KeptTblOK.install {fe : EnvV} {σ : RState} {m : TblImg} {c : CInfoH} (h : KeptTblOK fe σ m)
    (hn : σ.store.declOf c.cv.name = 0) (ht : TblOK (fe.base.pushConst σ.store c).1 m) :
    KeptTblOK { fe with base := (fe.base.pushConst σ.store c).2 } { σ with store := (fe.base.pushConst σ.store c).1 } m :=
  ⟨⟨ht, h.1.2.mono fun _ _ hM => hM.install hn⟩, FrOK.install h.2 hn⟩

omit [XHost] in
/-- A change of the environment view with the same base keeps the clause. -/
theorem KeptTblOK.view {fe fe' : EnvV} {σ : RState} {m : TblImg} (hb : fe'.base = fe.base) (h : KeptTblOK fe σ m) :
    KeptTblOK fe' σ m :=
  ⟨⟨h.1.1, h.1.2.mono fun _ _ hM => hM.view hb⟩, FrOK.view hb h.2⟩

omit [XHost] in
/-- An append of projection tables to the base keeps the clause. -/
theorem KeptTblOK.tables {fe : EnvV} {σ : RState} {m : TblImg} (Q : List ProjTableH) (h : KeptTblOK fe σ m) :
    KeptTblOK { fe with base := { fe.base with tables := fe.base.tables ++ Q.toArray } } σ m :=
  ⟨⟨h.1.1, h.1.2.mono fun _ _ hM => hM.tables Q⟩, FrOK.tables Q h.2⟩

omit [XHost] in
/-- A bump of the local generation keeps the clause. -/
theorem KeptTblOK.bumpLgen {fe : EnvV} {σ : RState} {m : TblImg} (h : KeptTblOK fe σ m) :
    KeptTblOK fe { σ with lgen := σ.lgen + 1 } m :=
  ⟨h.1, FrOK.bumpLgen h.2⟩

/-! ## A call of a memo top level, seen from the field -/

omit [XHost] in
/-- **The field after a call of a memo top level** that gives the two tables back as `b`: `b`'s two tables, `a`'s
tenants (the call does not touch them). -/
def instFrom (a b : TblImg) : TblImg := { b with fr := a.fr }

omit [XHost] in
theorem tblCells_instFrom (S : BitVec 64) (a b : TblImg) : tblCells S (instFrom a b) = tblCells S b := rfl

omit [XHost] in
theorem tblRest_instFrom (S : BitVec 64) {a b : TblImg} (hs : TblSame a b) :
    tblRest S (instFrom a b) = tblRest S a := by
  unfold tblRest instFrom
  rw [show b.zmask = a.zmask from hs.2.2.1]

omit [XHost] in
theorem MemSame.instFrom {a b : TblImg} (hs : TblSame a b) : MemSame a (instFrom a b) :=
  ⟨hs, FrSame.refl a.fr⟩

/-! ## The flush -/

omit [XHost] in
/-- **The field after the flush's zero side**: the two tables' words zero, the tenants' image `frZero`. -/
def zeroImg (m : TblImg) : TblImg :=
  { m with
    ws := List.replicate m.ws.length 0, ws2 := List.replicate m.ws2.length 0, ws3 := List.replicate LONG_WORDS 0,
    fr := frZero m.fr }

omit [XHost] in
/-- At the flush: the clause at the old state, the flush's facts and the head machine's words with the masks emptied give the clause
at the new state for the zeroed field. -/
theorem KeptTblOK.flush {fe fe' : EnvV} {σ σ' : RState} {m : TblImg} {P Z : Nat} (h : KeptTblOK fe σ m)
    (hk : FlushKeep σ.store σ'.store P Z) (hhm : σ'.hm = σ.hm.flush) (hs : σ'.strict = σ.strict)
    (ho : σ'.opened = []) (hw : σ'.lows = []) : KeptTblOK fe' σ' (zeroImg m) :=
  ⟨⟨TblOK.zero σ'.store h.1.1.geom, LrInv.zero _ _⟩, FrOK.flush h.2 hk hhm hs ho hw⟩

omit [XHost] in
theorem MemSame.zero (m : TblImg) : MemSame m (zeroImg m) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, List.length_replicate, List.length_replicate⟩, FrSame.zero m.fr⟩

theorem MemAcc.zero {S : BitVec 64} {m : TblImg} (h : MemAcc S m) : MemAcc S (zeroImg m) :=
  MemAcc.same (MemSame.zero m) h

/-! ## `inst_lr`'s entries of the second table -/

omit [XHost] in
/-- The tables' clause under a write of an entry of `inst_lr` in slot `q` of the second table. -/
theorem TblOK.lrWrite {st : Store} {m : TblImg} (h : TblOK st m) {ws : List (BitVec 64)} (hl : ws.length = m.ws2.length) {q : Nat}
    (hb : lrBit (ws.getD (8 * q) 0) = true)
    (hout : ∀ n, (n < 8 * q ∨ 8 * q + 8 ≤ n) → ws.getD n 0 = m.ws2.getD n 0) (s : BitVec 64) :
    TblOK st { m with slot := s, ws2 := ws } :=
  ⟨h.inv1, TblInvW.lrWrite h.inv2 hb hout, h.geom.of_same (TblSame.put m s rfl hl), h.long⟩

end ConLecheX86.F2.Prove.Kept.MemoTable
