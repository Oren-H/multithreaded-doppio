import ConLecheX86.Hand.Kept.FreeRange
import ConLecheX86.Hand.Memo.MemoTable
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Link2

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Kept.MemoTable

/-- **The kept memo tables' image**: the first table's base word, the slot word (of any value), the first table's
mask word and words, the zero side's mask word of the area, the second table's mask word, base word and words. -/
structure TblImg where
  base : BitVec 64
  slot : BitVec 64
  mask : BitVec 64
  ws : List (BitVec 64)
  zmask : BitVec 64
  mask2 : BitVec 64
  base2 : BitVec 64
  ws2 : List (BitVec 64)
  /-- the free range's tenants -/
  fr : FrImg

/-- The first table's cells at the state block `S`, with the slot word. -/
def tbl1Cells (S : BitVec 64) (m : TblImg) : SepProp :=
  ((S + 920#64) ↦₆₄ m.base) ∗ ((S + 3584#64) ↦₆₄ m.slot) ∗ ((S + 3592#64) ↦₆₄ m.mask) ∗ (m.base ↦₆₄* m.ws)

/-- The second table's cells at the state block `S`. -/
def tbl2Cells (S : BitVec 64) (m : TblImg) : SepProp :=
  ((S + 3600#64) ↦₆₄ m.mask2) ∗ ((S + 3608#64) ↦₆₄ m.base2) ∗ (m.base2 ↦₆₄* m.ws2)

/-- **The memo code's cells**: both tables'. -/
def tblCells (S : BitVec 64) (m : TblImg) : SepProp :=
  tbl1Cells S m ∗ tbl2Cells S m

theorem tblCells_noro (S : BitVec 64) (m : TblImg) : (tblCells S m).NoRO :=
  NoRO.sepConj
    (NoRO.sepConj (NoRO.pointsTo64 _ _) (NoRO.sepConj (NoRO.pointsTo64 _ _)
      (NoRO.sepConj (NoRO.pointsTo64 _ _) (NoRO.pointsToWords64 _ _))))
    (NoRO.sepConj (NoRO.pointsTo64 _ _) (NoRO.sepConj (NoRO.pointsTo64 _ _) (NoRO.pointsToWords64 _ _)))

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

/-- **The kept memo tables' clause** at the store: both tables' invariants and their place. -/
def TblOK (st : Store) (m : TblImg) : Prop :=
  TblInvW keptMemo keptMemoW st m.ws ∧ TblInvW keptMemo2 keptMemoW2 st m.ws2 ∧ TblGeom m

theorem TblOK.inv1 {st : Store} {m : TblImg} (h : TblOK st m) : TblInvW keptMemo keptMemoW st m.ws := h.1
theorem TblOK.inv2 {st : Store} {m : TblImg} (h : TblOK st m) : TblInvW keptMemo2 keptMemoW2 st m.ws2 := h.2.1
theorem TblOK.geom {st : Store} {m : TblImg} (h : TblOK st m) : TblGeom m := h.2.2

/-- Every growth of a well-formed store keeps the clause. -/
theorem TblOK.ext {st t : Store} {m : TblImg} (h : TblOK st m) (hwf : st.WF) (hx : Ext st t) : TblOK t m :=
  ⟨h.1.ext hwf hx, h.2.1.ext hwf hx, h.2.2⟩

/-- Zero tables in place hold the clause (the first call; every flush). -/
theorem TblOK.replicate {st : Store} {m : TblImg} {n n2 : Nat} (hw : m.ws = List.replicate n 0)
    (hw2 : m.ws2 = List.replicate n2 0) (hg : TblGeom m) : TblOK st m := by
  refine ⟨?_, ?_, hg⟩
  · rw [hw]; exact TblInvW.replicate keptMemo keptMemoW st n
  · rw [hw2]; exact TblInvW.replicate keptMemo2 keptMemoW2 st n2

/-- The words zeroed in place (what the flush's zero side leaves): the same place, and the clause at any store. -/
theorem TblOK.zero (st : Store) {m : TblImg} (hg : TblGeom m) :
    TblOK st { m with ws := List.replicate m.ws.length 0, ws2 := List.replicate m.ws2.length 0 } :=
  TblOK.replicate rfl rfl (hg.of_same ⟨rfl, rfl, rfl, rfl, rfl, List.length_replicate, List.length_replicate⟩)

/-- **Every masked offset is a slot inside its table**: for a slot of `2^j` bytes and a mask that is a multiple of
it with a slot's room below `8 n`, `o = h & mask` is a multiple of the slot's bytes and `o + 2^j ≤ 8 n`. -/
theorem slot_in {mask : BitVec 64} {j n : Nat} (hm : mask.toNat % 2 ^ j = 0) (hl : mask.toNat + 2 ^ j ≤ 8 * n)
    (h : BitVec 64) : (h &&& mask).toNat % 2 ^ j = 0 ∧ (h &&& mask).toNat + 2 ^ j ≤ 8 * n := by
  rw [BitVec.toNat_and]
  refine ⟨?_, ?_⟩
  · rw [Nat.and_mod_two_pow, hm, Nat.and_zero]
  · have := @Nat.and_le_right h.toNat mask.toNat
    omega

/-- **The first table**: every masked offset is a slot inside it. -/
theorem TblGeom.slot {m : TblImg} (hg : TblGeom m) (h : BitVec 64) :
    (h &&& m.mask).toNat % (8 * keptMemoW) = 0 ∧ (h &&& m.mask).toNat + 8 * keptMemoW ≤ 8 * m.ws.length :=
  slot_in (j := 5) hg.2.1 hg.2.2.1 h

/-- **The second table**: every masked offset is a slot inside it. -/
theorem TblGeom.slot2 {m : TblImg} (hg : TblGeom m) (h : BitVec 64) :
    (h &&& m.mask2).toNat % (8 * keptMemoW2) = 0 ∧ (h &&& m.mask2).toNat + 8 * keptMemoW2 ≤ 8 * m.ws2.length :=
  slot_in (j := 6) hg.2.2.2.1 hg.2.2.2.2.1 h

variable [XHost]

/-- The kept memo tables' access facts: their words writable. -/
def TblAcc (m : TblImg) : Prop := WrOK m.base (8 * m.ws.length) ∧ WrOK m.base2 (8 * m.ws2.length)

/-- **The view `V` with the kept memo table**, at the table's place `g`. -/
def imT (V : Tables2) (g : TblImg) : Tables2 where
  Img := V.Img × TblImg
  cells S x := V.cells S x.1 ∗ tblCells S x.2
  ok st img x := V.ok st img x.1 ∧ TblOK st x.2 ∧ TblSame g x.2
  acc S x := V.acc S x.1 ∧ TblAcc x.2
  noro S x := NoRO.sepConj (V.noro S x.1) (tblCells_noro S x.2)

theorem imT_cells (V : Tables2) (g : TblImg) (S : BitVec 64) (x : V.Img × TblImg) :
    (imT V g).cells S x = (V.cells S x.1 ∗ tblCells S x.2) := rfl

/-- **The field's access and place facts** at the state block `S`: the two tables' and the tenants'. -/
def MemAcc (S : BitVec 64) (m : TblImg) : Prop := TblAcc m ∧ FrAcc S m.fr

omit [XHost] in
/-- **What a knot call keeps of the field**: the two tables' place and the tenants'. -/
def MemSame (a b : TblImg) : Prop := TblSame a b ∧ FrSame a.fr b.fr

omit [XHost] in
theorem MemSame.refl (m : TblImg) : MemSame m m := ⟨TblSame.refl m, FrSame.refl m.fr⟩

omit [XHost] in
theorem MemSame.trans {a b c : TblImg} (h1 : MemSame a b) (h2 : MemSame b c) : MemSame a c :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem TblAcc.same {a b : TblImg} (hs : TblSame a b) (h : TblAcc a) : TblAcc b := by
  obtain ⟨hb, -, -, -, hb2, hl, hl2⟩ := hs
  exact ⟨by rw [hb, hl]; exact h.1, by rw [hb2, hl2]; exact h.2⟩

/-- A knot call keeps the access facts. -/
theorem MemAcc.same {S : BitVec 64} {a b : TblImg} (hs : MemSame a b) (h : MemAcc S a) : MemAcc S b :=
  ⟨h.1.same hs.1, FrAcc.same hs.2 h.2⟩

/-- **The kept view's clause of the field**, at the state: the two tables' clause at its store and the tenants'. -/
def KeptTblOK (fe : EnvV) (σ : RState) (m : TblImg) : Prop := TblOK σ.store m ∧ FrOK fe σ m.fr

omit [XHost] in
theorem KeptTblOK.tbl {fe : EnvV} {σ : RState} {m : TblImg} (h : KeptTblOK fe σ m) : TblOK σ.store m := h.1

omit [XHost] in
/-- A store step of the knot (a growth of the well-formed store, the environment unchanged) keeps the clause. -/
theorem KeptTblOK.ext {fe : EnvV} {σ : RState} {st' : Store} {m : TblImg} (h : KeptTblOK fe σ m)
    (hwf : σ.store.WF) (hx : Ext σ.store st') (hd : st'.decl = σ.store.decl) :
    KeptTblOK fe { σ with store := st' } m :=
  ⟨TblOK.ext h.1 hwf hx, FrOK.ext h.2 hwf hx hd⟩

omit [XHost] in
theorem KeptTblOK.install {fe : EnvV} {σ : RState} {m : TblImg} {c : CInfoH} (h : KeptTblOK fe σ m)
    (hn : σ.store.declOf c.cv.name = 0) (ht : TblOK (fe.base.pushConst σ.store c).1 m) :
    KeptTblOK { fe with base := (fe.base.pushConst σ.store c).2 } { σ with store := (fe.base.pushConst σ.store c).1 } m :=
  ⟨ht, FrOK.install h.2 hn⟩

omit [XHost] in
/-- A change of the environment view with the same base keeps the clause. -/
theorem KeptTblOK.view {fe fe' : EnvV} {σ : RState} {m : TblImg} (hb : fe'.base = fe.base) (h : KeptTblOK fe σ m) :
    KeptTblOK fe' σ m :=
  ⟨h.1, FrOK.view hb h.2⟩

omit [XHost] in
/-- An append of projection tables to the base keeps the clause. -/
theorem KeptTblOK.tables {fe : EnvV} {σ : RState} {m : TblImg} (Q : List ProjTableH) (h : KeptTblOK fe σ m) :
    KeptTblOK { fe with base := { fe.base with tables := fe.base.tables ++ Q.toArray } } σ m :=
  ⟨h.1, FrOK.tables Q h.2⟩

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
  { m with ws := List.replicate m.ws.length 0, ws2 := List.replicate m.ws2.length 0, fr := frZero m.fr }

omit [XHost] in
/-- At the flush: the clause at the old state and the flush's facts give the clause at the new state for the
zeroed field. -/
theorem KeptTblOK.flush {fe fe' : EnvV} {σ σ' : RState} {m : TblImg} {P Z : Nat} (h : KeptTblOK fe σ m)
    (hk : FlushKeep σ.store σ'.store P Z) : KeptTblOK fe' σ' (zeroImg m) :=
  ⟨TblOK.zero σ'.store h.1.geom, FrOK.flush h.2 hk⟩

omit [XHost] in
/-- The zero side at the old state: the zeroed field holds the clause at the same state. -/
theorem KeptTblOK.zero {fe : EnvV} {σ : RState} {m : TblImg} (h : KeptTblOK fe σ m) : KeptTblOK fe σ (zeroImg m) :=
  ⟨TblOK.zero σ.store h.1.geom, FrOK.zero h.2⟩

omit [XHost] in
theorem MemSame.zero (m : TblImg) : MemSame m (zeroImg m) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, List.length_replicate, List.length_replicate⟩, FrSame.zero m.fr⟩

theorem MemAcc.zero {S : BitVec 64} {m : TblImg} (h : MemAcc S m) : MemAcc S (zeroImg m) :=
  MemAcc.same (MemSame.zero m) h

end ConLecheX86.F2.Prove.Kept.MemoTable
