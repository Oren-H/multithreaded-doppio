import ConLecheX86.Prove.F1.PgView

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLeche.Frontend (ExprRec)

namespace ConLecheX86.Prove.F1.PgView

variable [XHost]

/-- **The cells** over a STRBUF of `cap` bytes: `LCells` and the word `S_STRBUF_BYTES` (`S + 2176`) holding `cap`. -/
def LCellsC (cap : Nat) (S : BitVec 64) (wi : LImg) : SepProp :=
  LCells S wi ∗ ((S + 2176#64) ↦₆₄ BitVec.ofNat 64 cap)

omit [XHost] in
theorem LCellsC_def (cap : Nat) (S : BitVec 64) (wi : LImg) :
    LCellsC cap S wi = (LCells S wi ∗ ((S + 2176#64) ↦₆₄ BitVec.ofNat 64 cap)) := by rw [LCellsC]

omit [XHost] in
theorem LCellsC_noRO (cap : Nat) (S : BitVec 64) (wi : LImg) : SepProp.NoRO (LCellsC cap S wi) := by
  rw [LCellsC_def]
  exact .sepConj (LCells_noRO S wi) (.pointsTo64 _ _)

/-- **The facts of the image** over a STRBUF of `cap` bytes: `LOK`'s, with STRBUF `cap` bytes and `cap ≤ 2^28`. -/
structure LOKc (cap : Nat) (p : PState) (wi : LImg) : Prop where
  lit : LitResOK p.st wi.lit
  lr : wi.lr.length = 12
  areas : wi.c.OK
  sbuf : wi.sbuf.length = cap
  cap28 : cap ≤ 2 ^ 28
  xle : wi.xB.toNat ≤ wi.xlim.toNat
  ord : wi.ob.toNat + 8 * wi.ow.length < 2 ^ 64
  lw32 : wi.c.LA.W.length < 2 ^ 32
  nn0 : 0 < p.names.size
  ib0 : 0 < wi.c.IA.b.toNat
  bb64 : wi.d.bb.toNat + 8 * wi.d.bcap < 2 ^ 64
  db64 : wi.d.db.toNat + 32 * wi.d.cap < 2 ^ 64
  dcap32 : wi.d.cap < 2 ^ 32

omit [XHost] in
/-- `LOK` is `LOKc` at `2^28`. -/
theorem LOK.toC {p : PState} {wi : LImg} (h : LOK p wi) : LOKc (2 ^ 28) p wi :=
  ⟨h.lit, h.lr, h.areas, h.sbuf, Nat.le_refl _, h.xle, h.ord, h.lw32, h.nn0, h.ib0, h.bb64, h.db64, h.dcap32⟩

omit [XHost] in
theorem LOKc.toLOK {p : PState} {wi : LImg} (h : LOKc (2 ^ 28) p wi) : LOK p wi :=
  ⟨h.lit, h.lr, h.areas, h.sbuf, h.xle, h.ord, h.lw32, h.nn0, h.ib0, h.bb64, h.db64, h.dcap32⟩

omit [XHost] in
/-- An expression line keeps `LOKc`. -/
theorem LOKc.keepE {cap : Nat} {p p' : PState} {i : Nat} {r : ExprRec} {wi : LImg} (hk : LOKc cap p wi)
    (he : exprEntry p i r = .ok p') : LOKc cap p' wi :=
  ⟨litResOK_of_flags hk.lit (exprEntry_litFlags he).1 (exprEntry_litFlags he).2, hk.lr, hk.areas, hk.sbuf,
    hk.cap28, hk.xle, hk.ord, hk.lw32, (exprEntry_names he) ▸ hk.nn0, hk.ib0, hk.bb64, hk.db64, hk.dcap32⟩

/-- **The access facts** over a STRBUF of `cap` bytes: `LAcc`'s, with STRBUF's span `cap` bytes. -/
def LAccC (cap : Nat) (S : BitVec 64) (wi : LImg) : Prop :=
  WrOK S 4096 ∧ Obj.ObjAcc S wi.c ∧ WrOK wi.sbase cap ∧ WrOK wi.xB wi.xcap ∧ WrOK wi.ob (8 * wi.ow.length) ∧
    PgTables.TabAcc ∧ RdOK PsStr.clsAddr 512

/-- `LAcc` gives `LAccC` at every `cap ≤ 2^28` (STRBUF's span shrinks). -/
theorem LAcc.toC {cap : Nat} {S : BitVec 64} {wi : LImg} (h : LAcc S wi) (hc : cap ≤ 2 ^ 28) :
    LAccC cap S wi :=
  ⟨h.1, h.2.1, fun j hj => h.2.2.1 j (by omega), h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- The word `S_STRBUF_BYTES` (`S + 2176`) is readable: it lies in the state block. -/
theorem LAccC.rd_strbytes {cap : Nat} {S : BitVec 64} {wi : LImg} (h : LAccC cap S wi) :
    RdOK (S + 2176#64) 8 := fun j hj => XHost.wr_rd _ ((h.1.sub 2176 8 (by omega)) j hj)

omit [XHost] in
/-- **What the capped line reader keeps**: `LKeep`, DECL's two capacities, the words `S + 1096` (records) and `S + 1128`, which only `entry_layout` stores, and
the explicit stack's top and limit, the words `S + 680` and `S + 688`: the reader takes no lasting room there. -/
def LKeepC (wi wi' : LImg) : Prop :=
  LKeep wi wi' ∧ wi'.d.cap = wi.d.cap ∧ wi'.d.bcap = wi.d.bcap ∧ wi'.xB = wi.xB ∧ wi'.xlim = wi.xlim

omit [XHost] in
theorem LKeepC.refl (wi : LImg) : LKeepC wi wi := ⟨LKeep.refl wi, rfl, rfl, rfl, rfl⟩

omit [XHost] in
theorem LKeepC.trans {a b c : LImg} (h1 : LKeepC a b) (h2 : LKeepC b c) : LKeepC a c :=
  ⟨LKeep.trans h1.1 h2.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.trans h1.2.2.2.2⟩

/-- **The family of the line reader's views** over a STRBUF of `cap` bytes. -/
def lineFc (cap : Nat) : RestFam where
  Img := LImg
  d wi := wi.d
  cells := LCellsC cap
  ok _ p wi := LOKc cap p wi
  acc := LAccC cap
  keepE := fun hk he => LOKc.keepE hk he
  ro := LRo
  roPlain := LRo_plain
  noRO := LCellsC_noRO cap
  keep := LKeepC
  keep_refl := LKeepC.refl
  keep_trans := LKeepC.trans

theorem lineFc_cells (cap : Nat) (S : BitVec 64) (wi : LImg) : (lineFc cap).cells S wi = LCellsC cap S wi := rfl
theorem lineFc_ro (cap : Nat) : (lineFc cap).ro = LRo := rfl

end ConLecheX86.Prove.F1.PgView
