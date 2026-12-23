import ConLecheX86.Prove.F1.PgViewC
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLeche.Frontend (ExprRec)

namespace ConLecheX86.F2.Prove.F1.PgView
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PgView (LImg LOKc LAccC LCellsC LCellsC_noRO LKeepC LKeepC.refl LKeepC.trans LRo
  LRo_plain litResOK_of_flags)

variable [XHost]

omit [XHost] in
/-- An expression line keeps `LOKc`. -/
theorem LOKc.keepE {cap : Nat} {p p' : PState} {i : Nat} {r : ExprRec} {wi : LImg} (hk : LOKc cap p wi)
    (he : exprEntryF2 p i r = .ok p') : LOKc cap p' wi :=
  ⟨litResOK_of_flags hk.lit (ConLecheX86.F2.Prove.F1.PgView.exprEntry_litFlags he).1
      (ConLecheX86.F2.Prove.F1.PgView.exprEntry_litFlags he).2, hk.lr, hk.areas, hk.sbuf,
    hk.cap28, hk.xle, hk.ord, hk.lw32, (ConLecheX86.F2.Prove.F1.PgView.exprEntry_names he) ▸ hk.nn0, hk.ib0,
    hk.bb64, hk.db64, hk.dcap32⟩

/-- The line reader's cells over a STRBUF of `cap` bytes, without the literal word. -/
def LCellsCR (cap : Nat) (S : BitVec 64) (wi : LImg) : SepProp :=
  LCellsR S wi ∗ ((S + 2176#64) ↦₆₄ BitVec.ofNat 64 cap)

/-- The literal word out of the line reader's cells over a STRBUF of `cap` bytes. -/
theorem LCellsC_lit (cap : Nat) (S : BitVec 64) (wi : LImg) :
    LCellsC cap S wi = (LitCell S wi.lit ∗ LCellsCR cap S wi) := by
  rw [ConLecheX86.Prove.F1.PgView.LCellsC_def, LCells_lit, LCellsCR, sepConj_assoc]

/-- **The family of the line reader's views** over a STRBUF of `cap` bytes. -/
def lineFc (cap : Nat) : RestFam where
  Img := LImg
  d wi := wi.d
  cells := LCellsC cap
  ok _ p wi := LOKc cap p wi
  acc := LAccC cap
  keepE := fun hk he => ConLecheX86.F2.Prove.F1.PgView.LOKc.keepE hk he
  ro := LRo
  roPlain := LRo_plain
  noRO := LCellsC_noRO cap
  lit wi := wi.lit
  cellsR := LCellsCR cap
  cells_lit := LCellsC_lit cap
  keep := LKeepC
  keep_refl := LKeepC.refl
  keep_trans := LKeepC.trans

theorem lineFc_cells (cap : Nat) (S : BitVec 64) (wi : LImg) : (lineFc cap).cells S wi = LCellsC cap S wi := rfl
theorem lineFc_ro (cap : Nat) : (lineFc cap).ro = LRo := rfl

/-- **The restart of `fr_main`** over the family: from the prelude's end to the input's start. -/
theorem lineFc_restart {cap : Nat} {p1 p2 : PState} {wi : LImg} (h1 : (lineFc cap).ok #[] p1 wi)
    (h2 : startMF2 p1.st = .ok p2) : (lineFc cap).ok p1.decls p2 wi :=
  ⟨litResOK_of_flags h1.lit (ConLecheX86.F2.Prove.F1.PgView.startM_litFlags h2).1
      (ConLecheX86.F2.Prove.F1.PgView.startM_litFlags h2).2, h1.lr, h1.areas, h1.sbuf, h1.cap28,
    h1.xle, h1.ord, h1.lw32, ConLecheX86.F2.Prove.F1.PgView.startM_names h2, h1.ib0, h1.bb64, h1.db64, h1.dcap32⟩

end ConLecheX86.F2.Prove.F1.PgView
