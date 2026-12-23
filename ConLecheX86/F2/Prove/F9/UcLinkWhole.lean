import ConLecheX86.Prove.View.LitView
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.Prove.F9.UcLinkWhole
import ConLecheX86.F2.Prove.F9.UcBridge
import ConLecheX86.Prove.View.HFacts
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Prove.F9.Uc

/-- The memo image with another generation and another area. -/
def putW (k : ConLecheX86.F2.Prove.View.KeptW) (g : BitVec 32) (w : List (BitVec 64)) :
    ConLecheX86.F2.Prove.View.KeptW := { k with gen := g, walk := w }

end ConLecheX86.F2.Prove.F9.Uc

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept
open ConLecheX86.Prove.Walk (aWords StampsLe)
open ConLecheX86.Prove.View (hOKW hnames_of_pins)
open ConLecheX86.F2.Prove.View (KeptW keptRestW keptCellsW keptCellsW_split keptOKW keptGeomW keptAccW WholeLaws
  wholeKView)
open ConLecheX86.F2.Prove.F9.Uc.CrForm (HNames HWk)

namespace ConLecheX86.F2.Prove.F9.Uc

variable [XHost]

/-! ## The memo facts that `keptOKW` does give -/

omit [XHost] in
/-- **A memo put keeps the geometry**: every area's place and size, the walk area's length included. -/
theorem put_geom_whole (k : KeptW) (g : BitVec 32) (w : List (BitVec 64)) (hl : w.length = aWords)
    (hk : k.walk.length = aWords) : keptGeomW k (putW k g w) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (by rw [show (putW k g w).walk = w from rfl, hl, hk]),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩

/-! ## The H slots that `hOKW` does give -/

omit [XHost] in
/-- **The slots of the literal names hold the view's well-known names** (`HWk`), from `hOKW`. -/
theorem hwk_of_hOKW {fe : EnvV} {st : Store} {hs : List (BitVec 32)} (h : hOKW fe st hs) : HWk hs fe.wk :=
  fun k _ => (h.wk k).2

omit [XHost] in
/-- **What the literal flags stand on** (`HNames`), from the H area's meaning and the kept word's basis. -/
theorem hnames_of_hOKW {fe : EnvV} {st : Store} {hs : List (BitVec 32)} {lr : BitVec 64} (h : hOKW fe st hs)
    (hb : ConLecheX86.Prove.View.LitBasisWk st fe lr) : HNames st fe lr hs :=
  ⟨h.bi.1, ConLecheX86.Prove.View.namesAt_slotsOf_of_hOKW h 2, ConLecheX86.Prove.View.litBasis_of_wk h hb⟩

end ConLecheX86.F2.Prove.F9.Uc
