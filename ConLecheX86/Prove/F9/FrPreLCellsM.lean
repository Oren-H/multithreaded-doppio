import ConLecheX86.F2.Model.Layout
import ConLecheX86.Prove.F9.FrPreLCells
import ConLecheX86.Prove.F1.PgView
import ConLecheX86.Prove.F1.ObjView
import ConLecheX86.Prove.F1.DeclView
import ConLecheX86.Prove.F1.PgTables
import ConLecheX86.Prove.F1.Desc
import ConLecheX86.Prove.F1.PsStr
import ConLecheX86.Prove.F0.LayoutSpec
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F9.ClPartsELM
import ConLecheX86.Prove.F9.ClEnvGeomM
import ConLecheX86.M1.Layout

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.Model.Layout
open ConLecheX86.Prove.F1.PgView (LImg LCells LCells_def LAcc)
open ConLecheX86.Prove.F1.Decl (DeclImg)
open ConLecheX86.Prove.F0.Layout (at' cellsAt at'_add)
open ConLecheX86.Prove.F9.ClCheck (zbytes zb_region BootOK Wof)
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Prove.F0.LayoutMap
open ConLecheX86.Prove.F9.ClCheck.ELM (mapOf)
open ConLecheX86.Prove.F9.FrPreLCells (lrecWords zb_words lrec_words cellsAt_append' toNat_at addz rd_of_wr)

namespace ConLecheX86.Prove.F9.FrPreLCellsM

/-! ## The map's numbers -/

/-! ## The ghost -/

/-- One reader area at `W' + w`: `M.cPbuf` bytes of zero words, top 0. -/
def areaOf (M : LMap) (W : BitVec 64) (w : Nat) : ConLecheX86.Prove.F1.Obj.Area :=
  ⟨at' W w, List.replicate (M.cPbuf / 8) 0#64, 0⟩

/-- **The entry image of the reader's cells** over the map: LREC zero, the stack-limit and fuel words, the three
areas empty at their bases, STRBUF zero, XSTK at its base and limit, the literal word 0, ORD zero; DECL/BLOCK `d`
(another row). -/
def wiOf (M : LMap) (W : BitVec 64) (d : DeclImg) : LImg where
  lr := [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]
  c := ⟨at' W (ConLecheX86.F2.Model.Layout.W_STACK_LO + C_STACK_SLACK), 4611686018427387904#64, areaOf M W M.listbuf, areaOf M W M.indbuf,
    areaOf M W M.rulebuf⟩
  sbase := at' W M.strbuf
  sbuf := List.replicate M.cStrbuf 0#8
  xB := at' W M.xstk
  xlim := at' W (M.xstk + M.cXstk)
  lit := 0#64
  ob := at' W M.ord
  ow := List.replicate (M.cOrd / 8) 0#64
  d := d

/-! ## The footprint -/

/-- **The single words taken** over the map, offset and value. -/
def ownWords (M : LMap) (W : BitVec 64) : List (Nat × BitVec 64) :=
  [(S_STACK_LIMIT, at' W (ConLecheX86.F2.Model.Layout.W_STACK_LO + C_STACK_SLACK)), (S_FUEL, 4611686018427387904#64),
   (S_XSTK_TOP, at' W M.xstk), (S_XSTK_LIMIT, at' W (M.xstk + M.cXstk)), (S_LIT_RES, 0#64),
   (S_LIST_BASE, at' W M.listbuf), (S_LIST_TOP, at' W M.listbuf), (S_LIST_LIMIT, at' W (M.listbuf + M.cPbuf)),
   (S_IND_BASE, at' W M.indbuf), (S_IND_TOP, at' W M.indbuf), (S_IND_LIMIT, at' W (M.indbuf + M.cPbuf)),
   (S_RULE_BASE, at' W M.rulebuf), (S_RULE_TOP, at' W M.rulebuf), (S_RULE_LIMIT, at' W (M.rulebuf + M.cPbuf)),
   (S_ORD_BASE, at' W M.ord), (S_ORD_LIMIT, at' W (M.ord + M.cOrd)), (S_STRBUF_BASE, at' W M.strbuf)] ++
  lrecWords

/-- **The bytes taken** over the map: the single words, and the six zero runs (XSTK, INDBUF, RULEBUF, LISTBUF,
STRBUF, ORD). -/
def ownCells (M : LMap) (W : BitVec 64) : SepProp :=
  cellsAt W (ownWords M W) ∗ zbytes (at' W M.xstk) M.cXstk ∗ zbytes (at' W M.indbuf) M.cPbuf ∗
    zbytes (at' W M.rulebuf) M.cPbuf ∗ zbytes (at' W M.listbuf) M.cPbuf ∗ zbytes (at' W M.strbuf) M.cStrbuf ∗
    zbytes (at' W M.ord) M.cOrd

/-! ## Zero runs as words -/

/-! ## The image's numbers -/

/-! ## The cells -/

variable [XHost]

/-! ## The image's facts -/

/-! ## The no-wrap at the call -/

end ConLecheX86.Prove.F9.FrPreLCellsM

/-! Axiom prints: bare in this commit; guarded from its build. -/
