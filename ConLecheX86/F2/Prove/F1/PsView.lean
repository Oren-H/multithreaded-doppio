import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.Prove.F1.Line
import ConLecheX86.Prove.F1.PfNat
import ConLecheX86.Prove.F1.Lines
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.Prove.Store.HotLemmas
import X86WP.Heap.Lend
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F1.PsView

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines
open ConLeche.Frontend (ExprRec LineRec)

namespace ConLecheX86.F2.Prove.F1.PsView
open_if_ns ConLecheX86.Prove.F1.PsView
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

/-! ## The parse state's image -/

/-- **The rest of the parse state**: what the general line reader touches besides the store, the store's other
tables and the id maps. A parameter: `cells` at the state block `S`, `ok` its meaning for a parse state, `acc` its
access facts; `keepE`: an expression entry (which changes only the store, growing, and the expression map) keeps
`ok`. -/
structure RestView where
  Img : Type
  cells : BitVec 64 → Img → SepProp
  ok : PState → Img → Prop
  acc : BitVec 64 → Img → Prop
  keepE : ∀ {p p' : PState} {i : Nat} {r : ExprRec} {wi : Img}, ok p wi → exprEntryF2 p i r = .ok p' → ok p' wi
  /-- The text's read-only data the general line reader and its callees read (their `.rodata` tables): one
  assertion, passed unchanged by `pg_line` and `ps_lines`, held outside `cells`. -/
  ro : SepProp
  /-- `ro` holds read-only cells only (so a caller can duplicate it, `X86WP.Heap.Lend.dup`). -/
  roPlain : X86WP.Heap.ROPlain ro
  /-- `cells` holds read-write cells only (so a caller that lends memory read-only to `pg_line` / `ps_lines` gets
  it back: `X86WP.Heap.meets_lend`). -/
  noRO : ∀ S wi, SepProp.NoRO (cells S wi)
  keep : Img → Img → Prop
  keep_refl : ∀ wi, keep wi wi
  keep_trans : ∀ {a b c : Img}, keep a b → keep b c → keep a c

/-- The image of the whole parse state. -/
structure PImg (V : Tables2) (W : RestView) where
  img : StoreImg2
  vi : V.Img
  ids : IdImg
  wi : W.Img

variable {V : Tables2} {W : RestView}

/-- The cells of the parse state at `B` (r15) and `S` (r14): the appliers' part first, `W`'s after it. -/
def PCells (V : Tables2) (W : RestView) (B S : BitVec 64) (q : PImg V W) : SepProp :=
  (StoreCells2 B S q.img ∗ (V.cells S q.vi ∗ IdCells S q.ids)) ∗ W.cells S q.wi

/-- The image stands for the parse state `p`. -/
def POK (V : Tables2) (W : RestView) (p : PState) (q : PImg V W) : Prop :=
  ImgOK p q.img q.ids ∧ V.ok p.st q.img q.vi ∧ W.ok p q.wi

variable [XHost]

/-- The access facts of the parse state's cells. -/
def PAcc (V : Tables2) (W : RestView) (B S : BitVec 64) (q : PImg V W) : Prop :=
  StoreAcc2 B S q.img ∧ V.acc S q.vi ∧ IdAcc q.ids ∧ W.acc S q.wi

/-! ## The bytes -/

/-! ## The line reader: `pg_line(line, first)` -/

/-- The ghost values of a line reader's call. -/
structure PgArgs (V : Tables2) (W : RestView) where
  p : PState
  q : PImg V W
  base : BitVec 64
  L : List (BitVec 8)
  first : Bool

/-! ## The line loop: `ps_lines(p, e)` -/

/-- The ghost values of `ps_lines`' call: the parse state and its image, the cursor, the lines, the bytes. -/
structure LsArgs (V : Tables2) (W : RestView) where
  p : PState
  q : PImg V W
  base : BitVec 64
  ls : List (List UInt8)
  L : List (BitVec 8)

/-! ## Lean-level facts -/

omit [XHost] in
theorem Grow2.trans' {a b c : StoreImg2} (h1 : Grow2 a b) (h2 : Grow2 b c) : Grow2 a c := ConLecheX86.Prove.Store.Grow2.comp h1 h2

end ConLecheX86.F2.Prove.F1.PsView
