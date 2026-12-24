import ConLecheX86.Prove.F1.Apply
import ConLecheX86.Prove.F1.Line
import ConLecheX86.Prove.F1.PfNat
import ConLecheX86.Prove.F1.Lines
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.Prove.Store.HotLemmas
import X86WP.Heap.Lend

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines
open ConLeche.Frontend (ExprRec LineRec)

namespace ConLecheX86.Prove.F1.PsView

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
  keepE : ∀ {p p' : PState} {i : Nat} {r : ExprRec} {wi : Img}, ok p wi → exprEntry p i r = .ok p' → ok p' wi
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
structure PImg (V : Tables) (W : RestView) where
  img : StoreImg
  vi : V.Img
  ids : IdImg
  wi : W.Img

variable {V : Tables} {W : RestView}

/-- The image stands for the parse state `p`. -/
def POK (V : Tables) (W : RestView) (p : PState) (q : PImg V W) : Prop :=
  ImgOK p q.img q.ids ∧ V.ok p.st q.img q.vi ∧ W.ok p q.wi

variable [XHost]

/-- The access facts of the parse state's cells. -/
def PAcc (V : Tables) (W : RestView) (B S : BitVec 64) (q : PImg V W) : Prop :=
  StoreAcc B S q.img ∧ V.acc S q.vi ∧ IdAcc q.ids ∧ W.acc S q.wi

/-! ## The bytes -/

/-- The 16 bytes at `pf_nat__nil` (all 0xFF; the text's `.rodata`). -/
def nilBytes : List (BitVec 8) := List.replicate 16 0xFF#8

/-- A line at the start of `L`: it ends with an LF, and 64 more bytes follow the LF (the reader's margin). -/
def LineAt (L : List (BitVec 8)) : Prop :=
  (∃ e, L[e]? = some 0x0A#8 ∧ e + 65 ≤ L.length) ∧ L.length < 2 ^ 64

/-- The lines `ls` lie at the start of `L`, each followed by its LF, and 64 more bytes follow. -/
def LinesAt (ls : List (List UInt8)) (L : List (BitVec 8)) : Prop :=
  (∀ l ∈ ls, (10 : UInt8) ∉ l) ∧ (bytesU L).take (enc ls).length = enc ls ∧ (enc ls).length + 64 ≤ L.length ∧
    L.length < 2 ^ 64

/-! ## The line reader: `pg_line(line, first)` -/

/-! ## The line loop: `ps_lines(p, e)` -/

/-- The ghost values of `ps_lines`' call: the parse state and its image, the cursor, the lines, the bytes. -/
structure LsArgs (V : Tables) (W : RestView) where
  p : PState
  q : PImg V W
  base : BitVec 64
  ls : List (List UInt8)
  L : List (BitVec 8)

/-! ## Lean-level facts -/

end ConLecheX86.Prove.F1.PsView
