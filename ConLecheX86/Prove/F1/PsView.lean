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

/-- The cells of the parse state at `B` (r15) and `S` (r14): the appliers' part first, `W`'s after it. -/
def PCells (V : Tables) (W : RestView) (B S : BitVec 64) (q : PImg V W) : SepProp :=
  (StoreCells B S q.img ∗ (V.cells S q.vi ∗ IdCells S q.ids)) ∗ W.cells S q.wi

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

/-- The step of a line, the header's when `first`. -/
def stepOf (room : Room) (first : Bool) : PState → List UInt8 → Except Exit PState :=
  if first then headStep room else lineStep room

/-- The ghost values of a line reader's call. -/
structure PgArgs (V : Tables) (W : RestView) where
  p : PState
  q : PImg V W
  base : BitVec 64
  L : List (BitVec 8)
  first : Bool

/-- **The contract of `pg_line`** (`rdi` = the line's first byte, `esi` = 1 for the stream's first line, else 0;
`r14` = S, `r15` = B): the line at `rdi` (up to its LF, `line L`) is read by con-leche's specification and applied
(`stepOf`): the call returns with `rdx` = the next line's first byte, the result's image in memory, the store only
grown; or it ends at a give-up. -/
def pgLineC (V : Tables) (W : RestView) (room : Room) : Contract (PgArgs V W) where
  pre x t := (x.base ↦ᵣ x.L) ∗ W.ro ∗ PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q
  args x t := t.regs.rdi.toBitVec = x.base ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.first.toNat ∧ LineAt x.L ∧
    POK V W x.p x.q
  post x t _ := ∃∗ p' : PState, ∃∗ q' : PImg V W,
    ⌜stepOf room x.first x.p (line x.L) = .ok p' ∧ POK V W p' q' ∧
      PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' ∧ Grow x.q.img q'.img ∧ W.keep x.q.wi q'.wi⌝ ∗
    ((x.base ↦ᵣ x.L) ∗ W.ro ∗ PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec q')
  res x _ s := s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 ((line x.L).length + 1)
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK x.base x.L.length ∧ PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q

/-! ## The line loop: `ps_lines(p, e)` -/

/-- The ghost values of `ps_lines`' call: the parse state and its image, the cursor, the lines, the bytes. -/
structure LsArgs (V : Tables) (W : RestView) where
  p : PState
  q : PImg V W
  base : BitVec 64
  ls : List (List UInt8)
  L : List (BitVec 8)

/-- **The contract of `ps_lines`** (`rdi` = p, `rsi` = e = p + the lines' byte count; `r14` = S, `r15` = B): the
lines `ls` at `[p, e)` (none of them the stream's first) are read and applied in order (`linesM`): the call returns
with the result's image in memory, the store only grown; or it ends at a give-up. The 16 bytes at `pf_nat__nil` are
lent read-only (the fast paths compare them after a nil return of `pf_nat`). -/
def psLinesC (V : Tables) (W : RestView) (room : Room) : Contract (LsArgs V W) where
  pre x t := (x.base ↦ᵣ x.L) ∗ (PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗
    PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q
  args x t := t.regs.rdi.toBitVec = x.base ∧
    t.regs.rsi.toBitVec = x.base + BitVec.ofNat 64 (enc x.ls).length ∧ LinesAt x.ls x.L ∧ POK V W x.p x.q
  post x t _ := ∃∗ p' : PState, ∃∗ q' : PImg V W,
    ⌜linesM room x.p x.ls = .ok p' ∧ POK V W p' q' ∧
      PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' ∧ Grow x.q.img q'.img ∧ W.keep x.q.wi q'.wi⌝ ∗
    ((x.base ↦ᵣ x.L) ∗ (PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗ PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec q')
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK x.base x.L.length ∧ RdOK PfNat.nilAddr 16 ∧
    PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q

/-! ## Lean-level facts -/

end ConLecheX86.Prove.F1.PsView
