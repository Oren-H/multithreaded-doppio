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

/-- The step of a line, the header's when `first`. -/
noncomputable def stepOf (room : Room) (first : Bool) : PState → List UInt8 → Except Exit PState :=
  if first then ConLecheX86.F2.Prove.F1.Lines.headStep room else ConLecheX86.F2.Prove.F1.Lines.lineStep room

/-- The ghost values of a line reader's call. -/
structure PgArgs (V : Tables2) (W : RestView) where
  p : PState
  q : PImg V W
  base : BitVec 64
  L : List (BitVec 8)
  first : Bool

/-- **The contract of `pg_line`** (`rdi` = the line's first byte, `esi` = 1 for the stream's first line, else 0;
`r14` = S, `r15` = B): the line at `rdi` (up to its LF, `line L`) is read by con-leche's specification and applied
(`stepOf`): the call returns with `rdx` = the next line's first byte, the result's image in memory, the store only
grown; or it ends at a give-up. -/
def pgLineC (V : Tables2) (W : RestView) (room : Room) : Contract (PgArgs V W) where
  pre x t := (x.base ↦ᵣ x.L) ∗ W.ro ∗ PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q
  args x t := t.regs.rdi.toBitVec = x.base ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.first.toNat ∧ ConLecheX86.Prove.F1.PsView.LineAt x.L ∧
    POK V W x.p x.q
  post x t _ := ∃∗ p' : PState, ∃∗ q' : PImg V W,
    ⌜stepOf room x.first x.p (line x.L) = .ok p' ∧ POK V W p' q' ∧
      PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' ∧ Grow2 x.q.img q'.img ∧ W.keep x.q.wi q'.wi⌝ ∗
    ((x.base ↦ᵣ x.L) ∗ W.ro ∗ PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec q')
  res x _ s := s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 ((line x.L).length + 1)
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK x.base x.L.length ∧ PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q

/-! ## The line loop: `ps_lines(p, e)` -/

/-- The ghost values of `ps_lines`' call: the parse state and its image, the cursor, the lines, the bytes. -/
structure LsArgs (V : Tables2) (W : RestView) where
  p : PState
  q : PImg V W
  base : BitVec 64
  ls : List (List UInt8)
  L : List (BitVec 8)

/-- **The contract of `ps_lines`** (`rdi` = p, `rsi` = e = p + the lines' byte count; `r14` = S, `r15` = B): the
lines `ls` at `[p, e)` (none of them the stream's first) are read and applied in order (`linesM`): the call returns
with the result's image in memory, the store only grown; or it ends at a give-up. The 16 bytes at `pf_nat__nil` are
lent read-only (the fast paths compare them after a nil return of `pf_nat`). -/
def psLinesC (V : Tables2) (W : RestView) (room : Room) : Contract (LsArgs V W) where
  pre x t := (x.base ↦ᵣ x.L) ∗ (PfNat.nilAddr ↦ᵣ ConLecheX86.Prove.F1.PsView.nilBytes) ∗ W.ro ∗
    PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q
  args x t := t.regs.rdi.toBitVec = x.base ∧
    t.regs.rsi.toBitVec = x.base + BitVec.ofNat 64 (enc x.ls).length ∧ ConLecheX86.Prove.F1.PsView.LinesAt x.ls x.L ∧ POK V W x.p x.q
  post x t _ := ∃∗ p' : PState, ∃∗ q' : PImg V W,
    ⌜ConLecheX86.F2.Prove.F1.Lines.linesM room x.p x.ls = .ok p' ∧ POK V W p' q' ∧
      PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' ∧ Grow2 x.q.img q'.img ∧ W.keep x.q.wi q'.wi⌝ ∗
    ((x.base ↦ᵣ x.L) ∗ (PfNat.nilAddr ↦ᵣ ConLecheX86.Prove.F1.PsView.nilBytes) ∗ W.ro ∗ PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec q')
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK x.base x.L.length ∧ RdOK PfNat.nilAddr 16 ∧
    PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q

/-! ## Lean-level facts -/

omit [XHost] in
theorem Grow2.trans' {a b c : StoreImg2} (h1 : Grow2 a b) (h2 : Grow2 b c) : Grow2 a c where
  len := h2.len.trans h1.len
  old j hj := (h2.old j (Nat.lt_of_lt_of_le hj h1.top)).trans (h1.old j hj)
  top := Nat.le_trans h1.top h2.top
  tabs := by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1.tabs
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2.tabs
    exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩

end ConLecheX86.F2.Prove.F1.PsView
