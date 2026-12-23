import ConLecheX86.Prove.F1.Desc
import ConLecheX86.Prove.F1.Blocks
import ConLecheX86.Prove.F1.ValBase
import ConLeche.Json.Text
import ConLeche.Verify.Scan.Spec.Line
import ConLecheX86.Prove.F1.LineSchema

open Kraken.X64

open X86WP.Heap X86WP.Mech
open ConLeche ConLeche.Frontend

namespace ConLecheX86.Prove.F1.Obj

open ConLecheX86.Prove.F1

/-! ## The areas -/

/-- One area of the reader: its base, its words (the whole capacity), the top as a word index. -/
structure Area where
  b : BitVec 64
  W : List (BitVec 64)
  n : Nat

/-- An area's memory and its two cells in the state block: the words, the top word `S + offTop` = `b + 8 n`, the
limit word `S + offLim` = `b + 8 |W|`. -/
def AreaCells (S : BitVec 64) (offTop offLim : Nat) (A : Area) : SepProp :=
  (A.b ↦₆₄* A.W) ∗ ((S + BitVec.ofNat 64 offTop) ↦₆₄ (A.b + BitVec.ofNat 64 (8 * A.n))) ∗
    ((S + BitVec.ofNat 64 offLim) ↦₆₄ (A.b + BitVec.ofNat 64 (8 * A.W.length)))

/-- The top lies within the words, and the area does not wrap past `2 ^ 64`. -/
def Area.OK (A : Area) : Prop := A.n ≤ A.W.length ∧ A.b.toNat + 8 * A.W.length < 2 ^ 64

/-- **An area after a callee**: the same base and capacity, the top not lower, every word below the old top kept
except at the word offsets `X`. -/
def Area.Keep (A A' : Area) (X : Nat → Prop) : Prop :=
  A'.b = A.b ∧ A'.W.length = A.W.length ∧ A.n ≤ A'.n ∧ ∀ j, j < A.n → ¬ X j → A'.W.getD j 0#64 = A.W.getD j 0#64

theorem Area.Keep.refl (A : Area) (X : Nat → Prop) : A.Keep A X := ⟨rfl, rfl, Nat.le_refl _, fun _ _ _ => rfl⟩

theorem Area.Keep.trans {A A' A'' : Area} {X : Nat → Prop} (h1 : A.Keep A' X) (h2 : A'.Keep A'' X) :
    A.Keep A'' X := by
  obtain ⟨b1, l1, n1, w1⟩ := h1
  obtain ⟨b2, l2, n2, w2⟩ := h2
  exact ⟨b2.trans b1, l2.trans l1, Nat.le_trans n1 n2, fun j hj hx => (w2 j (by omega) hx).trans (w1 j hj hx)⟩

theorem Area.Keep.mono {A A' : Area} {X Y : Nat → Prop} (h : A.Keep A' X) (hxy : ∀ j, X j → Y j) :
    A.Keep A' Y :=
  ⟨h.1, h.2.1, h.2.2.1, fun j hj hy => h.2.2.2 j hj (fun hx => hy (hxy j hx))⟩

/-! ## The objects -/

/-- An object of the inductive record, by kind. -/
inductive ObjRec where
  | ty (r : IndTypeRec)
  | ct (r : IndCtorRec)
  | rc (r : IndRecRec)
  | ru (r : RuleRec)
  | ind (ts : List IndTypeRec) (cs : List IndCtorRec) (rs : List IndRecRec)

/-- The IND object of a declaration record (`decodeInductive` gives only `.ind`). -/
def ofDecl : DeclRec → ObjRec
  | .ind ts cs rs => .ind ts cs rs
  | _ => .ind [] [] []

/-- **con-leche's decoder of the object kind `k`**. -/
def decodeK (k : Nat) (v : Json) : Except DecodeErr ObjRec :=
  if k = 1 then ObjRec.ty <$> decodeIndType v else if k = 2 then ObjRec.ct <$> decodeIndCtor v else
  if k = 3 then ObjRec.rc <$> decodeIndRec v else if k = 4 then ObjRec.ru <$> decodeRule v else
  ofDecl <$> decodeInductive v

/-- The depth of a kind's nesting: an object of rank `r` holds lists of objects of rank `< r` only. -/
def rank (k : Nat) : Nat := if k = 3 then 1 else if k = 5 then 2 else 0

/-- The block size of kind `k` in words (pi_desc.s's word +16; R0's IT/IC/IR/RU/II sizes). -/
def blockWords (k : Nat) : Nat := (Desc.tabOf k).words

/-! ## The blocks -/

/-- A list of `cnt` things at `ptr` of the area with base `b`: at a word offset `o`, `o + w * cnt` below the area's
top `n` (`w` words per element: 1 for a NAT list, the block size for an object list). -/
def ListIn (b : BitVec 64) (n w : Nat) (ptr cnt : BitVec 64) (o : Nat) : Prop :=
  ptr = b + BitVec.ofNat 64 (8 * o) ∧ o + w * cnt.toNat ≤ n

/-- A NAT-list field `(ptr, cnt)` (words `f`, `f + 1` of `IW` at block offset `o`) lies below LISTBUF's top. -/
def NatListBelow (LA : Area) (IW : List (BitVec 64)) (o f : Nat) : Prop :=
  ∃ lo, ListIn LA.b LA.n 1 (IW.getD (o + f) 0#64) (IW.getD (o + f + 1) 0#64) lo

/-- A RULE block (4 words at offset `o` of RULEBUF: seen, ctor, nfields, rhs) stands for `r`, raw ids. -/
def RuAt (RW : List (BitVec 64)) (o : Nat) (r : RuleRec) : Prop :=
  wn RW (o + 1) = r.ctor ∧ wn RW (o + 2) = r.nfields ∧ wn RW (o + 3) = r.rhs

/-- A TYPE block at `o` of INDBUF stands for `t` (raw ids), its three NAT lists below LISTBUF's top. -/
def TyBlk (LA IA : Area) (o : Nat) (t : IndTypeRec) : Prop :=
  TyAt rawR rawR LA.b LA.W IA.W o t ∧ NatListBelow LA IA.W o 1 ∧ NatListBelow LA IA.W o 3 ∧ NatListBelow LA IA.W o 8

/-- A CTOR block at `o` of INDBUF stands for `c` (raw ids), its NAT list below LISTBUF's top. -/
def CtBlk (LA IA : Area) (o : Nat) (c : IndCtorRec) : Prop :=
  CtAt rawR rawR LA.b LA.W IA.W o c ∧ NatListBelow LA IA.W o 4

def RcBlk (LA IA RA : Area) (o : Nat) (r : IndRecRec) : Prop :=
  RcAt rawR rawR LA.b LA.W IA.W o r ∧ NatListBelow LA IA.W o 1 ∧ NatListBelow LA IA.W o 5 ∧
    ∃ orr, ListIn RA.b RA.n 4 (IA.W.getD (o + 12) 0#64) (IA.W.getD (o + 13) 0#64) orr ∧
      wn IA.W (o + 13) = r.rules.length ∧ ∀ i (hi : i < r.rules.length), RuAt RA.W (orr + 4 * i) r.rules[i]

/-- An IND block at `o` of INDBUF stands for `(ts, cs, rs)`: its three object lists (words 8-9 types, 3-4 ctors,
6-7 recs) as blocks of INDBUF below its top. -/
def IndBlk (LA IA RA : Area) (o : Nat) (ts : List IndTypeRec) (cs : List IndCtorRec) (rs : List IndRecRec) :
    Prop :=
  (∃ ot, ListIn IA.b IA.n 20 (IA.W.getD (o + 8) 0#64) (IA.W.getD (o + 9) 0#64) ot ∧
    wn IA.W (o + 9) = ts.length ∧ ∀ i (hi : i < ts.length), TyBlk LA IA (ot + 20 * i) ts[i]) ∧
  (∃ oc, ListIn IA.b IA.n 10 (IA.W.getD (o + 3) 0#64) (IA.W.getD (o + 4) 0#64) oc ∧
    wn IA.W (o + 4) = cs.length ∧ ∀ i (hi : i < cs.length), CtBlk LA IA (oc + 10 * i) cs[i]) ∧
  (∃ or, ListIn IA.b IA.n 15 (IA.W.getD (o + 6) 0#64) (IA.W.getD (o + 7) 0#64) or ∧
    wn IA.W (o + 7) = rs.length ∧ ∀ i (hi : i < rs.length), RcBlk LA IA RA (or + 15 * i) rs[i])

/-- **The block of kind `k` at word offset `o` stands for the object `r`** (raw ids), every list it points to
below the areas' tops. Kinds 1, 2, 3, 5 sit in INDBUF (`IA`), kind 4 in RULEBUF (`RA`). -/
def BlockAt (k : Nat) (LA IA RA : Area) (o : Nat) : ObjRec → Prop
  | .ty t => k = 1 ∧ TyBlk LA IA o t
  | .ct c => k = 2 ∧ CtBlk LA IA o c
  | .rc r => k = 3 ∧ RcBlk LA IA RA o r
  | .ru r => k = 4 ∧ RuAt RA.W o r
  | .ind ts cs rs => k = 5 ∧ IndBlk LA IA RA o ts cs rs

/-! ## The state cells and access facts the readers share -/

/-- The ghost state of the reader's cells: the stack-limit word, the fuel word, the three areas. -/
structure Cells where
  slim : BitVec 64
  fuel : BitVec 64
  LA : Area
  IA : Area
  RA : Area

/-- **The reader's cells**: `S + 56` (the stack limit, read only), `S + 64` (the fuel), LISTBUF, INDBUF, RULEBUF
with their top and limit words. -/
def ObjCells (S : BitVec 64) (c : Cells) : SepProp :=
  ((S + 56#64) ↦₆₄ c.slim) ∗ ((S + 64#64) ↦₆₄ c.fuel) ∗ AreaCells S 760 768 c.LA ∗ AreaCells S 784 792 c.IA ∗
    AreaCells S 808 816 c.RA

/-- The three areas are well formed. -/
def Cells.OK (c : Cells) : Prop := c.LA.OK ∧ c.IA.OK ∧ c.RA.OK

/-- After a callee: the stack-limit word kept, the areas kept below their old tops except at `X` and
`Y`; LISTBUF kept below its top; the fuel word not raised (the readers only decrement `S + 64`, each
`subq $1` guarded by `jb cl_exhausted`, so on a return the new value is at most the old one). -/
def Cells.Keep (c c' : Cells) (X Y : Nat → Prop) : Prop :=
  c'.slim = c.slim ∧ c.LA.Keep c'.LA (fun _ => False) ∧ c.IA.Keep c'.IA X ∧ c.RA.Keep c'.RA Y ∧
    c'.fuel.toNat ≤ c.fuel.toNat

/-- **The fuel word is not raised** across a keep: the accessor readers use instead of a projection by position. -/
theorem Cells.Keep.fuel_le {c c' : Cells} {X Y : Nat → Prop} (h : c.Keep c' X Y) : c'.fuel.toNat ≤ c.fuel.toNat :=
  h.2.2.2.2

theorem AreaCells_def (S : BitVec 64) (offTop offLim : Nat) (A : Area) :
    AreaCells S offTop offLim A = ((A.b ↦₆₄* A.W) ∗ ((S + BitVec.ofNat 64 offTop) ↦₆₄ (A.b + BitVec.ofNat 64 (8 * A.n))) ∗
      ((S + BitVec.ofNat 64 offLim) ↦₆₄ (A.b + BitVec.ofNat 64 (8 * A.W.length)))) := by
  rw [AreaCells]

theorem ObjCells_def (S : BitVec 64) (c : Cells) :
    ObjCells S c = (((S + 56#64) ↦₆₄ c.slim) ∗ ((S + 64#64) ↦₆₄ c.fuel) ∗ AreaCells S 760 768 c.LA ∗
      AreaCells S 784 792 c.IA ∗ AreaCells S 808 816 c.RA) := by
  rw [ObjCells]

theorem BlockAt_ty (k : Nat) (LA IA RA : Area) (o : Nat) (t : IndTypeRec) :
    BlockAt k LA IA RA o (.ty t) = (k = 1 ∧ TyBlk LA IA o t) := by simp only [BlockAt]
theorem BlockAt_ct (k : Nat) (LA IA RA : Area) (o : Nat) (c : IndCtorRec) :
    BlockAt k LA IA RA o (.ct c) = (k = 2 ∧ CtBlk LA IA o c) := by simp only [BlockAt]
theorem BlockAt_rc (k : Nat) (LA IA RA : Area) (o : Nat) (r : IndRecRec) :
    BlockAt k LA IA RA o (.rc r) = (k = 3 ∧ RcBlk LA IA RA o r) := by simp only [BlockAt]
theorem BlockAt_ru (k : Nat) (LA IA RA : Area) (o : Nat) (r : RuleRec) :
    BlockAt k LA IA RA o (.ru r) = (k = 4 ∧ RuAt RA.W o r) := by simp only [BlockAt]
theorem BlockAt_ind (k : Nat) (LA IA RA : Area) (o : Nat) (ts : List IndTypeRec) (cs : List IndCtorRec) (rs : List IndRecRec) :
    BlockAt k LA IA RA o (.ind ts cs rs) = (k = 5 ∧ IndBlk LA IA RA o ts cs rs) := by simp only [BlockAt]

variable [XHost]

/-- An area's words and its two cells are accessible: the words writable, the two cells writable. -/
def Area.Acc (S : BitVec 64) (offTop : Nat) (A : Area) : Prop :=
  X86WP.WrOK A.b (8 * A.W.length) ∧ X86WP.WrOK (S + BitVec.ofNat 64 offTop) 16

/-- **The reader's access facts**: the stack-limit word readable, the fuel word and the three areas writable,
the descriptors readable. -/
def ObjAcc (S : BitVec 64) (c : Cells) : Prop :=
  X86WP.RdOK (S + 56#64) 8 ∧ X86WP.WrOK (S + 64#64) 8 ∧ Area.Acc S 760 c.LA ∧ Area.Acc S 784 c.IA ∧
    Area.Acc S 808 c.RA ∧ Desc.DescAcc

end ConLecheX86.Prove.F1.Obj
