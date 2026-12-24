import ConLecheX86.Hand.Kept.FrLater
import ConLecheX86.Hand.Prove.Lpu2.TopSpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Prove.Lpu (RCells tOff tWords)
open ConLecheX86.Hand.Prove.Lpu2 (R2Cells d2Off sOff sWords)
open ConLecheX86.Hand.Prove.Lpu.Top (rOff RInv)
open ConLecheX86.Hand.Prove.Lpu2.Top (RInv2)
open ConLecheX86.Hand.Kept

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesLater

/-- The first list of names with its table, the second one with the side table. -/
structure Tabs where
  D : List Handle
  dw : List (BitVec 32)
  ws : List (BitVec 64)
  D2 : List Handle
  dw2 : List (BitVec 32)
  ws2 : List (BitVec 64)

/-- What holds of them over the store. -/
def Tabs.OK (v : Tabs) (st : Store) : Prop := RInv st v.D v.dw v.ws ∧ RInv2 st v.D v.D2 v.dw2 v.ws2

/-- They have grown. -/
def Tabs.Le (v v' : Tabs) : Prop := v.D <+: v'.D ∧ v.D2 <+: v'.D2

theorem Tabs.Le.refl (v : Tabs) : v.Le v := ⟨List.prefix_refl _, List.prefix_refl _⟩

theorem Tabs.Le.trans {a b c : Tabs} (h : a.Le b) (h' : b.Le c) : a.Le c := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- The ghost of a call. -/
structure LArgs where
  S : BitVec 64
  B : BitVec 64
  st : Store
  us : List (BitVec 32)
  lim : BitVec 64
  lo : BitVec 64
  v : Tabs
  q : FrLater.Img

/-- The cells of a call at the tables `v` and the list `q`. -/
def LCells (x : LArgs) (v : Tabs) (q : FrLater.Img) (p : BitVec 64) : SepProp :=
  (X86WP.Heap.pointsToWords32 x.B x.us) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ RCells (x.S + rOff) v.D v.dw v.ws ∗ R2Cells (x.S + rOff) v.D2 v.dw2 v.ws2 ∗ FrLater.cells x.S q ∗
    memRegion x.lo (p.toNat - x.lo.toNat)

/-- What a call is given beside its registers. -/
structure LOK (x : LArgs) : Prop where
  wf : x.st.WF2
  arena : ArenaOK2 x.st x.us
  tabs : x.v.OK x.st
  later : FrLater.Holds x.st x.q
  top : (x.S + rOff).toNat + sOff.toNat + 8 * sWords ≤ 2 ^ 64
  lim : x.lo.toNat + 48 ≤ x.lim.toNat

variable [XHost]

/-- Its access. -/
def LAcc (x : LArgs) (p : BitVec 64) : Prop :=
  RdOK x.B (4 * x.us.length) ∧ RdOK (x.S + 56#64) 8 ∧ WrOK (x.S + rOff) 260 ∧ WrOK (x.S + rOff + tOff) (8 * tWords) ∧ WrOK (x.S + rOff + d2Off) 260 ∧ WrOK (x.S + rOff + sOff) (8 * sWords) ∧
    FrLater.Acc x.S x.q ∧ StackArea x.lo p

/-- **The contract of `names_replay`**: every term of the list has been asked, and the list is empty. -/
def replayC : Contract LArgs where
  pre x t := LCells x x.v x.q t.regs.rsp.toBitVec
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ LOK x ∧ x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat
  post x t _ := ∃∗ v' : Tabs, ⌜v'.OK x.st ∧ x.v.Le v'⌝ ∗ LCells x v' (FrLater.zero x.q) t.regs.rsp.toBitVec
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted"
  acc x t := LAcc x t.regs.rsp.toBitVec

end ConLecheX86.Hand.F2.Prove.Kept.NamesLater
