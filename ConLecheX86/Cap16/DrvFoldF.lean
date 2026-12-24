import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser
import ConLecheX86.Prove.F9.DeclIface
import ConLecheX86.Prove.F9.FlushIface

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc)
open ConLecheX86.Model (fold declStep Parts)
open ConLecheX86.Prove.F9.Flush (BndW BndCells FlushI LArgs)

namespace ConLecheX86.Prove.F9.Decl.Cap16Fold

/-! ## The text: five blocks, one per label (a cut sits at `drv_fold__flush` and `drv_fold__next`) -/

def b2 : Program := ⸨prog|
drv_fold__flush:
  callq cap_flush⸩

def b4 : Program := ⸨prog|
drv_fold__done:
  popq %r13
  popq %r12
  popq %rbx
  retq⸩

/-! ## The model: the fold with a flush step -/

/-- **The fold with flush steps**, from `(σ0, g0)`: `FoldF I Fl σ0 g0 rs σ g` says that the records `rs`, in
order, each through the model's `declStep` (its layout grown, `I.Grows`), with a flush step `Fl` allowed before,
between and after the records, end in `(σ, g)`. -/
inductive FoldF (I : Iface) (Fl : I.P.St → I.G → I.P.St → I.G → Prop) (σ0 : I.P.St) (g0 : I.G) :
    List I.P.Rec → I.P.St → I.G → Prop
  | nil : FoldF I Fl σ0 g0 [] σ0 g0
  | step {rs : List I.P.Rec} {σ σ' : I.P.St} {g g' : I.G} (r : I.P.Rec) :
      FoldF I Fl σ0 g0 rs σ g → declStep I.P r σ = .ok ((), σ') → I.Grows σ g σ' g' →
      FoldF I Fl σ0 g0 (rs ++ [r]) σ' g'
  | flush {rs : List I.P.Rec} {σ σ' : I.P.St} {g g' : I.G} :
      FoldF I Fl σ0 g0 rs σ g → Fl σ g σ' g' → FoldF I Fl σ0 g0 rs σ' g'

section Model

variable (I : Iface) (Fl : I.P.St → I.G → I.P.St → I.G → Prop)

/-- One more record on a prefix. -/
theorem foldF_take_succ {σ0 : I.P.St} {g0 : I.G} {rs : List I.P.Rec} {i : Nat} (hi : i < rs.length)
    {σ σ' : I.P.St} {g g' : I.G} (h1 : FoldF I Fl σ0 g0 (rs.take i) σ g)
    (h2 : declStep I.P rs[i] σ = .ok ((), σ')) (h3 : I.Grows σ g σ' g') :
    FoldF I Fl σ0 g0 (rs.take (i + 1)) σ' g' := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
  exact FoldF.step _ h1 h2 h3

end Model

/-! ## The contract -/

variable [XHost] (I : Iface) (L : FlushI I)

omit [XHost] in
/-- The view's invariant read off the loop's memory (`Iface.inv_of` after a rearrangement). -/
theorem inv_loop {S B : BitVec 64} {d : DeclImg} {σ : I.P.St} {g : I.G} {P1 P2 P3 P4 P5 P6 OC R : SepProp}
    {m : Mem 64} (h : m ⊨ P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5 ∗ P6 ∗ ((Cells I S B d σ g ∗ OC) ∗ R)) : I.Inv σ g := by
  have e : (P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5 ∗ P6 ∗ ((Cells I S B d σ g ∗ OC) ∗ R)) =
      (I.V S B σ g ∗ (P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5 ∗ P6 ∗ ((DeclCells S d ∗ OC) ∗ R))) := by
    simp only [Cells]; ac_rfl
  rw [e] at h
  exact I.inv_of S B σ g m _ h

/-- **What the fold starts from**: the tiling, where the map is the small one; and the cursor at the arena's first node, with its fact. -/
def FoldStart (S B : BitVec 64) (σ : I.P.St) (g : I.G) : Prop := ((L.bnd S B σ g).small = 0#64 ∨ L.Tiled σ g) ∧ I.cur σ = 2 ∧ I.CurOK σ g

def foldFC : Contract (DArgs I) where
  pre x t := (Cells I x.S x.B x.d x.σ0 x.g0 ∗ OrderCells x.S x.ob x.os) ∗ StackCells x.lo t
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ DeclShape x.d ∧ x.os.length < 2 ^ 32 ∧
    RecsV I x.d x.os x.rs x.σ0 ∧ (∀ r ∈ x.rs, L.LiveF x.σ0 x.g0 r) ∧ I.LoOK x.g0 x.lo ∧
    x.lo.toNat + (room + 80) ≤ t.regs.rsp.toBitVec.toNat ∧
    FoldStart I L x.S x.B x.σ0 x.g0
  post x t _ := ∃∗ p : I.P.St × I.G, ⌜FoldF I L.Fl x.σ0 x.g0 x.rs p.1 p.2⌝ ∗
    ((Cells I x.S x.B x.d p.1 p.2 ∗ OrderCells x.S x.ob x.os) ∗ StackCells x.lo t)
  ends _ t a s := GiveUpAt t a s
  acc x t := AccD I x.S x.B x.d ∧ X86WP.RdOK x.ob (4 * x.os.length) ∧ StackArea x.lo t.regs.rsp.toBitVec

/-! ## The cuts: the loop head, and the two labels after `decl_step` returns -/

/-! ## The regions -/

/-! ## The theorem -/

end ConLecheX86.Prove.F9.Decl.Cap16Fold
