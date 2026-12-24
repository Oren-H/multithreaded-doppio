import ConLecheX86.Hand.F2.Prove.F9.NamesConstsC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd)

namespace ConLecheX86.F2.Prove.F9.Arms
open_if_ns ConLecheX86.Prove.F9.Arms ConLecheX86.Prove.F9 ConLecheX86.Prove

/-- What `eax` is at each answer. -/
def firstW : Option Bool → BitVec 32
  | some true => 1#32
  | some false => 0#32
  | none => 2#32

theorem firstW_yes {r : Option Bool} {w : BitVec 32} (h : w = firstW r) (h1 : w = 1#32) : r = some true := by
  rw [h] at h1
  match r, h1 with
  | some true, _ => rfl
  | some false, h1 => exact absurd h1 (by decide)
  | none, h1 => exact absurd h1 (by decide)

/-- **What the answer `r` of `names_first` says** of the term `e` in the store `st`: a yes or a no is the walk's. -/
def FirstSays {C : CoreI} (K : ColdI C) (st : Store) (lps : List Handle) (e : Handle) (r : Option Bool) : Prop := ∀ b, r = some b → K.allLPDefinedH st lps e = some b

variable [XHost]

/-- **`names_first(rdi names, rsi e)`** over the arms' cells. -/
def namesFirstCR (A : ArmsIR) : Contract (AArgsR A LpsE) where
  pre := (allLPCR A).pre
  args := (allLPCR A).args
  post x t s := ∃∗ r : Option Bool, ∃∗ g' : A.G, ⌜FirstSays A.K (stOR A x.σ) x.a.lps x.a.e r ∧ s.regs.rax.toBitVec.setWidth 32 = firstW r ∧ A.Grows x.σ x.g x.σ g'⌝ ∗
    (ACellsR A x.S x.B x.d x.σ g' ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))
  ends := (allLPCR A).ends
  acc := (allLPCR A).acc

namespace CcvI

/-- **`names_first(rdi names, rsi e)`** over the tier's layout. -/
def namesFirstWR (T : CcvI) : Contract (WArgs T LpsE) where
  pre := T.allLPW.pre
  args := T.allLPW.args
  post x t s := ∃∗ r : Option Bool, ∃∗ g' : T.G, ⌜FirstSays T.K (T.stW x.σ) x.a.lps x.a.e r ∧ s.regs.rax.toBitVec.setWidth 32 = firstW r ∧ T.Grows x.σ x.g x.σ g'⌝ ∗
    (T.W x.S x.B x.d x.σ g' ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))
  ends := T.allLPW.ends
  acc := T.allLPW.acc

end CcvI

end ConLecheX86.F2.Prove.F9.Arms
