import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.CcvTierR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd)

namespace ConLecheX86.F2.Prove.F9.Arms
open_if_ns ConLecheX86.Prove.F9.Arms ConLecheX86.Prove.F9 ConLecheX86.Prove

/-- **What the answer `b` of `names_consts` says**, from the state `σ` to the state `σ'`, at the view `V`. -/
structure NcSays (C : CoreI) (K : ColdI C) (V : EnvV) (lps : List Handle) (e : Handle) (σ : DS C) (b : Bool) (σ' : DS C) : Prop where
  /-- only the core's state changed -/
  core : ∃ c, σ' = { σ with core := c }
  /-- both questions are answered yes, and the state is `cv_resolve`'s -/
  yes : b = true → K.allLPDefinedH (C.store σ.core) lps e = some true ∧ liftC C (resolveAtR C K V e) σ = .ok ((), σ')
  /-- nothing is said, and both routines answer as before the call -/
  no : b = false → K.allLPDefinedH (C.store σ'.core) lps e = K.allLPDefinedH (C.store σ.core) lps e ∧
    liftC C (resolveAtR C K V e) σ' = liftC C (resolveAtR C K V e) σ

variable [XHost]

/-- **`names_consts(rdi names, rsi e)`** over the arms' cells. -/
def namesConstsCR (A : ArmsIR) : Contract (AArgsR A LpsE) where
  pre := (allLPCR A).pre
  args := (allLPCR A).args
  post x t s := ∃∗ b : Bool, ∃∗ p : DS A.C × A.G, ⌜NcSays A.C A.K (fvxR A x) x.a.lps x.a.e x.σ b p.1 ∧ resZ b p.1 s ∧ A.Grows x.σ x.g p.1 p.2⌝ ∗
    (ACellsR A x.S x.B x.d p.1 p.2 ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))
  ends := (allLPCR A).ends
  acc := (allLPCR A).acc

namespace CcvI

/-- **`names_consts(rdi names, rsi e)`** over the tier's layout. -/
def namesConstsWR (T : CcvI) : Contract (WArgs T LpsE) where
  pre := T.allLPW.pre
  args := T.allLPW.args
  post x t s := ∃∗ b : Bool, ∃∗ p : DS T.C × T.G, ⌜NcSays T.C T.K (T.fvw x) x.a.lps x.a.e x.σ b p.1 ∧ resZ b p.1 s ∧ T.Grows x.σ x.g p.1 p.2⌝ ∗
    (T.W x.S x.B x.d p.1 p.2 ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))
  ends := T.allLPW.ends
  acc := T.allLPW.acc

end CcvI

end ConLecheX86.F2.Prove.F9.Arms
