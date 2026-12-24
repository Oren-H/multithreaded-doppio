import ConLecheX86.Compose.FrPost.FrMainBlockJ
import ConLecheX86.Compose.Bridge.FrPreSplit12J
import ConLecheX86.Compose.ValueFamilyM

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Lof)
open ConLecheX86.Prove.F9.ClCheck.ELM (ElOK mapOf)
open ConLecheX86.Prove.F9.Decl (Iface Cells OrderCells StackCells AccD DeclShape RecsV)
open ConLecheX86.Prove.F9.Top (FrontGhost FrontOut)

namespace ConLecheX86.Compose.FrPost.FrMainPinJ5

variable [XHost]

/-- **`FrontOut`'s pure block** at an interface and a ghost (the conjunction `FrontOut` and `Absorb.absorb`
spell out). -/
def FrontPure (I : Iface) (b pb : ByteArray) (S B lo : BitVec 64) (q : FrontGhost I) : Prop :=
  I.P.front b pb = .ok (q.σ0, q.rs) ∧ DeclShape q.d ∧ q.os.length < 2 ^ 32 ∧ RecsV I q.d q.os q.rs q.σ0 ∧
    (∀ r ∈ q.rs, I.Live q.σ0 q.g0 r) ∧ I.LoOK q.g0 lo ∧ AccD I S B q.d ∧ RdOK q.ob (4 * q.os.length)

end ConLecheX86.Compose.FrPost.FrMainPinJ5

/-! ## The axioms of what this file adds -/
