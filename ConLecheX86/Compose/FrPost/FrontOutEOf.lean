import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.Prove.F9.PartFrontOutE

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.F9.Decl (Iface Cells OrderCells StackCells AccD DeclShape RecsV)
open ConLecheX86.Prove.F9.Top (FrontGhost FrontOut FrontOutE)

namespace ConLecheX86.Compose.FrPost

variable [XHost]

theorem frontOutE_of (I : Iface) (E : I.G → Prop) (b pb : ByteArray) (S B lo : BitVec 64) (t : MachineData)
    (q : FrontGhost I)
    (hpure : I.P.front b pb = .ok (q.σ0, q.rs) ∧ DeclShape q.d ∧ q.os.length < 2 ^ 32 ∧
      RecsV I q.d q.os q.rs q.σ0 ∧ (∀ r ∈ q.rs, I.Live q.σ0 q.g0 r) ∧ I.LoOK q.g0 lo ∧
      AccD I S B q.d ∧ RdOK q.ob (4 * q.os.length))
    (hE : E q.g0) :
    (Cells I S B q.d q.σ0 q.g0 ∗ OrderCells S q.ob q.os) ∗ StackCells lo t ⊢
      FrontOutE I E b pb S B lo t := by
  simp only [FrontOutE]
  exact entails_trans (pure_intro ⟨hpure, hE⟩) (fun _ hh => ⟨q, hh⟩)

end ConLecheX86.Compose.FrPost
