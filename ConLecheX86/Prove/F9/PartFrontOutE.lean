import ConLecheX86.Prove.F9.ClTop

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs ClaimAcc PureAccepts callPre callPost)
open ConLecheX86.Prove.F9.Decl
open ConLecheX86.Prove.F1.Decl (DeclImg)

namespace ConLecheX86.Prove.F9.Top

variable [XHost]

/-- **`FrontOut` with `E` at the front's exit ghost**, conjoined to the pure block, last. -/
def FrontOutE (I : Iface) (E : I.G → Prop) (b pb : ByteArray) (S B lo : BitVec 64) (t : MachineData) : SepProp :=
  ∃∗ q : FrontGhost I,
    ⌜(I.P.front b pb = .ok (q.σ0, q.rs) ∧ DeclShape q.d ∧ q.os.length < 2 ^ 32 ∧ RecsV I q.d q.os q.rs q.σ0 ∧
      (∀ r ∈ q.rs, I.Live q.σ0 q.g0 r) ∧ I.LoOK q.g0 lo ∧ AccD I S B q.d ∧ RdOK q.ob (4 * q.os.length)) ∧ E q.g0⌝ ∗
    ((Cells I S B q.d q.σ0 q.g0 ∗ OrderCells S q.ob q.os) ∗ StackCells lo t)

/-- `FrontOutE` gives `FrontOut`: `E` is dropped. -/
theorem frontOutE_weak (I : Iface) (E : I.G → Prop) (b pb : ByteArray) (S B lo : BitVec 64) (t : MachineData) :
    FrontOutE I E b pb S B lo t ⊢ FrontOut I b pb S B lo t := by
  unfold FrontOutE FrontOut
  refine sepExists_elim (fun q => pure_elim (fun h => ?_))
  refine entails_trans ?_ (sepExists_intro q)
  exact Entails.pure_right h.1 (Entails.refl _)

end ConLecheX86.Prove.F9.Top
