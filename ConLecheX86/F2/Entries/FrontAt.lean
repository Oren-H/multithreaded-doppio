import ConLecheX86.Compose.FrPost.FrontOutEOf
import ConLecheX86.Prove.F9.ClCheckCapE

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.F9.Decl (Iface Cells OrderCells StackCells AccD DeclShape RecsV)
open ConLecheX86.Prove.F9.Top (FrontGhost FrontOutE)
open ConLecheX86.Prove.F9.ClCheckCap (FrontOutRE)

namespace ConLecheX86.F2.Compose.HostT2

/-- **The front's output at the witness `q`**, with a fact `E` about the whole witness. -/
def FrontAtQ [XHost] (I : ConLecheX86.Prove.F9.Decl.Iface) (E : FrontGhost I → Prop) (b pb : ByteArray) (S B lo r : BitVec 64) (q : FrontGhost I) : SepProp :=
  ⌜(I.P.front b pb = .ok (q.σ0, q.rs) ∧ ConLecheX86.Prove.F9.Decl.DeclShape q.d ∧ q.os.length < 2 ^ 32 ∧
      ConLecheX86.Prove.F9.Decl.RecsV I q.d q.os q.rs q.σ0 ∧ (∀ r ∈ q.rs, I.Live q.σ0 q.g0 r) ∧ I.LoOK q.g0 lo ∧
      ConLecheX86.Prove.F9.Decl.AccD I S B q.d ∧ RdOK q.ob (4 * q.os.length)) ∧ E q⌝ ∗
    ((ConLecheX86.Prove.F9.Decl.Cells I S B q.d q.σ0 q.g0 ∗ ConLecheX86.Prove.F9.Decl.OrderCells S q.ob q.os) ∗
      memRegion lo (r.toNat - lo.toNat))

end ConLecheX86.F2.Compose.HostT2

namespace ConLecheX86.F2.Entries

open ConLecheX86.F2.Compose.HostT2 (FrontAtQ)

variable [XHost]

/-- `FrontOutRE` with a fact about the whole ghost. -/
def FrontOutRQ (I : Iface) (Q : FrontGhost I → Prop) (b pb : ByteArray) (S B lo r : BitVec 64) : SepProp :=
  ∃∗ q : FrontGhost I, FrontAtQ I Q b pb S B lo r q

/-- `FrontOutE` with a fact about the whole ghost. -/
def FrontOutQ (I : Iface) (Q : FrontGhost I → Prop) (b pb : ByteArray) (S B lo : BitVec 64) (t : MachineData) : SepProp :=
  FrontOutRQ I Q b pb S B lo t.regs.rsp.toBitVec

/-- **At a chosen ghost**: the form of `Compose.FrPost.frontOutE_of`. -/
theorem frontOutQ_of (I : Iface) (Q : FrontGhost I → Prop) (b pb : ByteArray) (S B lo : BitVec 64) (t : MachineData) (q : FrontGhost I)
    (hpure : I.P.front b pb = .ok (q.σ0, q.rs) ∧ DeclShape q.d ∧ q.os.length < 2 ^ 32 ∧ RecsV I q.d q.os q.rs q.σ0 ∧ (∀ r ∈ q.rs, I.Live q.σ0 q.g0 r) ∧ I.LoOK q.g0 lo ∧
      AccD I S B q.d ∧ RdOK q.ob (4 * q.os.length))
    (hQ : Q q) : (Cells I S B q.d q.σ0 q.g0 ∗ OrderCells S q.ob q.os) ∗ StackCells lo t ⊢ FrontOutQ I Q b pb S B lo t := by
  simp only [FrontOutQ, FrontOutRQ, FrontAtQ]
  exact entails_trans (pure_intro ⟨hpure, hQ⟩) (fun _ hh => ⟨q, hh⟩)

end ConLecheX86.F2.Entries
