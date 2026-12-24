import ConLecheX86.Prove.F9.FlushInstTheM
import ConLecheX86.M6.PinsLinkNode

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model
open ConLecheX86.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws)
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose.OuterCap (theOuterCM)

namespace ConLecheX86.Prove.F9.FlushInst

section
variable [XHost] {O : Outer} (C : CapView O)

/-- **What every part of the flush keeps**: the promotion top does not go down, the decodes and the nodes below
the old top are kept, and `FlSemW`. `FlStoreW` without its last clause, with `FlSemW`. -/
def KeepW (σ : St) (g : DG O) (σ' : St) (g' : DG O) : Prop :=
  C.pt g.o ≤ C.pt g'.o ∧
    ConLecheX86.Link.Kept.DecKept σ.rs.store σ'.rs.store (fun h => decide (h < C.pt g.o)) ∧
    (∀ h, h < C.pt g.o → σ'.rs.store.node? h = σ.rs.store.node? h) ∧
    ConLecheX86.Prove.F9.ClCheckCap.FlSemW σ σ'

end

section
variable [XHost] (M : LMap) (F11 Front : Outer) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLaws rd room cap preB)

end

end ConLecheX86.Prove.F9.FlushInst
