import ConLecheX86.F2.Prove.F1.PsLinesCuts
import ConLecheX86.F2.Prove.F1.PsLinesTwin
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding lineStep headStep linesM streamM
open ConLecheX86.F2.Prove.F1.Lines (lineStep headStep linesM streamM)
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.F2.Prove.F1.PsLines
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsLines
variable {V : Tables2} {W : RestView} [XHost]

/-- The plain loop invariant of a state where the twin one holds. -/
theorem LoopRegsT.toPlain {room : Room} {dc : Nat} {x : LsArgs V W} {t : MachineData} {k : Nat} {p : PState}
    {q : PImg V W} {s : MachineData} (h : LoopRegsT room dc x t k p q s) : LoopRegs room dc x t k p q s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, -, h15, h16, h17, h18, h19, h20⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩

/-- The ghost's `IdKeep` of a state where the twin loop invariant holds. -/
theorem LoopRegsT.idk {room : Room} {dc : Nat} {x : LsArgs V W} {t : MachineData} {k : Nat} {p : PState}
    {q : PImg V W} {s : MachineData} (h : LoopRegsT room dc x t k p q s) :
    ConLecheX86.Prove.Twin.IdKeep x.q.ids q.ids :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The twin loop invariant from the plain one and the ghost's `IdKeep`. -/
theorem LoopRegs.toTwin {room : Room} {dc : Nat} {x : LsArgs V W} {t : MachineData} {k : Nat} {p : PState}
    {q : PImg V W} {s : MachineData} (h : LoopRegs room dc x t k p q s)
    (hidk : ConLecheX86.Prove.Twin.IdKeep x.q.ids q.ids) : LoopRegsT room dc x t k p q s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hidk, h15, h16, h17, h18, h19, h20⟩

end ConLecheX86.F2.Prove.F1.PsLines
