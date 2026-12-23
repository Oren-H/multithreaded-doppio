import ConLecheX86.F2.Prove.F10.FrMainCutsC16
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.Prove.F10.FrMainREC16

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Builtin ConLecheX86.Model.Prep
open ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.F1.Lines
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.FrViewC16 ConLecheX86.F2.Prove.F1.PgView
open ConLecheX86.Prove.F1.PsView (nilBytes LineAt LinesAt)
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs biInitC BiCells NameW2)
open ConLecheX86.Prove.F10.BiInit (HCells RoCells HRel boolW)
open ConLecheX86.F2.Prove.F10.ResetIds (frResetC)
open ConLecheX86.Prove.F10.ResetIds (IdsRoom)
open ConLecheX86.F2.Prove.F10.Prep (HoistSpec nflag KeyFlags)
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.F2.Prove.F10.PrepC16 (prPrepC)
open ConLecheX86.Prove.F1 (GiveUpAt bytesU)

namespace ConLecheX86.F2.Prove.F10.FrMainC16
open_if_ns ConLecheX86.Prove.F10.FrMainC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.FrMainC16
open ConLecheX86.F2.Prove.F10.FrMain (b0 b1 b1f b2 b3 code)

variable [XHost]

/-! ## Opening a callee's post -/

/-- A callee's post of two parts: the second goes to the frame. -/
theorem fm_openL {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {A B P L F : SepProp} (h : wpS p Q E s (Satisfies (A ∗ B ∗ (P ∗ (L ∗ F))))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((P ∗ L) ∗ F))) := by
  rw [sepConj_assoc P L F]
  exact h

omit [XHost] in
/-- A stream's start has no declaration records. -/
theorem startM_decls {st : Store} {p : PState} (h : startMF2 st = .ok p) : p.decls = #[] := by
  simp only [startMF2, bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; rfl

end ConLecheX86.F2.Prove.F10.FrMainC16
