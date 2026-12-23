import ConLecheX86.F2.Prove.F11.G4.P0bCLEntry
import ConLecheX86.F2.Prove.F11.G4.P0bCLDom
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P0bCuts
open_if_ns ConLecheX86.Prove.F11.G4.P0bCuts
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P0bCuts

open_if_ns ConLecheX86.Prove.F11.G4.P0b
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P0b
open ConLecheX86.F2.Prove.F11.G4.P0bCode (code code_eq_text)

set_option linter.unusedSectionVars false

variable [XHost] (T : TierI)

/-- **`ib_close_lams` meets `closeLamsC T nd`, given its region `lams`** (the regions `entry`, `dom` proved). -/
theorem cl_meets_of {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (har : (absRangeK T nd).Meets 0 (Kraken.Labels.label! "abs_range"))
    (hRlams : ∀ (a : IArgs T ClA) (R : SepProp) (ra : Int64) (t : MachineData) (g : CG T) (acc : Handle),
      (ccuts T nd a R ra t).Region ((ConLecheX86.F2.Prove.F11.G4.P0b.closeLamsC T nd).Outcome 0 a R ra t) (.lams g acc)) :
    (ConLecheX86.F2.Prove.F11.G4.P0b.closeLamsC T nd).Meets 0 (Kraken.Labels.label! "ib_close_lams") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal', hdf, _⟩ := hcall
  exact (ccuts T nd x R ra t).runs_label
    (fun | .entry => ConLecheX86.F2.Prove.F11.G4.P0bCuts.cl_entry_pf T hk nd hal x R ra t
         | .dom g => ConLecheX86.F2.Prove.F11.G4.P0bCuts.cl_dom_pf T hk nd har x R ra t g
         | .lams g acc => hRlams x R ra t g acc)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal', hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F11.G4.P0bCuts
