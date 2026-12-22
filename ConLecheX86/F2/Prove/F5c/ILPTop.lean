import ConLecheX86.F2.Prove.F5c.ILPTopIdl
import ConLecheX86.F2.Prove.F5c.ILPTopWalk

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.F2.Prove.F5c (LPArgs ilpC ilpGoC)

namespace ConLecheX86.F2.Prove.F5c.ILPTop

variable [XHost]

/-- **`inst_lparams` meets `ilpC V`** on every host that holds the text at `k`, when `inst_lparams_go` meets
`ilpGoC V` and `walk_wrap` meets `wrapC`. -/
theorem ilp_meets_of {V : Tables2} {k : Nat} (hk : XInfixAt ILPCode.code k)
    (hgo : (ilpGoC V).Meets 0 (Kraken.Labels.label! "inst_lparams_go"))
    (hw : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    (ilpC V).Meets 0 (Kraken.Labels.label! "inst_lparams") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts V x R ra t).runs_label (fun
    | .entry => r_entry hk x R ra t
    | .idl i => r_idl hk x R ra t i
    | .walk => r_walk hk hw x R ra t
    | .begun g ws => r_begun hk hgo x R ra t g ws) .entry rfl ⟨rfl, hdf, hargs, hacc, hal⟩ hmem

end ConLecheX86.F2.Prove.F5c.ILPTop
