import ConLecheX86.F2.Prove.F5c.ILPTopIdl
import ConLecheX86.F2.Prove.F5c.ILPTopWalk

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.F2.Prove.F5c (LPArgs ilpC ilpGoC ilpKC ilpGoKC)

namespace ConLecheX86.F2.Prove.F5c.ILPTop

variable [XHost]

/-- **`inst_lparams` meets `ilpPC V p`** on every host that holds the text at `k`, when `inst_lparams_go` meets
`ilpGoPC V p` and `walk_wrap` meets `wrapC`. -/
theorem ilp_meets_ofP {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ILPCode.code k)
    (hgo : (ilpGoPC V p).Meets 0 (Kraken.Labels.label! "inst_lparams_go"))
    (hw : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    (ilpPC V p).Meets 0 (Kraken.Labels.label! "inst_lparams") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts V x R ra t).runs_label (fun
    | .entry => r_entry hk x R ra t
    | .idl i => r_idl hk x R ra t i
    | .walk => r_walk hk hw x R ra t
    | .begun g ws => r_begun hk hgo x R ra t g ws) .entry rfl ⟨rfl, hdf, hargs, hacc, hal⟩ hmem

/-- **`inst_lparams` meets `ilpKC V`** (the live slots of kind 0 kept) on every host that holds the text at `k`, when
`inst_lparams_go` meets `ilpGoKC V` and `walk_wrap` meets `wrapC`. -/
theorem ilp_meets_ofK {V : Tables2} {k : Nat} (hk : XInfixAt ILPCode.code k)
    (hgo : (ilpGoKC V).Meets 0 (Kraken.Labels.label! "inst_lparams_go"))
    (hw : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    (ilpKC V).Meets 0 (Kraken.Labels.label! "inst_lparams") :=
  ilpPC_true V ▸ ilp_meets_ofP hk ((ilpGoPC_true V).symm ▸ hgo) hw

end ConLecheX86.F2.Prove.F5c.ILPTop
