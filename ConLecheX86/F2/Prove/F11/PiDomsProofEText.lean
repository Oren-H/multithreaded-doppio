import ConLecheX86.F2.Prove.F11.PiDomsProofE
import ConLecheX86.F2.Prove.F11.PiDomsProofText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_cons words32RO_split)

namespace ConLecheX86.F2.Prove.F11.G4.PiDomsProofE

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4
open ConLecheX86.F2.Prove.F11.G4.PiDomsProof
open ConLecheX86.Prove.F11.G4T.ACallees (PdArgs PdArgs.regs pdRes pdOut)
open ConLecheX86.F2.Prove.F11.G4T.ACallees (piDomsC piDomsEC)
variable (T : TierI)
variable [XHost]

/-- **`ib_target_pi_doms_with` meets `piDomsEC T nd` (THE RESULT, the env-keeping second theorem).** The code the
reader reads from the pinned text `ib_target_pi_doms_with`, placed anywhere in any host program, meets
`piDomsC T nd`'s contract in the form `ibEC` with the exit fact `x'.env = a.x.env`: the statement of
`PiDomsProof.ib_target_pi_doms_with_meets` with the environment's image kept. Relative to `ibAllocC` at `ib_alloc`
and `Leaf.inst1IK T dI` at `inst1_m`, with `64 + dI ≤ nd`. -/
theorem ib_target_pi_doms_with_meetsE {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_target_pi_doms_with k)
    (T : TierI) (nd dI : Nat) (hnd : 64 + dI ≤ nd)
    (ha : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hi : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T dI).Meets 0 (Kraken.Labels.label! "inst1_m")) :
    (ConLecheX86.F2.Prove.F11.G4T.ACallees.piDomsEC T nd).Meets 0 (Kraken.Labels.label! "ib_target_pi_doms_with") :=
  pde_meets_code T (code_eq_text ▸ hk) hnd ha hi

end ConLecheX86.F2.Prove.F11.G4.PiDomsProofE
