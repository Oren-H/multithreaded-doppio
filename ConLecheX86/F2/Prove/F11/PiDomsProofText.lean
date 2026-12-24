import ConLecheX86.F2.Prove.F11.PiDomsProof
import ConLecheX86Text.F2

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

namespace ConLecheX86.F2.Prove.F11.G4.PiDomsProof

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4
open ConLecheX86.Prove.F11.G4T.ACallees (PdArgs PdArgs.regs pdRes pdOut)
open ConLecheX86.F2.Prove.F11.G4T.ACallees (piDomsC)

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_target_pi_doms_with := by rfl

variable (T : TierI)
variable [XHost]

theorem ib_target_pi_doms_with_meets {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_target_pi_doms_with k)
    (T : TierI) (nd dI : Nat) (hnd : 64 + dI ≤ nd)
    (ha : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hi : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T dI).Meets 0 (Kraken.Labels.label! "inst1_m")) :
    (ConLecheX86.F2.Prove.F11.G4T.ACallees.piDomsC T nd).Meets 0 (Kraken.Labels.label! "ib_target_pi_doms_with") :=
  pd_meets_code T (code_eq_text ▸ hk) hnd ha hi

end ConLecheX86.F2.Prove.F11.G4.PiDomsProof
