import ConLecheX86.F2.Prove.F9.PinsC.NatOpGuardSt
import ConLecheX86.F2.Prove.F9.PinsC.NatOpGuardCode

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (stack_split wpS_open1 giveUpAt_of)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd RecAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_cons pointsToWords32RO_nil words32RO_append)

namespace ConLecheX86.F2.Prove.F9.PinsC.NatOpGuard

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.NatOpGuard
open_if_ns ConLecheX86.F2.Prove.F9.PinsC
variable [XHost]

theorem nat_op_guard_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_op_guard k) (T : Tables2)
    (hns : (natShapeC T).Meets 0 (Kraken.Labels.label! "nat_shape"))
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")) :
    (natOpGuardC T).Meets 0 (Kraken.Labels.label! "nat_op_guard") :=
  natOpGuard_meets_code (code_eq_text ▸ hk) T hns hef

end ConLecheX86.F2.Prove.F9.PinsC.NatOpGuard
