import ConLecheX86.F2.Prove.F11.G2.Ctors
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.G2.Ctors

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11.G2
open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11.Leaf
open ConLecheX86.Prove.F11.G2.Ctors
variable [XHost]

omit [XHost] in
theorem code_eq_text : ConLecheX86.Prove.F11.G2.Ctors.code = ConLecheX86.Text.F2.fn.ib_check_ctors := by rfl

variable (T : TierI)

/-- **`ib_check_ctors` meets its contract (THE RESULT).** The code the reader reads from the pinned text of
`ib_check_ctors`, placed anywhere in any host program, meets `ctorsC T nd` whenever the code at
`ib_check_sum_ctor` meets `sumC T nd`: for every model state the bytes stand for (`KRep`) and every block shape
whose header, member records and constructor records the read-only chunks hold, the call returns with M4b's
`checkBlockCtors x.mode fe fe {x.p with isProp := x.isProp} x.p.members` run from that state, or ends at a
give-up. -/
theorem ib_check_ctors_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_ctors k) (nd : Nat)
    (hsu : (sumC T nd).Meets 0 (Kraken.Labels.label! "ib_check_sum_ctor")) :
    (ctorsC T nd).Meets 0 (Kraken.Labels.label! "ib_check_ctors") :=
  ctors_meets_code T (code_eq_text ▸ hk) nd hsu

end ConLecheX86.F2.Prove.F11.G2.Ctors
