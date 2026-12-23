import ConLecheX86.F2.Prove.F11.Nest.Holes
import ConLecheX86Text.F2

open Kraken.X64

namespace ConLecheX86.F2.Prove.F11.Nest.HolesAtF2

open X86WP X86WP.Heap X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest

set_option maxRecDepth 1000000 in
theorem code_f2 : ConLecheX86.Text.F2.fn.ib_nest_holes =
    ConLecheX86.Prove.F11.Nest.Code.IbNestHoles.code := rfl

variable [XHost]

theorem ib_nest_holes_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_holes k) (T : TierI)
    (nd dP dM : Nat) (hnd : 48 + max (dP + 48) dM ≤ nd)
    (hal : ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hip : (ConLecheX86.F2.Prove.F11.InstPis.ipwC T dP).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with"))
    (hmf : (ConLecheX86.F2.Prove.F7.mkFVarK T.V dM).Meets 0 (Kraken.Labels.label! "st_mk_fvar")) :
    (ConLecheX86.F2.Prove.F11.Nest.holesC T nd).Meets 0 (Kraken.Labels.label! "ib_nest_holes") :=
  Proof.ib_nest_holes_meets (code_f2 ▸ hk) T nd dP dM hnd hal hip hmf

end ConLecheX86.F2.Prove.F11.Nest.HolesAtF2
