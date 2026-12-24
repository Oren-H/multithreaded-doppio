import ConLecheX86Text.Version26
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Store.GenMkFull2
import ConLecheX86.F2.Prove.Store.GenFix0Proof2

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed

theorem st_mk_const_closed [XHost] {code ro : Program} [ConLecheX86.Compose.HostOf code ro]
    (P_st_gen_fix : ConLecheX86.Text.Version26.fn.st_gen_fix <:+: code) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_const k) :
    ConLecheX86.F2.Prove.Store.MkConst.mkConstC.Meets 0 (Kraken.Labels.label! "st_mk_const") := by
  obtain ⟨_, h_st_gen_fix⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_gen_fix
  exact ConLecheX86.F2.Prove.Store.GenMk.st_mk_const_meets_d10 hk h_st_gen_fix

end ConLecheX86.F2.Compose.Closed
