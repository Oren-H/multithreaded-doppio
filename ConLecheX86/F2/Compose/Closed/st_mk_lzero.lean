import ConLecheX86Text.Version29
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Store.GenMk0Full2
import ConLecheX86.F2.Prove.Store.GenFix0Proof2

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed

theorem st_mk_lzero_closed [XHost] {code ro : Program} [ConLecheX86.Compose.HostOf code ro]
    (P_st_gen_fix : ConLecheX86.Text.Version29.fn.st_gen_fix <:+: code) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version29.fn.st_mk_lzero k) :
    ConLecheX86.F2.Prove.F10.Mk0.mkLZeroC.Meets 0 (Kraken.Labels.label! "st_mk_lzero") := by
  obtain ⟨_, h_st_gen_fix⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_gen_fix
  exact ConLecheX86.F2.Prove.F10.Mk0.st_mk_lzero_meets_full_f2 hk h_st_gen_fix

end ConLecheX86.F2.Compose.Closed
