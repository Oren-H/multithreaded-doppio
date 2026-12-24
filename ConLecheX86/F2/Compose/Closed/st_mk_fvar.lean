import ConLecheX86Text.Version30
import ConLecheX86.F2.Compose.Closed.st_gen_fix
import ConLecheX86.F2.Prove.Store.GenMkFull2
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Store.GenFix0Proof2

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Mech

namespace ConLecheX86.F2.Compose.Closed

theorem st_mk_fvar_closed [XHost] {code ro : Program} [ConLecheX86.Compose.HostOf code ro]
    (P_st_gen_fix : ConLecheX86.Text.Version30.fn.st_gen_fix <:+: code) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_fvar k) :
    ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar") := by
  obtain ⟨_, h_st_gen_fix⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_gen_fix
  exact ConLecheX86.F2.Prove.Store.GenMk.st_mk_fvar_meets_f2 hk (ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 h_st_gen_fix)

end ConLecheX86.F2.Compose.Closed
