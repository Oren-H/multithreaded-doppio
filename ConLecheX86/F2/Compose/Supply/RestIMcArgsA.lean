import ConLecheX86Text.Version29
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Values.F2C3
import ConLecheX86.F2.Prove.Store.GenFix0Proof2

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Supply.RestIMcArgsA

theorem st_mk_fvar_c16 [XHost] {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ro] :
    ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar") := by
  obtain ⟨_k, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_fvar
  exact ConLecheX86.F2.Compose.Values.F2C3.st_mk_fvar_c3 (ro := ro) hk

end ConLecheX86.F2.Compose.Supply.RestIMcArgsA
