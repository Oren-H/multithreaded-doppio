import ConLecheX86Text.Version30
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Bridge.B11Lvl
import ConLecheX86.F2.Compose.Closed.st_mk_lsucc
import ConLecheX86.F2.Compose.Closed.st_mk_lmax
import ConLecheX86.F2.Compose.Closed.st_mk_limax
import ConLecheX86.F2.Prove.Lvl.SimpFn

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed

theorem lvl_simplify_closed [XHost] {code ro : Program} [ConLecheX86.Compose.HostOf code ro]
    (P_st_mk_lsucc : ConLecheX86.Text.Version30.fn.st_mk_lsucc <:+: code)
    (P_st_mk_lmax : ConLecheX86.Text.Version30.fn.st_mk_lmax <:+: code)
    (P_st_mk_limax : ConLecheX86.Text.Version30.fn.st_mk_limax <:+: code)
    (P_st_gen_fix : ConLecheX86.Text.Version30.fn.st_gen_fix <:+: code)
    {V : ConLecheX86.Prove.Store.Tables2} (G : ConLecheX86.F2.Compose.Bridge.B11.GenPart V)
    (hkeep : ConLecheX86.F2.Prove.Lvl.LvlC.LKeep V) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.lvl_simplify k) :
    (ConLecheX86.F2.Prove.Lvl.LvlC.simpC V).Meets 0 (Kraken.Labels.label! "lvl_simplify") := by
  obtain ⟨_, h_lsucc⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_lsucc
  obtain ⟨_, h_lmax⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_lmax
  obtain ⟨_, h_limax⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_limax
  exact ConLecheX86.F2.Prove.Lvl.Simp.lvl_simplify_meets hk
    (ConLecheX86.F2.Compose.Bridge.B11.mkLSuccVC_of_native (d := 0) G
      (st_mk_lsucc_closed (ro := ro) P_st_gen_fix h_lsucc))
    (ConLecheX86.F2.Compose.Bridge.B11.mkLMaxVC_of_native (d := 0) G
      (st_mk_lmax_closed (ro := ro) P_st_gen_fix h_lmax))
    (ConLecheX86.F2.Compose.Bridge.B11.mkLIMaxVC_of_native (d := 0) G
      (st_mk_limax_closed (ro := ro) P_st_gen_fix h_limax)) hkeep

end ConLecheX86.F2.Compose.Closed
