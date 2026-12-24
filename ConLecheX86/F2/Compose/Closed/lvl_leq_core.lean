import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version29
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Bridge.B11Gen
import ConLecheX86.F2.Compose.Bridge.B11Lvl
import ConLecheX86.F2.Compose.Bridge.B11Zero
import ConLecheX86.F2.Compose.Closed.st_mk_limax
import ConLecheX86.F2.Compose.Closed.st_mk_lmax
import ConLecheX86.F2.Compose.Closed.st_mk_lsucc
import ConLecheX86.F2.Compose.Closed.st_mk_lzero
import ConLecheX86.F2.Prove.Lvl.LeqAll
import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.F2.Prove.Lvl.SimpFn
import ConLecheX86.F2.Prove.Lvl.Subst
import ConLecheX86.F2.Prove.Lvl.SubstM
import ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq
import ConLecheX86.F2.Prove.Lvl.SubstMText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.Store (Tables2)

namespace ConLecheX86.F2.Compose.Closed

theorem lvl_leq_core_closed [XHost] {code ro : Program} [ConLecheX86.Compose.HostOf code ro]
    (P_lvl_simplify : ConLecheX86.Text.F2.fn.lvl_simplify <:+: code)
    (P_lvl_subst : ConLecheX86.Text.Version29.fn.lvl_subst_m <:+: code)
    (P_st_mk_lzero : ConLecheX86.Text.Version29.fn.st_mk_lzero <:+: code)
    (P_st_mk_lsucc : ConLecheX86.Text.Version29.fn.st_mk_lsucc <:+: code)
    (P_st_mk_lmax : ConLecheX86.Text.Version29.fn.st_mk_lmax <:+: code)
    (P_st_mk_limax : ConLecheX86.Text.Version29.fn.st_mk_limax <:+: code)
    (P_st_gen_fix : ConLecheX86.Text.Version29.fn.st_gen_fix <:+: code)
    {T : Tables2} (G : ConLecheX86.F2.Compose.Bridge.B11.GenPart T)
    (hkeep : ConLecheX86.F2.Prove.Lvl.LvlC.LKeep T) {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Lvl.Leq.leqText k) :
    (ConLecheX86.F2.Prove.Lvl.LvlC.splitC (ConLecheX86.Hand.Prove.Lvl.LlqT.llqT T)).Meets 0 (Kraken.Labels.label! "lvl_leq_split") := by
  obtain ⟨_, h_simp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_lvl_simplify
  obtain ⟨_, h_subst⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_lvl_subst
  obtain ⟨_, h_lzero⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_lzero
  obtain ⟨_, h_lsucc⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_lsucc
  obtain ⟨_, h_lmax⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_lmax
  obtain ⟨_, h_limax⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_limax
  have hsucc := ConLecheX86.F2.Compose.Bridge.B11.mkLSuccVC_of_native (d := 0) G
    (st_mk_lsucc_closed (ro := ro) P_st_gen_fix h_lsucc)
  have hmax := ConLecheX86.F2.Compose.Bridge.B11.mkLMaxVC_of_native (d := 0) G
    (st_mk_lmax_closed (ro := ro) P_st_gen_fix h_lmax)
  have himax := ConLecheX86.F2.Compose.Bridge.B11.mkLIMaxVC_of_native (d := 0) G
    (st_mk_limax_closed (ro := ro) P_st_gen_fix h_limax)
  have hzero : (ConLecheX86.F2.Prove.Lvl.Leq.mkLZeroVC T).Meets 0 (Kraken.Labels.label! "st_mk_lzero") :=
    ConLecheX86.F2.Compose.Bridge.B11.mkLZeroVC2_of_native (d := 0) G
      (st_mk_lzero_closed (ro := ro) P_st_gen_fix h_lzero)
  exact ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq.split_llq hk
    (ConLecheX86.F2.Prove.Lvl.Simp.lvl_simplify_meets h_simp hsucc hmax himax hkeep)
    (ConLecheX86.F2.Prove.Lvl.SubstM.lvl_subst_m_meets h_subst T hsucc hmax himax) hzero hsucc hmax himax

end ConLecheX86.F2.Compose.Closed
