import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.Nat.NatTopFull
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.CutTieC3
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Values.F3NodeC3
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Mech X86WP.Heap SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed.NatPred

open ConLecheX86.Compose (HostOf)

theorem nat_pred_closed_c3 {ro : Program} [XHost]
    [HostOf ConLecheX86.Text.Version26.code ro] (dg : Nat) (hdg : dg + 32 < 2 ^ 64) :
    ConLecheX86.F2.Prove.Nat.Node.predC.Meets (dg + 32) (Kraken.Labels.label! "nat_pred") := by
  obtain ⟨k, hk⟩ := HostOf.placed (ro := ro)
    (ConLecheX86.F2.Compose.CutTieC3.Node2_nat_succ_c3 ▸ ConLecheX86.F2.Compose.Placed3.inf3_nat_succ)
  obtain ⟨ks, h_sub⟩ := HostOf.placed (ro := ro)
    (ConLecheX86.F2.Compose.CutTieC3.Nat6_nat_sub_c3 ▸ ConLecheX86.F2.Compose.Placed3.inf3_nat_sub)
  obtain ⟨kv, h_view⟩ := HostOf.placed (ro := ro)
    (ConLecheX86.F2.Compose.CutTieC3.Node1_nat_view_c3 ▸ ConLecheX86.F2.Compose.Placed3.inf3_nat_view)
  obtain ⟨kmk, h_make⟩ := HostOf.placed (ro := ro)
    (ConLecheX86.F2.Compose.CutTieC3.Node1_nat_make_c3 ▸ ConLecheX86.F2.Compose.Placed3.inf3_nat_make)
  obtain ⟨kn, h_natlit⟩ := HostOf.placed (ro := ro)
    (ConLecheX86.F2.Compose.CutTieC3.F2GenD10_st_mk_natlit_c3 ▸
      ConLecheX86.F2.Compose.Values.F3NodeC3.inf3_st_mk_natlit_d10)
  obtain ⟨kf, h_fix⟩ := HostOf.placed (ro := ro)
    (ConLecheX86.F2.Compose.CutTieC3.F2GenD10_st_gen_fix_c3 ▸ ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix)
  obtain ⟨kb, h_bignat⟩ := HostOf.placed (ro := ro)
    (ConLecheX86.F2.Compose.CutTieC3.F2GenD10_st_mk_bignat_c3 ▸
      ConLecheX86.F2.Compose.Values.F3NodeC3.inf3_st_mk_bignat_d10)
  obtain ⟨kgv, h_var⟩ := HostOf.placed (ro := ro)
    (ConLecheX86.F2.Compose.CutTieC3.F2GenD10_st_gen_var_c3 ▸ ConLecheX86.F2.Compose.Placed3.inf3_st_gen_var)
  exact Contract.Meets.mono_room
    (ConLecheX86.F2.Prove.Nat.Top.nat_pred_meets_full hk h_sub h_view h_make h_natlit h_fix h_bignat h_var)
    (by omega) hdg

end ConLecheX86.F2.Compose.Closed.NatPred
