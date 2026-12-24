import ConLecheX86.F2.Compose.Bridge.RfvDoor
import ConLecheX86.F2.Compose.Supply.BlockWalks
import ConLecheX86Text.Version37
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Closed.walk_wrap
import ConLecheX86.F2.Prove.F11.RfvRow

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Closed

theorem ib_replace_fvars_closed [XHost] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] {code ro : Program} [ConLecheX86.Compose.HostOf code ro]
    (_P_walk_wrap : ConLecheX86.Text.F2.fn.walk_wrap <:+: code)
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.ib_replace_fvars k) (W : Tables2) (dm dd : Nat)
    (h_app : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (h_lam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (h_pi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (h_keep : TablesKeep2 W)
    (h_let : (ConLecheX86.F2.Prove.Store.mkLetVC W).Meets dm (Kraken.Labels.label! "st_mk_let"))
    (h_proj : (ConLecheX86.F2.Prove.Store.mkProjVC W).Meets dm (Kraken.Labels.label! "st_mk_proj"))
    (h_sort : (ConLecheX86.F2.Prove.Store.mkSortVC W).Meets dm (Kraken.Labels.label! "st_mk_sort"))
    (h_const : (ConLecheX86.F2.Prove.Store.mkConstVC W).Meets dm (Kraken.Labels.label! "st_mk_const"))
    (h_fvar : (ConLecheX86.F2.Prove.Store.mkFVarVC W).Meets dm (Kraken.Labels.label! "st_mk_fvar"))
    (h_lzero : (mkVC2 W (fun _ _ _ => True) (fun st _ => st.mkLZero2) [2]).Meets dm
      (Kraken.Labels.label! "st_mk_lzero"))
    (h_appN : (ConLecheX86.F2.Prove.F5.MkAppN.mkAppNC W).Meets dm (Kraken.Labels.label! "mk_app_n"))
    (h_decl : ∀ st img vi, W.ok st img vi → DeclWordOK2 st img.us)
    (h_dm : dm < 2 ^ 32) :
    ConLecheX86.F2.Compose.Bridge.RfvTwo.RfvDoor W dm dd := by
  exact ConLecheX86.F2.Compose.Bridge.RfvTwo.rfvDoor_of hk W dm
    ⟨h_app, h_lam, h_pi, h_keep, h_let, h_proj, h_sort, h_const, h_fvar, h_lzero, h_appN,
      ConLecheX86.F2.Compose.Supply.ZeroWords.bw_ok, ConLecheX86.F2.Compose.Supply.ZeroWords.look_ok, h_decl, h_dm⟩ dd

end ConLecheX86.F2.Compose.Closed
