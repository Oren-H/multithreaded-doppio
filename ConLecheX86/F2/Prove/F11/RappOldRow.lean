import ConLecheX86.F2.Prove.F11.RappOldTop
import ConLecheX86.F2.Prove.F11.RappOldGo
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F11.Rapp.Old.Row

variable [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RappsOldCode.code k) (V : Tables2) (dm : Nat) (hc : ConLecheX86.F2.Prove.F11.Rapp.Old.RappCallees V dm)
  (hph : ConLecheX86.F2.Prove.F11.Rapp.phC.Meets 0 (Kraken.Labels.label! "ib_ph_app")) (hcs : (ConLecheX86.F2.Prove.F11.Rapp.csC V).Meets (dm + 16) (Kraken.Labels.label! "ib_canon_sub"))

include hk hc hph hcs

theorem ib_replace_apps_go_b_meets (dd : Nat) : (ConLecheX86.F2.Prove.F11.Rapp.Old.rgoC V dm dd).Meets dd (Kraken.Labels.label! "ib_replace_apps_go_b") :=
  ConLecheX86.F2.Prove.F11.Rapp.Old.TopM.rapp_induct (fun dd hb => ConLecheX86.F2.Prove.F11.Rapp.Old.GoM.rgo_meets_code hk V dm dd hc hph hcs hb) dd

theorem ib_replace_apps_b_meets (dd : Nat) : (ConLecheX86.F2.Prove.F11.Rapp.Old.rappTopC V dm dd).Meets (dd + 48) (Kraken.Labels.label! "ib_replace_apps_b") :=
  ConLecheX86.F2.Prove.F11.Rapp.Old.TopM.rapp_top_meets_code hk V dm dd hc (ib_replace_apps_go_b_meets hk V dm hc hph hcs dd)

end ConLecheX86.F2.Prove.F11.Rapp.Old.Row
