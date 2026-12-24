import ConLecheX86.F2.Prove.F11.RappTop
import ConLecheX86.F2.Prove.F11.RappGo
import ConLecheX86.F2.Prove.F11.PhCsM
import ConLecheX86.F2.Prove.F11.PhCsMPh
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.RappsCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F11.Rapp.Row

variable [XHost]

/-- **`ib_replace_apps_go`** meets `rgoC V dm dd` at every reservation `dd`. -/
theorem ib_replace_apps_go_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_replace_apps k)
    (V : Tables2) (dm : Nat) (hc : ConLecheX86.F2.Prove.F11.Rapp.RappCallees V dm) (dd : Nat) :
    (ConLecheX86.F2.Prove.F11.Rapp.rgoC V dm dd).Meets dd (Kraken.Labels.label! "ib_replace_apps_go") := by
  rw [← ConLecheX86.F2.Prove.F11.RappsCode.code_eq_text] at hk
  exact ConLecheX86.F2.Prove.F11.Rapp.TopM.rapp_induct (fun dd hb =>
    ConLecheX86.F2.Prove.F11.Rapp.GoM.rgo_meets_code hk V dm dd hc
      (ConLecheX86.F2.Prove.F11.Rapp.PhCsM.ph_app_meets_code hk)
      (ConLecheX86.F2.Prove.F11.Rapp.PhCsM.canon_sub_meets_code hk V dm hc) hb) dd

/-- **`ib_replace_apps`** (the top) meets `rappTopC V dm dd` at every reservation `dd`. -/
theorem ib_replace_apps_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_replace_apps k)
    (V : Tables2) (dm : Nat) (hc : ConLecheX86.F2.Prove.F11.Rapp.RappCallees V dm) (dd : Nat) :
    (ConLecheX86.F2.Prove.F11.Rapp.rappTopC V dm dd).Meets (dd + 48) (Kraken.Labels.label! "ib_replace_apps") := by
  have hgo := ib_replace_apps_go_meets hk V dm hc dd
  rw [← ConLecheX86.F2.Prove.F11.RappsCode.code_eq_text] at hk
  exact ConLecheX86.F2.Prove.F11.Rapp.TopM.rapp_top_meets_code hk V dm dd hc hgo

end ConLecheX86.F2.Prove.F11.Rapp.Row
