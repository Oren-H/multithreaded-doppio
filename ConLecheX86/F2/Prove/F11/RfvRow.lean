import ConLecheX86.F2.Prove.F11.RfvText
import ConLecheX86.F2.Prove.F11.RfvTop
import ConLecheX86.F2.Prove.F11.RfvGo
import ConLecheX86.F2.Prove.F11.FvAtM
import ConLecheX86.F2.Prove.F11.HoleM

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F11.Rfv.Row

open ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.Rfv

variable [XHost]

/-- **The cycle of `ib_replace_fvars`** (`ib_replace_fvars_go`, `ib_fv_map_at`, `ib_nest_hole_img`) at every
reservation `dd`. -/
theorem ib_nest_hole_img_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.ib_replace_fvars k)
    (V : Tables2) (dm : Nat) (hc : RfvCallees V dm) (dd : Nat) :
    (goC V dm dd).Meets dd (Kraken.Labels.label! "ib_replace_fvars_go") ∧
      (fvAtC V dm dd).Meets dd (Kraken.Labels.label! "ib_fv_map_at") ∧
      (holeC V dm dd).Meets dd (Kraken.Labels.label! "ib_nest_hole_img") := by
  rw [← ConLecheX86.F2.Prove.F11.RfvCode.code_eq_text] at hk
  exact ConLecheX86.F2.Prove.F11.Rfv.TopM.rfv_induct (fun dd hb =>
    have hh := ConLecheX86.F2.Prove.F11.Rfv.HoleM.hole_meets_code hk V dm dd hc hb V.noro
    ⟨ConLecheX86.F2.Prove.F11.Rfv.GoM.go_meets_code hk V dm dd hc hb, ConLecheX86.F2.Prove.F11.Rfv.FvAtM.fv_map_at_meets_code hk V dm dd hc hh, hh⟩) dd

/-- **`ib_replace_fvars`** (the top) meets `rfvTopC V dm dd` at every reservation `dd`. -/
theorem ib_replace_fvars_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.ib_replace_fvars k)
    (V : Tables2) (dm : Nat) (hc : RfvCallees V dm) (dd : Nat) :
    (rfvTopC V dm dd).Meets (dd + 32) (Kraken.Labels.label! "ib_replace_fvars") := by
  have hgo := (ib_nest_hole_img_meets hk V dm hc dd).1
  rw [← ConLecheX86.F2.Prove.F11.RfvCode.code_eq_text] at hk
  exact ConLecheX86.F2.Prove.F11.Rfv.TopM.rfv_top_meets_code hk V dm dd hc hgo

end ConLecheX86.F2.Prove.F11.Rfv.Row
