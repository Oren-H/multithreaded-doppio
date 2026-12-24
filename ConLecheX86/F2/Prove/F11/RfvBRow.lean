import ConLecheX86.F2.Prove.F11.RfvBTop
import ConLecheX86.F2.Prove.F11.RfvBGo
import ConLecheX86.F2.Prove.F11.FvAtB
import ConLecheX86.F2.Prove.F11.HoleB

open Kraken.X64

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
namespace ConLecheX86.F2.Prove.F11.RfvB.Row

open ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.RfvB
variable [XHost]

/-- **The cycle of `ib_replace_fvars`** (`ib_replace_fvars_go`, `ib_fv_map_at`, `ib_nest_hole_img`) at every
reservation `dd`. -/
theorem ib_nest_hole_img_meets {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RfvBCode.code k)
    (V : Tables2) (dm : Nat) (hc : RfvCallees V dm) (dd : Nat) :
    (goC V dm dd).Meets dd (Kraken.Labels.label! "ib_replace_fvars_go_b") ∧
      (fvAtC V dm dd).Meets dd (Kraken.Labels.label! "ib_fv_map_at_b") ∧
      (holeC V dm dd).Meets dd (Kraken.Labels.label! "ib_nest_hole_img_b") := by
  exact ConLecheX86.F2.Prove.F11.RfvB.TopM.rfv_induct (fun dd hb =>
    have hh := ConLecheX86.F2.Prove.F11.RfvB.HoleM.hole_meets_code hk V dm dd hc hb V.noro
    ⟨ConLecheX86.F2.Prove.F11.RfvB.GoM.go_meets_code hk V dm dd hc hb, ConLecheX86.F2.Prove.F11.RfvB.FvAtM.fv_map_at_meets_code hk V dm dd hc hh, hh⟩) dd

/-- **`ib_replace_fvars`** (the top) meets `rfvTopC V dm dd` at every reservation `dd`. -/
theorem ib_replace_fvars_meets {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RfvBCode.code k)
    (V : Tables2) (dm : Nat) (hc : RfvCallees V dm) (dd : Nat) :
    (rfvTopC V dm dd).Meets (dd + 32) (Kraken.Labels.label! "ib_replace_fvars_b") := by
  have hgo := (ib_nest_hole_img_meets hk V dm hc dd).1
  exact ConLecheX86.F2.Prove.F11.RfvB.TopM.rfv_top_meets_code hk V dm dd hc hgo

end ConLecheX86.F2.Prove.F11.RfvB.Row
