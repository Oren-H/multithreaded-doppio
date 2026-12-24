import ConLecheX86.Plain.F2.Prove.F1.Gap.PsMeetsText
import ConLecheX86.Plain.Bridge
import ConLecheX86.F2.Prove.F1.PsLines2NmMade

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.PsLines2 (withMem NameKeep)

namespace ConLecheX86.F2.Prove.F1.Gap

variable [XHost] {V : Tables2} {W : RestView}

/-- **`ps_plain` over the text**, where no expression has a mask. -/
theorem ps_plain_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.ps_plain k) (room : Room) {dc : Nat}
    (hdc : dc + 88 < 2 ^ 64) (hpg : (pgLineG V W room).Meets dc (Kraken.Labels.label! "pg_line"))
    (hV : TablesKeep2 V) (hD : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us) (hWN : NameKeep W)
    (hmka : ConLecheX86.F2.Prove.Store.MkApp.mkAppRC.Meets dc (Kraken.Labels.label! "st_mk_app"))
    (hmkl : ConLecheX86.F2.Prove.Store.mkLamRC.Meets dc (Kraken.Labels.label! "st_mk_lam"))
    (hmkp : ConLecheX86.F2.Prove.Store.mkPiRC.Meets dc (Kraken.Labels.label! "st_mk_pi"))
    (hin : ∀ y : String, (ConLecheX86.F2.Prove.Store.internStrVRC V y).Meets dc (Kraken.Labels.label! "st_intern_str"))
    (hns : (ConLecheX86.F2.Prove.Store.mkNStrVRC V).Meets dc (Kraken.Labels.label! "st_mk_nstr"))
    (hnn : (ConLecheX86.F2.Prove.Store.mkNNumVRC V).Meets dc (Kraken.Labels.label! "st_mk_nnum"))
    (hll : ∀ hs, (ConLecheX86.F2.Prove.Store.mkLListVC V hs).Meets dc (Kraken.Labels.label! "st_mk_llist"))
    (hmc : (ConLecheX86.F2.Prove.Store.mkConstVRC V).Meets dc (Kraken.Labels.label! "st_mk_const")) :
    (atXl (· = 0) V (withMem W) room).Meets (dc + 80) (Kraken.Labels.label! "ps_plain") :=
  PlainBridge.psPlain_of
    (ConLecheX86.Plain.ConLecheX86.F2.Prove.F1.Gap.ps_lines_meets (W := PlainBridge.mkView W) hk room hdc (PlainBridge.pgLine_plain hpg) hV hD hWN hmka hmkl hmkp hin hns hnn hll hmc)

end ConLecheX86.F2.Prove.F1.Gap
