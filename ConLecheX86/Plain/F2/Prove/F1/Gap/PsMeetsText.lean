import ConLecheX86.Plain.F2.Prove.F1.Gap.PsMeets
import ConLecheX86.Plain.F2.Prove.F1.PsLines2Top
import ConLecheX86.Plain.F2.Prove.F1.PsLines6Stands

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.Gap

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store
open ConLecheX86.Link.Renum (DenseAt)
open ConLecheX86.Prove.F1.PsLines (off off_zero)
open ConLecheX86.Prove.F1.PsView (nilBytes)
open ConLecheX86.Prove.F1.RenumLines (linesR)
open ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.PsLines2 _root_.ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.F2.Prove.F1.Gap

variable [XHost] {V : Tables2} {W : RestView}

/-- **`ps_plain` over the text.** -/
theorem ps_lines_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.ps_plain k) (room : Room) {dc : Nat}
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
    (psLinesG V (withTab (withLoop W)) room).Meets (dc + 80) (Kraken.Labels.label! "ps_plain") :=
  have hk' : XInfixAt (code ++ lcode ++ gcode) k := code_eq_text ▸ hk
  psLinesG_meets_code hk'.append_left.append_left (fun _ => loop_stands hk'.append_left.append_right) hk'.append_right room hdc hpg hV hD hWN hmka hmkl hmkp hin hns hnn hll hmc

end ConLecheX86.F2.Prove.F1.Gap

end ConLecheX86.Plain
