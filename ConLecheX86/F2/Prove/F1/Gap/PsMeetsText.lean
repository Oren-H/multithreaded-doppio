import ConLecheX86.F2.Prove.F1.Gap.PsMeets
import ConLecheX86.F2.Prove.F1.PsLines2Top
import ConLecheX86.F2.Prove.F1.PsLines6Stands

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store
open ConLecheX86.Link.Renum (DenseAt)
open ConLecheX86.Prove.F1.PsLines (off off_zero)
open ConLecheX86.Prove.F1.PsView (nilBytes)
open ConLecheX86.Prove.F1.RenumLines (linesR)
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.F2.Prove.F1.Gap

variable [XHost] {V : Tables2} {W : RestView}

/-- **`ps_lines` over the text.** -/
theorem ps_lines_meets [LinesMore] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.ps_lines k) (room : Room) {dc : Nat}
    (hdc : dc + 88 < 2 ^ 64) (hpg : (pgLineG V W room).Meets dc (Kraken.Labels.label! "pg_line"))
    (hV : TablesKeep2 V) (hD : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us) (hWN : NameKeep W)
    (hmka : ConLecheX86.F2.Prove.Store.MkApp.mkAppRC.Meets dc (Kraken.Labels.label! "st_mk_app"))
    (hmkl : ConLecheX86.F2.Prove.Store.mkLamRC.Meets dc (Kraken.Labels.label! "st_mk_lam"))
    (hmkp : ConLecheX86.F2.Prove.Store.mkPiRC.Meets dc (Kraken.Labels.label! "st_mk_pi"))
    (hin : ∀ y : String, (ConLecheX86.F2.Prove.Store.internStrVRC V y).Meets dc (Kraken.Labels.label! "st_intern_str"))
    (hns : (ConLecheX86.F2.Prove.Store.mkNStrVRC V).Meets dc (Kraken.Labels.label! "st_mk_nstr"))
    (hnn : (ConLecheX86.F2.Prove.Store.mkNNumVRC V).Meets dc (Kraken.Labels.label! "st_mk_nnum"))
    (hll : ∀ hs, (ConLecheX86.F2.Prove.Store.mkLListVC V hs).Meets dc (Kraken.Labels.label! "st_mk_llist"))
    (hmc : (ConLecheX86.F2.Prove.Store.mkConstVRC V).Meets dc (Kraken.Labels.label! "st_mk_const"))
    (hpl : (atNone V (withMem W) room).Meets (dc + 80) (Kraken.Labels.label! "ps_plain")) :
    (psLinesG V (withMem W) room).Meets (dc + 80) (Kraken.Labels.label! "ps_lines") :=
  have hk0 : XInfixAt (code ++ c_unrun ++ lcode ++ gcode ++ ncode) k := code_eq_text ▸ hk
  have hg := hk0.append_left
  have hl := hg.append_left
  have : NoteOut := ⟨_, hk0.append_right⟩
  psLinesG_of (psLinesN_meets_code hl.append_left.append_left (fun _ => loop_stands hl.append_right) hg.append_right room hdc (pgLineN_of hpg) hV hD hWN hmka hmkl hmkp hin hns hnn hll hmc (atNoneN_of hpl))

end ConLecheX86.F2.Prove.F1.Gap
