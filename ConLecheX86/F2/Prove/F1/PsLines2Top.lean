import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F1.PsLines3Loop
import ConLecheX86.F2.Prove.F1.PsLines3Last

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Mech
open ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.F2.Prove.F1.PsView

namespace ConLecheX86.F2.Prove.F1.PsLines2

set_option maxRecDepth 16384 in
/-- The blocks of `PsLines2Code` and `PsLines3Code` are the text's `ps_lines.s`. -/
theorem code_eq_text : ConLecheX86.Text.Version14.fn.ps_lines = code ++ lcode := by rfl

variable {V : Tables2} {W : RestView} [XHost]

/-- **`ps_lines` meets the line loop's twin contract** over the view with its own memory, on every host that holds the text's code, with reservation `dc + 80`,
whenever its callees meet their contracts with reservation `dc`. -/
theorem ps_lines_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.ps_lines k) (room : Room) {dc : Nat}
    (hdc : dc + 88 < 2 ^ 64) (hpg : (ConLecheX86.F2.Prove.Twin.pgLineCT V W room).Meets dc (Kraken.Labels.label! "pg_line"))
    (hV : TablesKeep2 V) (hD : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us) (hWN : NameKeep W)
    (hmka : ConLecheX86.F2.Prove.Store.MkApp.mkAppRC.Meets dc (Kraken.Labels.label! "st_mk_app"))
    (hmkl : ConLecheX86.F2.Prove.Store.mkLamRC.Meets dc (Kraken.Labels.label! "st_mk_lam"))
    (hmkp : ConLecheX86.F2.Prove.Store.mkPiRC.Meets dc (Kraken.Labels.label! "st_mk_pi"))
    (hin : ∀ y : String, (ConLecheX86.F2.Prove.Store.internStrVRC V y).Meets dc (Kraken.Labels.label! "st_intern_str"))
    (hns : (ConLecheX86.F2.Prove.Store.mkNStrVRC V).Meets dc (Kraken.Labels.label! "st_mk_nstr"))
    (hnn : (ConLecheX86.F2.Prove.Store.mkNNumVRC V).Meets dc (Kraken.Labels.label! "st_mk_nnum"))
    (hll : ∀ hs, (ConLecheX86.F2.Prove.Store.mkLListVC V hs).Meets dc (Kraken.Labels.label! "st_mk_llist"))
    (hmc : (ConLecheX86.F2.Prove.Store.mkConstVRC V).Meets dc (Kraken.Labels.label! "st_mk_const")) :
    (ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab (withLoop W)) room).Meets (dc + 80) (Kraken.Labels.label! "ps_lines") :=
  have hk' : XInfixAt (code ++ lcode) k := code_eq_text ▸ hk
  psLines3_meets_code hk'.append_left (loop_stands hk'.append_right) room hdc hpg hV hD hWN hmka hmkl hmkp hin hns hnn hll hmc

end ConLecheX86.F2.Prove.F1.PsLines2
