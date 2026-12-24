import ConLecheX86.F2.Prove.F1.Gap.PaApp
import ConLecheX86Text.Version29

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1.Apply (IdImg MapImg IdCells IdAcc wpS_open2 any_absorb)
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.F1.Gap

namespace ConLecheX86.F2.Prove.F1.Gap.PaApp

theorem code_eq_text : code = ConLecheX86.Text.Version29.fn.pa_app := by rfl

variable [XHost]

/-- **`pa_app` meets its contract**: the text placed anywhere in any host program, when the code at `st_mk_app` meets `mkAppC2` with a reservation `dg` and `pa_gap` meets `gapC`; for every
view `V` of the store's other tables that the hot makers keep. -/
theorem pa_app_meetsG {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.pa_app k) (V : Tables2) (hV : TablesKeep2 V) {dg : Nat} (hdg : dg + 16 < 2 ^ 64)
    (hmk : MkApp.mkAppC2.Meets dg (Kraken.Labels.label! "st_mk_app")) (hgap : ConLecheX86.F2.Prove.F1.IdTail.gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) :
    (paAppG V).Meets (dg + 16) (Kraken.Labels.label! "pa_app") :=
  meets_entry hdg fun x R ra t => r_entry (code_eq_text ▸ hk) V hV dg hdg hmk hgap x R ra t

end ConLecheX86.F2.Prove.F1.Gap.PaApp
