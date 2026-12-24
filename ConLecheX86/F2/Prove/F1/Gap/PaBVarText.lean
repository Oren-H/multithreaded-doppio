import ConLecheX86.F2.Prove.F1.Gap.PaBVar
import ConLecheX86Text.Version29

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1.Apply (IdImg MapImg IdCells IdAcc wpS_open2 any_absorb)
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.F1.Gap

namespace ConLecheX86.F2.Prove.F1.Gap.PaBVar

/-- The line behind the last return: no jump and no fall reaches it; it keeps the routines behind `pa_bvar.s` at their places. -/
def unreached : Program := ⸨prog|
  retq⸩

/-- The code, and behind it the line that nothing reaches, are the text's. -/
theorem code_eq_text : code ++ unreached = ConLecheX86.Text.Version29.fn.pa_bvar := by rfl

variable [XHost]

/-- **`pa_bvar` meets its contract**: the text placed anywhere in any host program, when the code at `st_mk_bvar` meets `mkBVarVC V` with a reservation `dg` and `pa_gap` meets `gapC`; for every
view `V` of the store's other tables. -/
theorem pa_bvar_meetsG {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.pa_bvar k) (V : Tables2) {dg : Nat} (hdg : dg + 16 < 2 ^ 64)
    (hmk : (ConLecheX86.F2.Prove.Store.mkBVarVC V).Meets dg (Kraken.Labels.label! "st_mk_bvar")) (hgap : ConLecheX86.F2.Prove.F1.IdTail.gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) :
    (paBVarG V).Meets (dg + 16) (Kraken.Labels.label! "pa_bvar") :=
  meets_entry hdg fun x R ra t => r_entry (X86WP.XInfixAt.append_left (b := unreached) (code_eq_text ▸ hk)) V dg hdg hmk hgap x R ra t

end ConLecheX86.F2.Prove.F1.Gap.PaBVar
