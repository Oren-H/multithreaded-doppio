import ConLecheX86.F2.Prove.F1.Gap.PaLam
import ConLecheX86Text.Version26

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1.Apply (IdImg MapImg IdCells IdAcc wpS_open2 any_absorb)
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.F1.Gap

namespace ConLecheX86.F2.Prove.F1.Gap.PaLam

theorem code_eq_text : code = ConLecheX86.Text.Version26.fn.pa_lam := by rfl

variable [XHost]

/-- **`pa_lam` meets its contract**: the text placed anywhere in any host program, when the code at `st_mk_lam` meets `mkLamC` with a reservation `dg` and `pa_gap` meets `gapC`; for every
view `V` of the store's other tables that the hot makers keep. -/
theorem pa_lam_meetsG {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pa_lam k) (V : Tables2) (hV : TablesKeep2 V) {dg : Nat} (hdg : dg + 16 < 2 ^ 64)
    (hmk : ConLecheX86.F2.Prove.Store.mkLamC.Meets dg (Kraken.Labels.label! "st_mk_lam")) (hgap : ConLecheX86.F2.Prove.F1.IdTail.gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) :
    (paLamG V).Meets (dg + 16) (Kraken.Labels.label! "pa_lam") :=
  meets_entry hdg fun x R ra t => r_entry (code_eq_text ▸ hk) V hV dg hdg hmk hgap x R ra t

end ConLecheX86.F2.Prove.F1.Gap.PaLam
