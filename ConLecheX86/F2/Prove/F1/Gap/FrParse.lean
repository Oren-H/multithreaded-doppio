import ConLecheX86.F2.Prove.F1.Gap.FrScan
import ConLecheX86.F2.Prove.F1.Gap.FrLf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding streamM linesM lineStep headStep linesM_nil linesM_cons streamM_nil streamM_cons
open ConLecheX86.F2.Prove.F1.Lines
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.FrViewC16
open ConLecheX86.Prove.F1.FrParseC16
open_if_ns ConLecheX86.F2.Prove.F1.FrParseC16
open ConLecheX86.F2.Prove.Twin

open ConLecheX86.Model.Renum
open ConLecheX86.Hand.Prove.F1.Far (FarImg FarCells)
open ConLecheX86.Prove.F1.RenumLines (headStepR lineStepR linesR streamR streamR_cons linesR_append)

namespace ConLecheX86.F2.Prove.F1.Gap
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- **`fr_parse` meets `frParseG`** on every host that holds its code, at every placement `k`, with reservation
`dc + 48`, whenever `pg_line` and `ps_lines` meet their contracts with reservation `dc` and the store's other
tables `V` hold read-write cells only. -/
theorem frParse_meets_codeG {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.FrParse.code k) (room : Room) {dc : Nat} (hdc : dc + 56 < 2 ^ 64)
    (hV : ∀ S vi, SepProp.NoRO (V.cells S vi))
    (hpg : (pgLineG V W room).Meets dc (Kraken.Labels.label! "pg_line"))
    (hps : (psLinesG V W room).Meets dc (Kraken.Labels.label! "ps_pick")) :
    (frParseG V W room).Meets (dc + 48) (Kraken.Labels.label! "fr_parse") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (fcuts room dc x R ra t).runs_label
    (fun
      | .entry => fr_entryG hk room dc x R ra t
      | .fits e G => fr_fitsG hk room dc x R ra t e G
      | .scan a L e => r_scanG hk room dc x R ra t a L e
      | .split qo L e => r_splitG hk room dc x R ra t qo L e
      | .ctest qo i T L e => r_ctestG hk room dc x R ra t qo i T L e
      | .lf qo T L e => r_lfG hk room dc hV hpg hps x R ra t qo T L e
      | .done p' m' r' q' b' c' ws' => r_doneG hk room dc x R ra t p' m' r' q' b' c' ws')
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk, hdc, rfl, rfl⟩ hmem

end ConLecheX86.F2.Prove.F1.Gap
