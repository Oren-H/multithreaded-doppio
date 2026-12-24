import ConLecheX86.F2.Prove.F1.Gap.FrParse
import ConLecheX86Text.Version37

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
open ConLecheX86.Prove.F1.RenumLines (headStepR lineStepR linesR streamR streamR_cons linesR_append)
open_if_ns ConLecheX86.F2.Prove.F1.FrParseTwinC16

namespace ConLecheX86.F2.Prove.F1.Gap

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

/-- The blocks are the text's. -/
theorem code_eq_textG : ConLecheX86.Text.Version37.fn.fr_parse = ConLecheX86.Hand.Prove.F1.FrParse.code := by rfl

variable {V : Tables2} {W : RestView} [XHost]

/-- **`fr_parse` meets `frParseG`** of the text. -/
theorem fr_parse_meetsG {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.fr_parse k) (room : Room)
    {dc : Nat} (hdc : dc + 56 < 2 ^ 64)
    (hV : ∀ S vi, SepProp.NoRO (V.cells S vi))
    (hpg : (pgLineG V W room).Meets dc (Kraken.Labels.label! "pg_line"))
    (hps : (psLinesG V W room).Meets dc (Kraken.Labels.label! "ps_pick")) :
    (frParseG V W room).Meets (dc + 48) (Kraken.Labels.label! "fr_parse") :=
  frParse_meets_codeG (code_eq_textG ▸ hk) room hdc hV hpg hps

end ConLecheX86.F2.Prove.F1.Gap
