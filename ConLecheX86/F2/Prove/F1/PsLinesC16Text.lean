import ConLecheX86Text.Version9
import ConLecheX86.Prove.F1.PsLinesNext
import ConLecheX86.Prove.F1.PsLinesApp
import ConLecheX86.F2.Prove.F1.PsLinesFast
import ConLecheX86.Hand.Prove.F1.PsLinesInline
import ConLecheX86.Hand.Prove.F1.PsLinesInlineSep
import ConLecheX86.F2.Prove.F1.PsLinesPi
import ConLecheX86.Prove.F1.PsLinesIe
import ConLecheX86.Hand.Prove.F1.PsLinesLamSite
import ConLecheX86.Prove.F1.PsLinesLbody
import ConLecheX86.Hand.Prove.F1.PsLinesLbodySite403
import ConLecheX86.F2.Prove.F1.PsLinesPbody
import ConLecheX86.F2.Prove.F1.PaLam
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Prove.F1.PaApp
import ConLecheX86.F2.Prove.F1.PaPi
import ConLecheX86.F2.Prove.F1.PsLinesBytes
import ConLecheX86.F2.Prove.F1.PsLinesCuts
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F7.MajorIsProof
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines ConLecheX86.F2.Prove.F1.PsView ConLecheX86.Prove.F1.Canon

namespace ConLecheX86.F2.Prove.F1.PsLinesC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

set_option maxRecDepth 16384 in
theorem code_eq_text : ConLecheX86.Text.Version9.fn.ps_lines = ConLecheX86.F2.Prove.F1.PsLines.code := by rfl

variable {V : Tables2} {W : RestView} [XHost]

end ConLecheX86.F2.Prove.F1.PsLinesC16
