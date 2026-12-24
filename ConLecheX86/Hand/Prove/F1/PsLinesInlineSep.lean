import ConLecheX86.F2.Prove.F1.PsLinesCuts
import ConLecheX86.Prove.F1.PsLinesFast
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Prove.F1.PsLinesBytes
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F1.PsLinesApp
import ConLecheX86.Prove.F1.PsNatRun
import ConLecheX86.Hand.Prove.F1.PsLinesPredict
import ConLecheX86.Hand.Prove.F1.PsLinesPred627
import ConLecheX86.Prove.F1.PaApp
import ConLecheX86.F2.Prove.F1.ApplySteps
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Link2
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding lineStep headStep linesM streamM
open ConLecheX86.F2.Prove.F1.Lines (lineStep headStep linesM streamM)
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.Hand.Prove.F1.PsLinesInlineSep
open ConLecheX86.Prove ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PsLines (off off_lt Win win_cmp nat_in_line in_bytes rd_at_off cursor_eq_iff wob_eq wob_low32 bytesU_take)
open ConLecheX86.Prove.F1.PsNat (not_isDigit_of)
open ConLecheX86.Prove.F1.PfNat (nilAddr)
open ConLecheX86.F2.Prove.F1.PsLines (LoopRegs)
open ConLecheX86.Hand.Prove.F1.PsLinesPredict (NumOrHit.resolve)

variable {V : Tables2} {W : RestView} [XHost]

/-- `xdrop_s h`: from `h : m ⊨ anyHeap ∗ (A1 ∗ (A2 ∗ ... R))` the goal `m ⊨ anyHeap ∗ R`. -/
syntax "xdrop_s " ident : tactic
macro_rules
  | `(tactic| xdrop_s $h) => `(tactic| first | exact $h | (have h' := ConLecheX86.Prove.F1.Apply.any_absorb $h; xdrop_s h'))

end ConLecheX86.Hand.Prove.F1.PsLinesInlineSep
