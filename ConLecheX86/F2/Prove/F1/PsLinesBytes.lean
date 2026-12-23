import ConLecheX86.Prove.F1.PsLinesBytes
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.F1.PsView
open ConLecheX86.Prove.F1.Lines hiding lineStep headStep linesM streamM
open ConLecheX86.F2.Prove.F1.Lines (lineStep headStep linesM streamM)
open ConLeche.Frontend (ExprRec LineRec lineRecord)

namespace ConLecheX86.F2.Prove.F1.PsLines
open_if_ns ConLecheX86.Prove.F1.PsLines

/-! ## The model, one line on -/

theorem linesM_take_succ {room : Room} {p₀ p p' : PState} {ls : List (List UInt8)} {k : Nat}
    (hk : k < ls.length) (h1 : linesM room p₀ (ls.take k) = .ok p) (h2 : lineStep room p ls[k] = .ok p') :
    linesM room p₀ (ls.take (k + 1)) = .ok p' := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    ConLecheX86.F2.Prove.F1.Lines.linesM_append, h1]
  simp [h2]

theorem lineStep_expr {room : Room} {p : PState} {l : List UInt8} {i : Nat} {e : ExprRec}
    (h : lineRecord l = some (.expr i e)) : lineStep room p l = exprEntryF2 p i e := by
  simp only [lineStep, h]
  rfl

end ConLecheX86.F2.Prove.F1.PsLines
