import ConLecheX86.Prove.F1.PsLinesApp
import ConLecheX86.Prove.F1.PsLinesPi

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.Prove.F1.PsLines
variable {V : Tables} {W : RestView} [XHost]

omit [XHost] in
/-- A JSON number text holds no LF. -/
theorem nlf_num_lb {s : List UInt8} {v : Int} (h : ConLeche.Json.NumberText s v) : (10 : UInt8) ∉ s := by
  intro hm
  cases h with
  | nonneg h =>
    have := ConLeche.Json.intText_digits h 10 hm
    exact absurd this (by unfold ConLeche.Json.IsDigit; decide)
  | neg h =>
    rcases List.mem_cons.mp hm with e | hm
    · exact absurd e (by decide)
    · have := ConLeche.Json.intText_digits h 10 hm
      exact absurd this (by unfold ConLeche.Json.IsDigit; decide)

omit [XHost] in
theorem nlf_bi_lb (bi : BinderInfoRec) : (10 : UInt8) ∉ biText bi := by
  cases bi <;> decide

omit [XHost] in
theorem nlf_lamPre_lb {sI : List UInt8} {v : Int} (hI : ConLeche.Json.NumberText sI v) (bi : BinderInfoRec) :
    (10 : UInt8) ∉ lamPre sI bi := by
  simp only [lamPre, List.mem_append, not_or]
  exact ⟨⟨⟨⟨by decide, nlf_num_lb hI⟩, by decide⟩, nlf_bi_lb bi⟩, by decide⟩

omit [XHost] in
/-- The `lam` line as the pieces the region reads, in order. -/
theorem lamLine_eq_lb (sI : List UInt8) (bi : BinderInfoRec) (sB sN sT : List UInt8) :
    lamLine sI bi sB sN sT = lamPre sI bi ++ kBody.drop 1 ++ sB ++ kName ++ sN ++ kType ++ sT ++ kEnd2 := by
  simp only [lamLine, lamPre, List.append_assoc]
  rfl

end ConLecheX86.Prove.F1.PsLines
