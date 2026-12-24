import ConLecheX86.F2.Prove.F1.PsLines2PiHead
import ConLecheX86.F2.Prove.F1.PsLinesBytes

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join adr lineInv_in win_prefix win_ovl_ie win_lend win_app' bytesU_take_length nlf_bytesU nat_text lamPre lamPre_length_ie nat_in_line rd_at_off win_line)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- **An arrow line that is read to its end is con-leche's arrow of the next id**, and the next line begins behind it. -/
theorem piStep {x : LsArgs V (withTab W)} {j : Nat} (hLA : LinesAt x.ls x.L) (hj : j < x.ls.length) {room : Room} {p : PState}
    {P : List UInt8} {bi : BinderInfoRec} {v1 v3 : Nat} (hT : TypeOK HdPi P bi v1 v3) (hnl : (10 : UInt8) ∉ P) {sI : List UInt8}
    (hI : NumTx sI p.exprs.size) (hw : Win (bytesU x.L) (off x.ls j) ((P ++ kIe ++ sI ++ kEnd1) ++ [10])) :
    (∃ n, ∀ hj : j < x.ls.length, lineStep room p x.ls[j] = exprEntryF2 p p.exprs.size (.forallE n bi v3 v1)) ∧
      off x.ls (j + 1) = off x.ls j + P.length + 7 + sI.length + 2 ∧
      (∃ hj : j < x.ls.length, 58 ≤ (x.ls[j]'hj).length + 1 ∧ (x.ls[j]'hj).length + 1 ≤ 192) := by
  have hnL : (10 : UInt8) ∉ P ++ kIe ++ sI ++ kEnd1 := by
    simp only [List.mem_append, not_or]; exact ⟨⟨⟨hnl, by decide⟩, hI.1⟩, by decide⟩
  have hline := win_line hLA hj hnL hw
  have hoff : off x.ls (j + 1) = off x.ls j + P.length + 7 + sI.length + 2 := by
    rw [off_succ hj, hline]
    simp only [List.length_append, show kIe.length = 7 from rfl, show kEnd1.length = 1 from rfl]; omega
  obtain ⟨P2, sT, ⟨P1, sN, v2, ⟨P0, sB, hP0, rfl, hB⟩, rfl, hN⟩, rfl, hTT⟩ := hT
  refine ⟨⟨v2, fun hj => ?_⟩, hoff, hj, ?_⟩
  rotate_left
  · have h1 := hI.2.2
    have h2 := hB.2.2
    have h3 := hN.2.2
    have h4 := hTT.2.2
    have hbi : 7 ≤ (biText bi).length ∧ (biText bi).length ≤ 14 := by cases bi <;> decide
    have hP0' : P0.length = 26 + ((biText bi).length + 1) := by
      rw [hP0, List.length_append, List.length_append]; rfl
    rw [hline]
    simp only [List.length_append, hP0', show (kBody.drop 1).length = 8 from rfl, show kName.length = 8 from rfl,
      show kType.length = 8 from rfl, show kIe.length = 7 from rfl, show kEnd1.length = 1 from rfl]
    omega
  have e : P0 ++ kBody.drop 1 ++ sB ++ kName ++ sN ++ kType ++ sT ++ kIe ++ sI ++ kEnd1 = piLine bi sB sN sT sI := by
    rw [hP0]; simp only [piLine, kBody, List.append_assoc, List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append]
  rw [hline, e]
  exact ConLecheX86.F2.Prove.F1.PsLines.lineStep_expr (piLine_record hI.2.1 hB.2.1 hN.2.1 hTT.2.1 bi)

end ConLecheX86.F2.Prove.F1.PsLines2
