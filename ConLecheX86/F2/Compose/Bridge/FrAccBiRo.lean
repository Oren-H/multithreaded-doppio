import ConLecheX86.Isa.RoImage
import ConLecheX86.Isa.DirImageBytes
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Heap.SepProp
open ConLecheX86.Check ConLecheX86.Engine.RoImage
open X86WP (XHost)
open ConLecheX86.Engine (xhostOf)

namespace ConLecheX86.F2.Compose.Bridge.FrAccBiRo
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

/-- The byte length of a directive's image (it does not depend on the address). -/
def dirLen : Directive → Nat
  | Kraken.Directive.instr _ => 0
  | Kraken.Directive.label _ => 0
  | Kraken.Directive.byteArray arr => arr.data.size
  | Kraken.Directive.word n _ => n
  | Kraken.Directive.align _ _ => 0
  | Kraken.Directive.nop _ => 0
  | Kraken.Directive.nops _ => 0

theorem dirImage_length [Kraken.Labels] (d : Directive) (a : Int64) : (dirImage d a).length = dirLen d := by
  cases d with
  | word n e => rw [dirImage_word_length]; rfl
  | byteArray arr => rw [dirImage_byteArray_length]; rfl
  | instr i => rw [dirImage_instr]; rfl
  | label l => rw [dirImage_label]; rfl
  | align _ _ => rfl
  | nop _ => rfl
  | nops _ => rfl

/-- **A run's image has the summed lengths of its directives**, at every address map. -/
theorem runBytes_length [Kraken.Labels] (addr : Nat → Int64) :
    ∀ (ds : List Directive) (j : Nat), (runBytes addr ds j).length = (ds.map dirLen).sum
  | [], _ => rfl
  | d :: ds, j => by
    rw [runBytes_cons, List.length_append, dirImage_length, runBytes_length addr ds (j + 1), List.map_cons,
      List.sum_cons]

theorem split_label {ro : Program} {i n : Nat} {l : Kraken.Label} (hat : ro[i]? = some (.label l))
    (hlen : i + 1 + n ≤ ro.length) :
    ro = ro.take i ++ (Kraken.Directive.label l :: (ro.drop (i + 1)).take n) ++ ro.drop (i + 1 + n) := by
  have hlt : i < ro.length := by omega
  have h1 : ro.drop i = Kraken.Directive.label l :: ro.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons hlt]
    rw [List.getElem?_eq_getElem hlt] at hat
    rw [Option.some.inj hat]
  have h2 : ro.drop (i + 1) = (ro.drop (i + 1)).take n ++ ro.drop (i + 1 + n) := by
    have h := (List.take_append_drop n (ro.drop (i + 1))).symm
    rw [List.drop_drop] at h
    exact h
  conv => lhs; rw [← List.take_append_drop i ro, h1, h2]
  simp only [List.append_assoc, List.cons_append]

set_option maxRecDepth 100000 in
/-- The pinned table's sizes: 1686 step words, 391 string bytes. -/
theorem biSteps_length : ConLecheX86.Model.Builtin.biSteps.length = 1686 := by decide
set_option maxRecDepth 100000 in
theorem biStrs_length : ConLecheX86.Model.Builtin.biStrs.length = 391 := by decide

end ConLecheX86.F2.Compose.Bridge.FrAccBiRo

/-! ## The axioms of what this file adds -/
