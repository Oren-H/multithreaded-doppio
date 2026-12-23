module

public import ConLecheX86.Check.ClosedCheck
public meta import Lean.Data.Name

open Kraken.X64

/-!
# The closed-text clause of a text whose read-only list ends with a block

A text set that lists a tables-only file read ONCE by `asm_file D` (`AsmRead.Read`) is declared by
`asm_text S ... files [D]` with `S.rodata := S.rodataOwn ++ (S.rodataPad ++ D.body)`: the text's own tables, the zero
bytes of the block's first `.p2align`, then the block's directives, the same constant `D.body` in every text that
reads it. `closed_text S.code` would walk `D.body` again in every text.

Here the four facts the clause needs of `D.body` are decided ONCE, in the block's module, as `BlockFacts D.body LB N`
(its labels are `LB`, it uses no label, it holds no instruction, its least size is `N`), and `closedText_of_tail` gives
`V2.ClosedText code (own ++ (pad ++ B))` from them and the pieces of `closedText_of` decided on `code ++ (own ++ pad)`
only, through the append lemmas of Kraken's `Program.labels` (a `filterMap`) and `Program.usedLabels` (a `flatMap`).
Nothing here is part of the statement and nothing is trusted beyond the kernel.
-/

@[expose] public section

namespace ConLecheX86.Check.Closed

open ConLecheX86.Check

/-- **What a block's module decides once about the block's directives `B`.** -/
structure BlockFacts (B : Program) (LB : List Kraken.Label) (N : Nat) : Prop where
  /-- The labels `B` defines, in order. -/
  labels : Kraken.Program.labels B = LB
  /-- `B` names no label. -/
  used : Program.usedLabels B = []
  /-- `B` holds no instruction. -/
  noInstr : ∀ d ∈ B, isInstrDir d = false
  /-- `B`'s least size. -/
  size : (B.map minSize).sum = N

theorem labels_append (a b : Program) :
    Kraken.Program.labels (a ++ b) = Kraken.Program.labels a ++ Kraken.Program.labels b := by
  simp only [Kraken.Program.labels, List.filterMap_append]

theorem usedLabels_append (a b : Program) :
    Program.usedLabels (a ++ b) = Program.usedLabels a ++ Program.usedLabels b := by
  simp only [Program.usedLabels, List.flatMap_append]

/-- **The closed-text clause at a read-only list that ends with a block**, from the block's facts and the pieces
of `closedText_of` decided on the text without the block. -/
theorem closedText_of_tail {code own pad B : Program} {LB : List Kraken.Label} {N : Nat}
    (hB : BlockFacts B LB N)
    (hU : subB (keyed (Program.usedLabels (code ++ (own ++ pad))))
      (keyed (Kraken.Program.labels (code ++ (own ++ pad)) ++ LB)) = true)
    (hN : strictB (keyed (Kraken.Program.labels (code ++ (own ++ pad)) ++ LB)) = true)
    (hR : ∀ d ∈ own ++ pad, isInstrDir d = false)
    (hS : ((code ++ (own ++ pad)).map minSize).sum + N ≤ 2 ^ 40)
    (hF : V2.formsNamedB code = true) :
    V2.ClosedText code (own ++ (pad ++ B)) := by
  have hc : code ++ (own ++ (pad ++ B)) = (code ++ (own ++ pad)) ++ B := by
    simp only [List.append_assoc]
  have hL : Kraken.Program.labels (code ++ (own ++ (pad ++ B))) =
      Kraken.Program.labels (code ++ (own ++ pad)) ++ LB := by
    rw [hc, labels_append, hB.labels]
  have hUs : Program.usedLabels (code ++ (own ++ (pad ++ B))) = Program.usedLabels (code ++ (own ++ pad)) := by
    rw [hc, usedLabels_append, hB.used, List.append_nil]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hF⟩
  · rw [hUs, hL]; exact mem_of_subB hU
  · rw [hL]; exact nodup_of_strictB hN
  · intro d hd
    rw [← List.append_assoc] at hd
    rcases List.mem_append.mp hd with h | h
    · exact hR d h
    · exact hB.noInstr d h
  · rw [hc, List.map_append, List.sum_append, hB.size]; exact hS

/-- **`block_facts D.body`**: proves `BlockFacts D.body LB N` in the block's module, once per block (never in a
version): each of the four facts split along the `++` of the reader's segments of `D.body` (256 directives each),
then decided by the kernel, which so walks each segment once and never the whole append tree. -/
macro "block_facts " body:ident : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_, ?_⟩
  · delta $body
    simp only [List.append_eq, ConLecheX86.Check.Closed.labels_append]
    decide +kernel
  · delta $body
    simp only [List.append_eq, ConLecheX86.Check.Closed.usedLabels_append, List.append_eq_nil_iff]
    repeat' apply And.intro
    all_goals decide +kernel
  · delta $body
    simp only [List.append_eq, List.forall_mem_append]
    repeat' apply And.intro
    all_goals decide +kernel
  · delta $body
    simp only [List.append_eq, List.map_append, List.sum_append]
    decide +kernel))

/-- **`closed_text_with S.code D`**: proves `V2.ClosedText S.code S.rodata` for a text module `S` read with
`files [D]` (so `S.rodata` is `S.rodataOwn ++ (S.rodataPad ++ D.body)`), from the block's facts `D.closed`
(`BlockFacts D.body ..`) and the pieces of `closedText_of_tail`, each by the kernel on the text without the block;
the form gate split along the `++` of the text's files as in `closed_text`. -/
macro "closed_text_with " code:ident blk:ident : tactic => do
  let s := code.getId.getPrefix
  let own := Lean.mkIdent (s ++ `rodataOwn)
  let pad := Lean.mkIdent (s ++ `rodataPad)
  let body := Lean.mkIdent (blk.getId ++ `body)
  let facts := Lean.mkIdent (blk.getId ++ `closed)
  `(tactic| (
    show ConLecheX86.Check.V2.ClosedText $code ($own ++ ($pad ++ $body))
    refine ConLecheX86.Check.Closed.closedText_of_tail $facts
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    delta $code
    try simp only [List.append_eq, ConLecheX86.Check.Closed.formsNamedB_append, Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel))

end ConLecheX86.Check.Closed
