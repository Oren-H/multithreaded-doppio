import ConLecheX86.Prove.F11.Blk.IndDeclForms
import ConLecheX86.Prove.F11.Drv.PassRec
import ConLecheX86.Prove.F11.Drv.TailFA
import ConLecheX86.Prove.F11.Drv.ROCoh
import ConLecheX86.Prove.F11.Tbl.Contracts
import ConLecheX86.Prove.F11.DgenSpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Leaf (LiveNm)

namespace ConLecheX86.Prove.F11.Blk.GlueCb

/-- The block relation at its weakest that the tail field accepts. -/
abbrev bkW : Drv.BlockRel := fun R0 b pa p _ => G2.ShapeIn R0 b pa p ∧ Tbl.NamesAgree p

/-- The flags view the composition fixes. -/
abbrev faW : Drv.FlagsView := Iota.FlagsAt.Forms.faView

/-- The pass's SHAPE view the composition fixes. -/
abbrev psW : Drv.PassShapeB := Drv.PassPS Iota.FlagsAt.Forms.faView

/-- The first chunk of a chunk list is read at its own address. -/
theorem inRO_head (R : RO) (a : BitVec 64) (ws : List (BitVec 64)) : InRO ((a, ws) :: R) a ws :=
  ⟨(a, ws), List.mem_cons_self .., 0, by simp, by simp, by simp⟩

/-- A chunk of the list is read at its own address. -/
theorem inRO_mem {R : RO} {a : BitVec 64} {ws : List (BitVec 64)} (h : (a, ws) ∈ R) : InRO R a ws :=
  ⟨(a, ws), h, 0, by simp, by simp, by simp⟩

/-- A name that decodes is a NAME node (the same fact as `G2.ConsCtors.LiveNm.node`). -/
theorem liveNm_node {st : Store} {h : Handle} (hl : LiveNm st h) : ∃ v, st.node? h = some (.n v) := by
  unfold LiveNm at hl
  cases hn : st.node? h with
  | none =>
    have hv : st.viewN? h = none := by simp only [Store.viewN?, hn]
    rw [Store.decodeN, hv] at hl; cases hl
  | some nd =>
    cases nd with
    | n v => exact ⟨v, rfl⟩
    | _ =>
      have hv : st.viewN? h = none := by simp only [Store.viewN?, hn]
      rw [Store.decodeN, hv] at hl; cases hl

/-- The constructor count is the length of the flattened constructor lists. -/
theorem numCtorsOf_eq : ∀ ms : List MemberShape, numCtorsOf ms = (ms.map (·.ctors)).flatten.length
  | [] => rfl
  | m :: ms => by
    rw [numCtorsOf, List.map_cons, List.flatten_cons, List.length_append, numCtorsOf_eq ms]

end ConLecheX86.Prove.F11.Blk.GlueCb
