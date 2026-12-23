import ConLecheX86.Prove.F11.Drv.TailLocal

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Drv

variable [XHost]

/-- **`IndGlue.qv_noRO` at `Drv.TabsQV`**: the tables' view owns no read-only chunk (it is a word record), which
is the lending call rule's `hout` for `ib_check_block`. -/
theorem tabsQV_noRO (pa qa r1 r2 : BitVec 64) (pp : Ind.BlockShape) (Q : List ProjTableH) :
    SepProp.NoRO (TabsQV pa pp qa Q r1 r2) :=
  SepProp.NoRO.sepExists fun _ =>
    SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (SepProp.NoRO.pointsToWords64 _ _)

theorem tabsQV_cells (pa qa q1 q2 : BitVec 64) (p : Ind.BlockShape) (Q : List ProjTableH) :
    TabsQV pa p qa Q q1 q2 ⊢ (∃∗ qws : List (BitVec 64),
      ⌜Tbl.TQAt pa p Q qa qws ∧ q1 = qa ∧ qa.toNat + 8 * qws.length = q2.toNat⌝ ∗
        (qa ↦₆₄* qws)) := by
  refine sepExists_elim fun ws => ?_
  refine pure_elim fun h => ?_
  obtain ⟨hq, hlen, hqa, -⟩ := h
  have hws : p.members.length + 1 ≤ ws.length := by
    obtain ⟨es, -, -, hws, -, -, -⟩ := hq
    exact hws
  subst hqa
  refine Entails.sepExists_right ws ?_
  exact pure_intro ⟨hq, rfl, by omega⟩

end ConLecheX86.Prove.F11.Drv
