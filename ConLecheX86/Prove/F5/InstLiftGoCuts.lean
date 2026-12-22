import ConLecheX86.Prove.F5.InstLiftC
import ConLecheX86.Prove.F5.InstLiftModel
import ConLecheX86.Prove.Walk.LiftLooseCuts
import ConLecheX86.Prove.F5.InstLiftGoModel
import Kraken.X64.Parser
import X86WP.Core
import AsmRead
import ConLecheX86.Prove.Walk.LiftGoFacts
import X86WP.Loop.Tactic
import X86WP.Mech.Conseq
import ConLecheX86.M3a.InstRevLink

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.F5.InstLift.Go

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift

variable [XHost]

/-- The visit's key and slot address (the text's `rdx` and `rcx` at `inst_lift_go__miss`). -/
def keyOf (t : MachineData) : BitVec 64 := liftKey t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat

def slotIx (t : MachineData) : Nat := kslot ilKind (slotOf (keyOf t))

/-- The visited handle and cursor. -/
abbrev hOf (t : MachineData) : Nat := t.regs.rdi.toBitVec.toNat
abbrev cOf (t : MachineData) : Nat := t.regs.rsi.toBitVec.toNat

/-! ## Facts the regions share -/

open ConLecheX86.Link in
omit [XHost] in
/-- A bound variable past the cutoff, at a cursor below the saturation: `c ≤ i < 2^16`. -/
theorem bvar_lt {st : Store} (hwf : st.WF) {h : Handle} {i c : Nat} (hv : st.viewE? h = some (.bvar i))
    (hcut : lbrCut st h c = false) (hc : c < satLbr) : c ≤ i ∧ i < 2 ^ 16 := by
  refine ⟨not_cut_bvar hwf hv hcut hc, ?_⟩
  have hn := node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hent⟩ := hn
  have hf := hwf.fits h ent he
  rw [hent] at hf
  simpa [Node.fits] using hf

open ConLecheX86.Link in
omit [XHost] in
/-- A projection's range is its structure's, so its cutoff is its structure's: the text's proj arm walks the structure with no cut test. -/
theorem proj_cut {st : Store} (hwf : st.WF) {h sn e : Handle} {i c : Nat}
    (hv : st.viewE? h = some (.proj sn i e)) : lbrCut st e c = lbrCut st h c := by
  have hl : st.lbr h = st.lbr e := by simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf]
  simp only [lbrCut, hl]

end ConLecheX86.Prove.F5.InstLift.Go
