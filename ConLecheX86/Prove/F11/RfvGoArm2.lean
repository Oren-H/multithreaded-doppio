import ConLecheX86.Prove.F11.RfvGoArm

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Walk

namespace ConLecheX86.Prove.F11.Rfv.GoM

/-- A handle below `2^32`, cut to 32 bits and zero-extended, is itself. -/
theorem zext_id {w : BitVec 64} (h : w.toNat < 2 ^ 32) : BitVec.setWidth 64 (BitVec.setWidth 32 w) = w := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  omega

open ConLecheX86.Link in
/-- The index of a `proj` node fits a word. -/
theorem proj_fits {st : Store} (hwf : st.WF) {h sn e : Nat} {i : Nat} (hv : st.viewE? h = some (.proj sn i e)) :
    i < 2 ^ 64 := by
  have hn := ConLecheX86.Prove.F11.node_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hent⟩ := hn
  have hf := hwf.fits h ent he
  rw [hent] at hf
  simpa [Node.fits] using hf

/-- The children of a `proj` node are below it. -/
theorem proj_kids_lt {st : Store} (hwf : st.WF) {h sn e : Nat} {i : Nat} (hv : st.viewE? h = some (.proj sn i e)) :
    sn < h ∧ e < h := by
  have hk := hwf.kids_lt (ConLecheX86.Prove.F11.node_of_viewE hv)
  exact ⟨hk sn (by simp [Node.kids]), hk e (by simp [Node.kids])⟩

end ConLecheX86.Prove.F11.Rfv.GoM
