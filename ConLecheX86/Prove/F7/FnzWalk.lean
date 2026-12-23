import ConLecheX86.Prove.F7.FnzRet
import ConLecheX86.Prove.F7.FamilyNeverZero
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F7.FnzWalk

open ConLecheX86.Prove.F7.FormerSortLoop (zext32 wpS_ent end_any)
open ConLecheX86.Prove.F7.FnzBase (CRest crec_cells crec_where)
open ConLecheX86.Prove.F7.FnzFrame (sub40_toNat frame_rel40 t_of_s40 FrameS)
open ConLecheX86.Prove.F7.FamilyNeverZero (outX_end outX_end_of)
open ConLecheX86.Prove.F7.FormerNeverZero (cuts outcomeCL modelFNZ ret_out40)

section Proof

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

omit [XHost] in
/-- A handle that decodes as a level lies in `[1, 2^32)`: `rax = 0` of `resOL` is therefore `none`. -/
theorem decL_bounds {st : Store} (hwf : st.WF) {u : Handle} (hd : (st.decodeL u).isSome) :
    1 ≤ u ∧ u < 2 ^ 32 := by
  obtain ⟨ent, hent⟩ :=
    Option.isSome_iff_exists.mp (ConLecheX86.Link.isSome_nodes_of_decodeL hd)
  refine handle_bounds hwf (v := ent.node) ?_
  unfold Store.node?
  rw [hent]
  rfl

end Proof

end ConLecheX86.Prove.F7.FnzWalk
