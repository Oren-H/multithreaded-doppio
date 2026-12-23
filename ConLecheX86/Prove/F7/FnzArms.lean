import ConLecheX86.Prove.F7.FormerNeverZero
import ConLecheX86.Prove.F7.FnzRet
import ConLecheX86.Prove.F7.KZero
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F7.FnzArms

open ConLecheX86.Prove.F7.FormerSortLoop (zext32 wpS_ent end_any tag_val tag_of tag_ne live_of_decode)
open ConLecheX86.Prove.F7.FormerNeverZero (Cut cuts ResendPre WalkPre outcomeCL ret_out40 lo32_read
  hi32_read)

/-- A handle that decodes as a level is a node's handle: `1 ≤ u < 2^32`. -/
theorem decL_bounds {st : Store} (hwf : st.WF) {u : Handle} {l : ConLeche.Level}
    (hd : st.decodeL u = some l) : 1 ≤ u ∧ u < 2 ^ 32 := by
  have hi := ConLecheX86.Link.decodeL_inv hd
  have hv : ∃ w : NodeL, st.viewL? u = some w := by
    cases l with
    | zero => exact ⟨_, hi⟩
    | succ a => obtain ⟨p, hp, -, -⟩ := hi; exact ⟨_, hp⟩
    | max a b => obtain ⟨p, q, hp, -, -, -, -⟩ := hi; exact ⟨_, hp⟩
    | imax a b => obtain ⟨p, q, hp, -, -, -, -⟩ := hi; exact ⟨_, hp⟩
    | param nm => obtain ⟨p, hp, -, -⟩ := hi; exact ⟨_, hp⟩
  obtain ⟨w, hw⟩ := hv
  exact handle_bounds hwf (ConLecheX86.Link.node?_of_viewL hw)

section Proof

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

end Proof

end ConLecheX86.Prove.F7.FnzArms
