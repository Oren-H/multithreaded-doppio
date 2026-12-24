import ConLecheX86.Prove.F7.FnzBase
import ConLecheX86.Prove.F7.FnzModel
import ConLecheX86.Prove.F7.FnzFrame
import ConLecheX86.Prove.F7.KWalk
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F7.FormerNeverZero

open ConLecheX86.Prove.F7.FormerSortLoop (zext32 wpS_ent end_any live_of_decode forall_kids2)
open ConLecheX86.Prove.F7.FnzBase (CRest crec_cells EnvState)
open ConLecheX86.Prove.F7.FnzFrame (sub40_toNat frame40 t_of_s40 ret_mem40)

section Proof

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-! ## The cut table -/

omit [XHost] in
/-- A 32-bit load of a word's LOW half is the field `fld w 0 32`. -/
theorem lo32_read {w : BitVec 64} {v : Nat} (h : ConLecheX86.Prove.Store.fld w 0 32 = v) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = v := by
  simp only [ConLecheX86.Prove.Store.fld] at h
  simp only [BitVec.toNat_setWidth]
  have := w.isLt
  omega

inductive Cut where
  | entry
  | res (cur : Handle)
  | resend (r : Handle) (v : NodeE)
  | walk (r : Handle) (v : NodeE)

/-! ## The entry: the guard, the four pushes, the arguments, `eax := cvT.type` -/

/-! ## The walk `former_never_zero__res`: `piResultS` of the type, one `forallE` body at a time -/

end Proof

end ConLecheX86.Prove.F7.FormerNeverZero
