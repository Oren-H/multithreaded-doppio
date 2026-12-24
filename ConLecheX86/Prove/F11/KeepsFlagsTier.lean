import ConLecheX86.Prove.F11.DgenDeclKeepA
import ConLecheX86.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.M4a.Arms

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11.EnvKeepRead

namespace ConLecheX86.Prove.F11.KeepsFlagsTier

variable [XHost]

omit [XHost] in
/-- **`ensureSortK` keeps the three numbers**: one `whnf` of the knot, then a read of the answer's view. -/
theorem kDeclKeep_ensureSortK {k : KnotH} (hk : Knot.KnotKeeps k) (d : Nat) (i : Handle) :
    Knot.KDeclKeep (ensureSortK k d i) := by
  refine Knot.kDeclKeep_bind (hk.whnf d i) (fun w => ?_)
  refine Knot.kDeclKeep_bind (Knot.kDeclKeep_of_stateSame Knot.kStateSame_get) (fun s => ?_)
  split
  · exact Knot.kDeclKeep_pure _
  · exact Knot.kDeclKeep_throw _
  · exact Knot.kDeclKeep_throw _

omit [XHost] in
/-- **`resolveAt` hands its state back**: the cold check `constsResolveH` is a
pure read of the store, and the answering arm returns the state it was given. -/
theorem resolveAt_state {mkB : EnvV → Bodies} {Kc : ConLecheX86.Model.ColdI (knotCore mkB)} {fe : EnvV}
    {i : Handle} {σ σ' : RState} {u : Unit}
    (h : Arms.resolveAt (knotCore mkB) Kc fe i σ = .ok (u, σ')) : σ' = σ := by
  simp only [Arms.resolveAt] at h
  split at h
  · cases h; rfl
  · cases h
  · cases h

end ConLecheX86.Prove.F11.KeepsFlagsTier
