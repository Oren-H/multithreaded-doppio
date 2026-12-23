import ConLecheX86.F2.Prove.F7.InstLrLink
import ConLecheX86.F2.Prove.Walk.LrGrow
import ConLecheX86.F2.Prove.Head.RunFnsOK

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.InstLr (lrH lrH_inv lrOK_lrH)
open ConLecheX86.Prove.F11.ExtKeep ConLecheX86.Prove.F11.ExtKeep.Knot

namespace ConLecheX86.F2.Prove.Head

/-- **The one walk only lets the store grow.** -/
theorem kExtKeep_lrH (fe : EnvV) (L t : Handle) (args : Array Handle) : KExtKeep (lrH fe L t args) := fun σ σ' r h => by
  obtain ⟨n, us, usL, c, st', -, -, -, -, h5, rfl⟩ := lrH_inv h
  exact ConLecheX86.F2.Prove.Walk.Lr.topF_grow h5

/-- **`RunFns` for the text's record.** -/
theorem runFns_text [XHost] {L : Lim2} {W : KView} {K : EnvV → Nat → Bool → KnotH} {n m : Nat} (hK : ∀ fe e, KnotKeepsX (K fe n e)) :
    RunFns L (W := W) K (wmC lrH askRawM) lrH n m :=
  runFns_wmC lrOK_lrH kExtKeep_lrH kExtKeep_askRawM askRawM_store hK

end ConLecheX86.F2.Prove.Head
