import ConLecheX86.F2.Compose.FrPost.FitM
import ConLecheX86.F2.Compose.FrPost.FrameM
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Model.Layout

open Kraken.X64

open ConLecheX86.F2.Model.Layout (W_END)
open ConLecheX86.Prove.Env (EnvFit)
open ConLecheX86.F2.Prove.F0.LayoutMap (ofL small)
open ConLecheX86.F2.Compose.FrPost.FrameM (envEntryM envFit_entry_small)

namespace ConLecheX86.F2.Compose.FrPost.PartEnvFit

/-- **Below `W_END` the layout's map is the small map**. -/
theorem ofL_small {L : Nat} (h : L < W_END) : ofL L = small L := by
  unfold ofL
  rw [if_neg (by omega)]

/-- **The map of a call whose L is below `W_END` is the small map at that L**. -/
theorem mapOf_small {a : ConLecheX86.Check.CallArgs}
    (h : ConLecheX86.Prove.F9.ClCheck.Lof a < W_END) :
    ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a = small (ConLecheX86.Prove.F9.ClCheck.Lof a) := by
  unfold ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf
  exact ofL_small h

/-- **ENV's entry image fits, at the call's own map**: under the small condition and the no-wrap bound,
`EnvFit` holds of `envEntryM (mapOf a) W`. -/
theorem envFit_entry_mapOf {a : ConLecheX86.Check.CallArgs} {W : BitVec 64}
    (hL : ConLecheX86.Prove.F9.ClCheck.Lof a < W_END)
    (hW : W.toNat + (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).endB ≤ 2 ^ 64) :
    EnvFit (envEntryM (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) W) := by
  rw [mapOf_small hL] at hW ⊢
  exact envFit_entry_small hW

end ConLecheX86.F2.Compose.FrPost.PartEnvFit

/-! Axiom guards. -/
