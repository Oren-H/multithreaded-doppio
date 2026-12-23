import ConLecheX86.Prove.F11.BelowKeep.IndRoute
import ConLecheX86.F2.Models.AliasInd
import ConLecheX86.F2.Models.AliasBlk
import ConLecheX86.F2.Models.AliasRec
import ConLecheX86.F2.Models.AliasCtor

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.DKA

namespace ConLecheX86.Prove.F11.BelowKeep.IndRouteMk

/-- **A successful intern at the alias extends the store**. -/
theorem internMk_extTop {st st' : Store} {v : Node} {h : Handle} (hi : st.internMk v = some (h, st')) :
    ExtTop st st' :=
  intern_extTop hi

variable (T : TierI)

/-- `DKA.dkx_intern` at `Ind.internMk`. -/
theorem dkx_internMk (v : Node) : DKX (@Ind.internMk RState T.I v) := by
  intro σ r σ' h
  unfold Ind.internMk at h
  obtain ⟨st, σ1, h1, h2⟩ := dkA_bind_ok h
  obtain ⟨e1, e2⟩ := dkA_getStore_ok T h1
  subst e1; subst σ1
  try dsimp only at h2
  cases hfs : σ.store.internMk v with
  | none => rw [hfs] at h2; exact nomatch h2
  | some q =>
    rw [hfs] at h2
    obtain ⟨a, st'⟩ := q
    try dsimp only at h2
    obtain ⟨u, σ2, h3, h4⟩ := dkA_bind_ok h2
    have e2 := dkA_setStore_ok T h3
    obtain ⟨-, e3⟩ := dkA_pure_ok h4
    rw [e3, e2]
    exact internMk_extTop hfs

/-- `DKA.dkx_internLsNode` at the alias. -/
theorem dkx_internLsNodeMk (us : List Handle) : DKX (@Ind.internLsNodeMk RState T.I us) := dkx_internMk T _

/-- `DKA.dkx_internS` at the alias. -/
theorem dkx_internSMk (x : String) : DKX (@Ind.internSMk RState T.I x) := dkx_internMk T _

local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internMk)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internLsNodeMk)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internSMk)

/-! ## `paramLevelsMk`, `pinEmptyLevelsMk` -/

local macro_rules | `(tactic| dkY_known) => `(tactic| apply IotaRead.dkr_paramLevels_go)

/-- `IotaRead.dkr_paramLevels` at the maker form. -/
theorem dkr_paramLevelsMk (lps : List Handle) : DKX (@Ind.paramLevelsMk RState T.I lps) := by
  unfold Ind.paramLevelsMk; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_paramLevelsMk)

/-- The maker form of `pinEmptyLevels`. -/
theorem dkr_pinEmptyLevelsMk : DKX (@Ind.pinEmptyLevelsMk RState T.I) := by
  unfold Ind.pinEmptyLevelsMk; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_pinEmptyLevelsMk)

/-! ## `readBlockShapeMk` -/

local macro_rules | `(tactic| dkY_known) => `(tactic| apply IndRoute.dkx_blockMemberCounts)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply IndRoute.dkx_blockGroups)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply IndRoute.dkx_recTargetOf)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply IndRoute.dkx_viewConstR)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply IndRoute.dkx_getAppFnR)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply IndRoute.dkx_getAppArgsR)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply IotaRead.dkr_stripPis)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply IotaRead.dkr_zeroLevel)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply IotaRead.dkr_lvlEqQ)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply IotaRead.dkr_exprDropVars)

theorem dkx_readBlockShapeMk (nPd : Nat) (block : List CInfoH) :
    DKX (@Ind.readBlockShapeMk RState T.I nPd block) := by
  unfold Ind.readBlockShapeMk; dkY

theorem dkr_ctorLevelsAtMk (rl : RecRuleH) (lps : List Handle) :
    DKX (@Ind.ctorLevelsAtMk RState T.I rl lps) := by
  unfold Ind.ctorLevelsAtMk; dkY

local macro_rules | `(tactic| dkY_known) => `(tactic| apply IotaRead.dkr_viewLsLen)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply IotaRead.dkr_viewConst)

theorem dkr_annWitnessMk (fe : EnvV) (D : Handle) : DKX (@Ind.annWitnessMk RState T.I fe D) := by
  unfold Ind.annWitnessMk; dkY

end ConLecheX86.Prove.F11.BelowKeep.IndRouteMk
