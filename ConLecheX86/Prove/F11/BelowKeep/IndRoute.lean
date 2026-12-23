import ConLecheX86.Prove.F11.BelowKeep.IotaRead
import ConLecheX86.Prove.F11.Blk.ReadBlockDecl
import ConLecheX86.M4b.Route

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.DKA
open ConLecheX86.Prove.F11.BelowKeep.IotaRead

namespace ConLecheX86.Prove.F11.BelowKeep.IndRoute

variable (T : TierI)

/-! ## Readers: a run that leaves the state untouched extends the store -/

theorem dkx_of_ss {α : Type} {c : AM RState α} (h : @StateSame RState α c) : DKX c := by
  intro σ v σ' hr
  rw [h σ σ' v hr]

theorem dkx_blockMemberCounts (nPd k nC : Nat) (names : List Handle)
    (rs : List (CValH × Nat × Nat × Bool × List RecRuleH)) (m : Nat) (ts : List CValH) :
    DKX (@Ind.blockMemberCounts RState T.I nPd k nC names rs m ts) :=
  dkx_of_ss (@Blk.ReadBlockDecl.ss_blockMemberCounts RState T.I nPd k nC names rs m ts)

theorem dkx_blockGroups (names : List Handle) (lvls : Handle) (nP k : Nat) (cs : List (CValH × Nat)) :
    DKX (@Ind.blockGroups RState T.I names lvls nP k cs) :=
  dkx_of_ss (@Blk.ReadBlockDecl.ss_blockGroups RState T.I names lvls nP k cs)

theorem dkx_recTargetOf (names : List Handle) (mI : Nat) (ty : Handle) :
    DKX (@Ind.recTargetOf RState T.I names mI ty) :=
  dkx_of_ss (@Blk.ReadBlockDecl.ss_recTargetOf RState T.I names mI ty)

theorem dkx_viewConstR (h : Handle) : DKX (@Ind.viewConst RState T.I h) :=
  dkx_of_ss (@stateSame_viewConst RState T.I h)

theorem dkx_getAppFnR (fuel : Nat) (h : Handle) : DKX (@Ind.getAppFn RState T.I fuel h) :=
  dkx_of_ss (@stateSame_getAppFn RState T.I fuel h)

theorem dkx_getAppArgsR (fuel : Nat) (h : Handle) : DKX (@Ind.getAppArgs RState T.I fuel h) :=
  dkx_of_ss (@stateSame_getAppArgs RState T.I fuel h)

local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_blockMemberCounts)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_blockGroups)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_recTargetOf)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_viewConstR)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_getAppFnR)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_getAppArgsR)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_stripPis)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_zeroLevel)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_lvlEqQ)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_exprDropVars)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_paramLevels)

/-! ## Item 1: `indParamsOk` (reads only) -/

theorem dkx_piSortTeleLen : ∀ (fuel : Nat) (h : Handle), DKX (@piSortTeleLen? RState T.I fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro h; rw [@piSortTeleLen?.eq_def RState T.I]; dkY
  | succ n ih => intro h; rw [@piSortTeleLen?.eq_def RState T.I]; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_piSortTeleLen)

theorem dkx_indParamsOk (nP : Nat) : ∀ (l : List CInfoH), DKX (@indParamsOk RState T.I nP l) := by
  intro l
  induction l with
  | nil => rw [@indParamsOk.eq_def RState T.I]; dkY
  | cons ci rest ih => rw [@indParamsOk.eq_def RState T.I]; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_indParamsOk)

/-! ## Item 2: `readBlock` (interns, the level comparison) -/

theorem dkx_readBlockShape (nPd : Nat) (block : List CInfoH) :
    DKX (@Ind.readBlockShape RState T.I nPd block) := by
  unfold Ind.readBlockShape; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_readBlockShape)

theorem dkx_readBlock (nPd : Nat) (block : List CInfoH) : DKX (@Ind.readBlock RState T.I nPd block) := by
  unfold Ind.readBlock; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_readBlock)

/-! ## Item 3: `blockRecs` (the one part that interns: `exprDropVars`) -/

theorem dkx_recFire (p : BlockShape) (rc : RecShape) : DKX (@Ind.recFire RState T.I p rc) := by
  unfold Ind.recFire; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_recFire)

theorem dkx_blockRecs (p : BlockShape) : ∀ rcs : List RecShape, DKX (@Ind.blockRecs RState T.I p rcs) := by
  intro rcs
  induction rcs with
  | nil => rw [@Ind.blockRecs.eq_def RState T.I]; dkY
  | cons rc rest ih => rw [@Ind.blockRecs.eq_def RState T.I]; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_blockRecs)

/-! ## Item 4: `bumpLGenN` (the store is untouched) -/

theorem dkx_bumpLGenN (n : Nat) : DKX (@bumpLGenN RState T.I n) := by
  intro σ v σ' h
  have h' : (Except.ok ((), Nat.repeat (@IndCtx.bumpGen RState T.I) n σ) : Except Exit (Unit × RState))
      = .ok (v, σ') := h
  cases h'
  have hs : ∀ (k : Nat) (s : RState),
      (Nat.repeat (@IndCtx.bumpGen RState T.I) k s).store = s.store := by
    intro k
    induction k with
    | zero => intro s; rfl
    | succ k ih =>
      intro s
      show (T.I.bumpGen (Nat.repeat (@IndCtx.bumpGen RState T.I) k s)).store = s.store
      rw [T.bumpGen_eq]
      exact ih s
  rw [hs n σ]
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_bumpLGenN)

/-! ## Item 5: `recsRead` is `IotaRead.dkr_recsRead` -/

local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_recsRead)

/-! ## Item 6: `checkIndDelta`, given `checkBlockDelta` -/

/-- **The inductive route extends the store and keeps every node below the old top**, at a tier whose
`checkBlockDelta` does. -/
theorem dkx_checkIndDelta
    (hCB : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p : BlockShape),
      DKX (@checkBlockDelta RState T.I mode fe block p))
    (fe : EnvV) (block : List CInfoH) (nP : Nat) : DKX (@checkIndDelta RState T.I fe block nP) := by
  unfold checkIndDelta
  refine DKX.bind (dkx_indParamsOk T nP block) (fun ok => ?_)
  split
  · exact DKX.fail _
  · refine DKX.bind (dkx_readBlock T nP block) (fun rb => ?_)
    split
    · refine DKX.bind (hCB _ _ _ _) (fun cQ => ?_)
      dkY
    · exact DKX.fail _

end ConLecheX86.Prove.F11.BelowKeep.IndRoute
