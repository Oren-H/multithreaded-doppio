import ConLecheX86.Prove.F11.ExtKeep.Shared
import ConLecheX86.Prove.F11.ExtKeep.DK
import ConLecheX86.F2.Prove.F11.ExtKeep.DK
import ConLecheX86.Prove.F11.Drv.BlockDeclKeepShared
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

open scoped ConLecheX86.Prove.F11.ExtKeep.DKA
open scoped ConLecheX86.Prove.F11.ExtKeep.Levels
open scoped ConLecheX86.F2.Prove.F11.ExtKeep.Levels
namespace ConLecheX86.F2.Prove.F11.ExtKeep.Shared
open_if_ns ConLecheX86.Prove.F11.ExtKeep.Shared
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.ExtKeep

open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep
open ConLecheX86.F2.Prove.F11.ExtKeep.TierLaw (KeepsExtTop)
open ConLecheX86.Prove.F11.ExtKeep.DKA
open ConLecheX86.Prove.F11.ExtKeep.Levels

variable (T : TierI)

/-- **The knot's `defeq` extends the store**, from the tier law's second clause. -/
theorem dkx_isDefEqCore (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (fuel d : Nat)
    (a b : Handle) : DKX (@Ind.isDefEqCore RState T.I mode fe fuel d a b) := by
  intro σ v σ' h
  have h' : (T.K fe fuelTop false).defeq d a b σ = .ok (v, σ') := by
    rw [← T.defeq_eq]; exact h
  exact (hT.1 fe fuelTop false).2.1 d a b σ v σ' h'
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_isDefEqCore)

theorem dkx_viewFVarTy (h : Handle) : DKX (@viewFVarTy RState T.I h) := by
  unfold viewFVarTy; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_viewFVarTy)

theorem dkx_zeroLevel : DKX (@zeroLevelF2 RState T.I) := by
  unfold zeroLevelF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_zeroLevel)

theorem dkx_fvarTypeD (h : Handle) : DKX (@fvarTypeD RState T.I h) := by
  unfold fvarTypeD; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_fvarTypeD)

/-! ## The arena reads -/

theorem dkx_readLevelsM (h : Handle) : DKX (@Ind.readLevelsM RState T.I h) := by
  unfold Ind.readLevelsM; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_readLevelsM)

theorem dkx_readNameM (h : Handle) : DKX (@Ind.readNameM RState T.I h) := by
  unfold Ind.readNameM; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_readNameM)

theorem dkx_inferTypeCore (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (fuel d : Nat)
    (e : Handle) : DKX (@Ind.inferTypeCore RState T.I mode fe fuel d e) := by
  intro σ v σ' h
  have h' : (T.K fe fuelTop false).infer d e σ = .ok (v, σ') := by
    rw [← T.infer_eq]; exact h
  exact (hT.1 fe fuelTop false).1 d e σ v σ' h'
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_inferTypeCore)

theorem dkx_viewApp (h : Handle) : DKX (@Ind.viewApp RState T.I h) :=
  dkx_of_stateSame (@EnvKeepRead.stateSame_viewApp RState T.I h)
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_viewApp)

theorem dkx_viewBVar (h : Handle) : DKX (@Ind.viewBVar RState T.I h) := by
  unfold Ind.viewBVar; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_viewBVar)

theorem dkx_viewConst (h : Handle) : DKX (@Ind.viewConst RState T.I h) :=
  dkx_of_stateSame (@EnvKeepRead.stateSame_viewConst RState T.I h)
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_viewConst)

theorem dkx_viewFVarIdx (h : Handle) : DKX (@Ind.viewFVarIdx RState T.I h) :=
  dkx_of_stateSame (@EnvKeepRead.stateSame_viewFVarIdx RState T.I h)
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_viewFVarIdx)

theorem dkx_viewLet (h : Handle) : DKX (@Ind.viewLet RState T.I h) := by
  unfold Ind.viewLet; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_viewLet)

theorem dkx_viewProj (h : Handle) : DKX (@Ind.viewProj RState T.I h) := by
  unfold Ind.viewProj; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_viewProj)

/-! ## The read-only walks -/

theorem dkx_getAppFn (fuel : Nat) (h : Handle) : DKX (@getAppFn RState T.I fuel h) :=
  dkx_of_stateSame (@EnvKeepRead.stateSame_getAppFn RState T.I fuel h)
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_getAppFn)

theorem dkx_getAppArgs (fuel : Nat) (h : Handle) : DKX (@getAppArgs RState T.I fuel h) :=
  dkx_of_stateSame (@EnvKeepRead.stateSame_getAppArgs RState T.I fuel h)
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_getAppArgs)

theorem dkx_stripPis : ∀ (fuel : Nat) (h : Handle), DKX (@stripPis RState T.I fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro h; unfold stripPis; dkY
  | succ fuel ih => intro h; unfold stripPis; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_stripPis)

theorem dkx_bvarBoundGoSh : ∀ (fuel : Nat) (memo : Std.HashMap Handle Nat) (h : Handle),
    DKX (@bvarBoundGoSh RState T.I memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; unfold bvarBoundGoSh; dkY
  | succ n ih => intro memo h; unfold bvarBoundGoSh; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_bvarBoundGoSh)

theorem dkx_fvarRangeGoSh : ∀ (fuel : Nat) (memo : Std.HashMap Handle Nat) (h : Handle),
    DKX (@fvarRangeGoSh RState T.I memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; unfold fvarRangeGoSh; dkY
  | succ n ih => intro memo h; unfold fvarRangeGoSh; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_fvarRangeGoSh)

theorem dkx_bvarB (fuel : Nat) (e : Handle) : DKX (@bvarB RState T.I fuel e) := by
  unfold bvarB; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_bvarB)

theorem dkx_fvarB (fuel : Nat) (e : Handle) : DKX (@fvarB RState T.I fuel e) := by
  unfold fvarB; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_fvarB)

/-! ## The binder walks -/

theorem dkx_piBinders (fuel : Nat) (h : Handle) : DKX (@piBinders RState T.I fuel h) :=
  dkx_of_stateSame (@EnvKeepRead.stateSame_piBinders RState T.I fuel h)
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_piBinders)

theorem dkx_pinStringOfByteArray : DKX (@pinStringOfByteArrayF2 RState T.I) := by
  unfold pinStringOfByteArrayF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_pinStringOfByteArray)

theorem dkx_pinByteArrayMk : DKX (@pinByteArrayMkF2 RState T.I) := by
  unfold pinByteArrayMkF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_pinByteArrayMk)

theorem dkx_pinArrayMk : DKX (@pinArrayMkF2 RState T.I) := by
  unfold pinArrayMkF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_pinArrayMk)

theorem dkx_pinUInt8OfNat : DKX (@pinUInt8OfNatF2 RState T.I) := by
  unfold pinUInt8OfNatF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_pinUInt8OfNat)

theorem dkx_pinListNil : DKX (@pinListNilF2 RState T.I) := by
  unfold pinListNilF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_pinListNil)

theorem dkx_pinListCons : DKX (@pinListConsF2 RState T.I) := by
  unfold pinListConsF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_pinListCons)

/-! ## The level and constant walks -/

theorem dkx_allLevelParamsDefinedGoSh (params : List ConLeche.Name) :
    ∀ (fuel : Nat) (memo : Std.HashMap Handle Bool) (h : Handle),
      DKX (@allLevelParamsDefinedGoSh RState T.I params memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; unfold allLevelParamsDefinedGoSh; dkY
  | succ fuel ih => intro memo h; unfold allLevelParamsDefinedGoSh; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_allLevelParamsDefinedGoSh)

theorem dkx_allLevelParamsDefined (lps : List Handle) (e : Handle) :
    DKX (@allLevelParamsDefined RState T.I lps e) := by
  unfold allLevelParamsDefined; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_allLevelParamsDefined)

theorem dkx_constsResolveSh (fe : EnvV) :
    ∀ (fuel : Nat) (h : Handle), DKX (@constsResolveShF2 RState T.I fe fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro h; unfold constsResolveShF2; dkY
  | succ fuel ih => intro h; unfold constsResolveShF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_constsResolveSh)

theorem dkx_constsResolveFGoSh (fe : EnvV) :
    ∀ (fuel : Nat) (memo : Std.HashMap Handle Bool) (h : Handle),
      DKX (@constsResolveFGoShF2 RState T.I fe memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; unfold constsResolveFGoShF2; dkY
  | succ fuel ih => intro memo h; unfold constsResolveFGoShF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_constsResolveFGoSh)

theorem dkx_constsResolveFFast (fe : EnvV) (e : Handle) :
    DKX (@constsResolveFFastF2 RState T.I fe e) := by
  unfold constsResolveFFastF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_constsResolveFFast)

theorem dkx_fvarTypeDs : ∀ l : List Handle, DKX (@fvarTypeDs RState T.I l) := by
  intro l
  induction l with
  | nil => unfold fvarTypeDs; dkY
  | cons h hs ih => unfold fvarTypeDs; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_fvarTypeDs)

theorem instList_keepsDecl (p : MemoPolicy) (args : Array Handle) : ∀ (k : Nat) (h : Handle),
    (∀ (d : Nat) (s : WS) (r : Handle) (s' : WS) (D : Store),
      instListGoF2 p args k h d s = some (r, s') → ExtTop D s.st → ExtTop D s'.st) ∧
    (∀ (d : Nat) (s : WS) (r : Handle) (s' : WS) (D : Store),
      instListEnterF2 p args k h d s = some (r, s') → ExtTop D s.st → ExtTop D s'.st) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
  intro h
  induction h using Nat.strongRecOn with
  | ind h ihh =>
  have ihk' : ∀ {j m d s r s' D}, instListGoF2 p args j m d s = some (r, s') → j < k →
      ExtTop D s.st → ExtTop D s'.st :=
    fun hr hj hD => (ihk _ hj _).1 _ _ _ _ _ hr hD
  have ihh' : ∀ {m d s r s' D}, instListEnterF2 p args k m d s = some (r, s') → m < h →
      ExtTop D s.st → ExtTop D s'.st :=
    fun hr hm hD => (ihh _ hm).2 _ _ _ _ _ hr hD
  have ihb : ∀ {m d s r s' D},
      (if d < satLbr then instListEnterF2 p args k m (d + 1) s else some (m, s)) = some (r, s') → m < h →
      ExtTop D s.st → ExtTop D s'.st := by
    intro m d s r s' D hr hm hD
    split at hr
    · exact ihh' hr hm hD
    · cases hr; exact hD
  have hgo : ∀ (d : Nat) (s : WS) (r : Handle) (s' : WS) (D : Store),
      instListGoF2 p args k h d s = some (r, s') → ExtTop D s.st → ExtTop D s'.st := by
    intro d s r s' D hr hD
    rw [instListGoF2] at hr
    repeat' (first
      | (refine wM hr hD ?_; intro _ _ hr; try dsimp only at hr)
      | (cases hr; done)
      | (split at hr)
      | (dsimp only at hr))
    all_goals (try cases hr)
    all_goals (first | assumption | solve_by_elim (maxDepth := 24) only [*, Levels.wI, Levels.wB, wR, Levels.sI, Levels.sLs, Levels.sLm, Levels.sLi, Levels.sLl])
  refine ⟨hgo, ?_⟩
  intro d s r s' D hr hD
  rw [instListEnterF2] at hr
  split at hr
  · cases hr; exact hD
  · exact hgo _ _ _ _ _ hr hD

theorem instListW_keepsDecl {p : MemoPolicy} {st st' : Store} {e r : Handle} {vs : Array Handle}
    {d : Nat} (hr : instListWF2 p st e vs d = some (r, st')) : ExtTop st st' := by
  unfold instListWF2 at hr
  repeat' (first | (cases hr; done) | (split at hr))
  all_goals (try cases hr)
  all_goals (first | exact ExtTop.refl _ | exact (instList_keepsDecl p vs vs.size e).1 _ _ _ _ _ (by assumption) (ExtTop.refl _))

theorem dkx_instantiateListFastSh (fuel : Nat) (e : Handle) (vs : Array Handle) (d : Nat) :
    DKX (@instantiateListFastShF2 RState T.I fuel e vs d) :=
  DKA.dkx_storeW T _ fun _ _ _ hr => instListW_keepsDecl hr
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_instantiateListFastSh)

/-! ## The `Π` openers -/

theorem dkx_openPisRawGoSh : ∀ (n : Nat) (acc : Array Handle) (h i : Nat),
    DKX (@openPisRawGoShF2 RState T.I acc n h i) := by
  intro n
  induction n with
  | zero => intro acc h i; (first | rw [@openPisRawGoShF2.eq_1 RState T.I] | rw [@openPisRawGoShF2.eq_2 RState T.I] | rw [@openPisRawGoShF2.eq_3 RState T.I] | rw [@openPisRawGoShF2.eq_4 RState T.I] | rw [@openPisRawGoShF2.eq_5 RState T.I] | rw [@openPisRawGoShF2.eq_6 RState T.I] | rw [openPisRawGoShF2]); dkY
  | succ n ih => intro acc h i; (first | rw [@openPisRawGoShF2.eq_1 RState T.I] | rw [@openPisRawGoShF2.eq_2 RState T.I] | rw [@openPisRawGoShF2.eq_3 RState T.I] | rw [@openPisRawGoShF2.eq_4 RState T.I] | rw [@openPisRawGoShF2.eq_5 RState T.I] | rw [@openPisRawGoShF2.eq_6 RState T.I] | rw [openPisRawGoShF2]); dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_openPisRawGoSh)

/-- The wrapper: the raw
loop, then a pure answer. -/
theorem dkx_openPisAtFvarsF (n : Nat) (e : Handle) (i : Nat) :
    DKX (@openPisAtFvarsFF2 RState T.I n e i) := by
  unfold openPisAtFvarsFF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_openPisAtFvarsF)

theorem dkx_instPisWith : ∀ (args : List Handle) (e : Handle),
    DKX (@instPisWithF2 RState T.I args e) := by
  intro args
  induction args with
  | nil => intro e; (first | rw [@instPisWithF2.eq_1 RState T.I] | rw [@instPisWithF2.eq_2 RState T.I] | rw [@instPisWithF2.eq_3 RState T.I] | rw [@instPisWithF2.eq_4 RState T.I] | rw [@instPisWithF2.eq_5 RState T.I] | rw [@instPisWithF2.eq_6 RState T.I] | rw [instPisWithF2]); dkY
  | cons a args ih => intro e; (first | rw [@instPisWithF2.eq_1 RState T.I] | rw [@instPisWithF2.eq_2 RState T.I] | rw [@instPisWithF2.eq_3 RState T.I] | rw [@instPisWithF2.eq_4 RState T.I] | rw [@instPisWithF2.eq_5 RState T.I] | rw [@instPisWithF2.eq_6 RState T.I] | rw [instPisWithF2]); dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_instPisWith)

/-! ## The nesting occurrence walk -/

theorem dkx_nestOccGo (names : List Handle) (lo hi : Nat) :
    ∀ (fuel : Nat) (memo : Std.HashMap Handle Bool) (h : Handle),
      DKX (@nestOccGo RState T.I names lo hi memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; unfold nestOccGo; dkY
  | succ fuel ih => intro memo h; unfold nestOccGo; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_nestOccGo)

theorem dkx_nestOcc (names : List Handle) (lo hi : Nat) (e : Handle) :
    DKX (@nestOcc RState T.I names lo hi e) := by
  unfold nestOcc; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_nestOcc)

theorem dkx_leqLH (u v : Handle) : DKX (leqLHF2 u v) := by
  unfold leqLHF2
  exact DKX.bind (Levels.simplifyLH_dkX u) fun u' =>
    DKX.bind (Levels.simplifyLH_dkX v) fun v' =>
      DKX.bind (fun _ _ _ h => by cases h; rfl) fun _ => DKX.ite (DKX.pure _) (Levels.leqSplit_dkX _ _ _)

theorem dkx_lvlEqQ (u v : Handle) : DKX (@Ind.lvlEq? RState T.I u v) := by
  unfold Ind.lvlEq?
  rw [T.isEquivL_eq]
  exact Levels.isEquivLH_dkX u v
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_lvlEqQ)

theorem dkx_lvlLeqQ (u v : Handle) : DKX (@Ind.lvlLeq? RState T.I u v) := by
  unfold Ind.lvlLeq?
  rw [T.leqL_eq]
  exact dkx_leqLH u v
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_lvlLeqQ)

/-- `lvlsEqH?`: the list walk over the tier's comparison. -/
theorem dkx_lvlsEqH : ∀ (us vs : List Handle), DKX (@Ind.lvlsEqH? RState T.I us vs) := by
  intro us
  induction us with
  | nil => intro vs; cases vs <;> (unfold Ind.lvlsEqH?; dkY)
  | cons u us ih =>
    intro vs
    cases vs <;> (unfold Ind.lvlsEqH?; dkY)
    all_goals first | exact dkx_isEquivL T _ _ | exact ih _
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_lvlsEqH)

/-- `lvlsEq?`: a list view, then `lvlsEqH?`. -/
theorem dkx_lvlsEqQ (hT : KeepsExtTop T) (us vs : Handle) : DKX (@Ind.lvlsEq? RState T.I us vs) := by
  unfold Ind.lvlsEq?; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_lvlsEqQ)

theorem dkx_lvlEq (hT : KeepsExtTop T) : ∀ (fuel : Nat) (a b : Handle),
    DKX (@lvlEq RState T.I fuel a b) := by
  intro fuel
  induction fuel with
  | zero => intro a b; unfold lvlEq; dkY
  | succ fuel ih => intro a b; unfold lvlEq; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_lvlEq)

/-! ## The structure spines -/

theorem dkx_paramLevels_go : ∀ (lps : List Handle), DKX (@paramLevels.goF2 RState T.I lps) := by
  intro lps
  induction lps with
  | nil => (first | rw [@paramLevels.goF2.eq_1 RState T.I] | rw [@paramLevels.goF2.eq_2 RState T.I] | rw [@paramLevels.goF2.eq_3 RState T.I] | rw [@paramLevels.goF2.eq_4 RState T.I] | rw [@paramLevels.goF2.eq_5 RState T.I] | rw [@paramLevels.goF2.eq_6 RState T.I] | rw [paramLevels.goF2]); dkY
  | cons n nsF2 ih => (first | rw [@paramLevels.goF2.eq_1 RState T.I] | rw [@paramLevels.goF2.eq_2 RState T.I] | rw [@paramLevels.goF2.eq_3 RState T.I] | rw [@paramLevels.goF2.eq_4 RState T.I] | rw [@paramLevels.goF2.eq_5 RState T.I] | rw [@paramLevels.goF2.eq_6 RState T.I] | rw [paramLevels.goF2]); dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_paramLevels_go)

theorem dkx_paramLevels (hT : KeepsExtTop T) (lps : List Handle) : DKX (@paramLevelsF2 RState T.I lps) := by
  unfold paramLevelsF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_paramLevels)

theorem dkx_paramLevelsMk (lps : List Handle) : DKX (@paramLevelsMkF2 RState T.I lps) := by
  unfold paramLevelsMkF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_paramLevelsMk)

theorem dkx_structPsAt_go (o nP : Nat) : ∀ (n k : Nat),
    DKX (@structPsAt.goF2 RState T.I o nP n k) := by
  intro n
  induction n with
  | zero => intro k; (first | rw [@structPsAt.goF2.eq_1 RState T.I] | rw [@structPsAt.goF2.eq_2 RState T.I] | rw [@structPsAt.goF2.eq_3 RState T.I] | rw [@structPsAt.goF2.eq_4 RState T.I] | rw [@structPsAt.goF2.eq_5 RState T.I] | rw [@structPsAt.goF2.eq_6 RState T.I] | rw [structPsAt.goF2]); dkY
  | succ n ih => intro k; (first | rw [@structPsAt.goF2.eq_1 RState T.I] | rw [@structPsAt.goF2.eq_2 RState T.I] | rw [@structPsAt.goF2.eq_3 RState T.I] | rw [@structPsAt.goF2.eq_4 RState T.I] | rw [@structPsAt.goF2.eq_5 RState T.I] | rw [@structPsAt.goF2.eq_6 RState T.I] | rw [structPsAt.goF2]); dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_structPsAt_go)

theorem dkx_structPsAt (o nP : Nat) : DKX (@structPsAtF2 RState T.I o nP) := by
  unfold structPsAtF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_structPsAt)

theorem dkx_structCtorResidOk (hT : KeepsExtTop T) (Ty : Handle) (lps : List Handle)
    (nP o nIdx : Nat) (cbody : Handle) :
    DKX (@structCtorResidOkMkF2 RState T.I Ty lps nP o nIdx cbody) := by
  unfold structCtorResidOkMkF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_structCtorResidOk)

/-! ## The pre-block resolution checks -/

theorem dkx_fieldDomsResolve (fe₀ : EnvV) : ∀ l : List Handle,
    DKX (@fieldDomsResolveF2 RState T.I fe₀ l) := by
  intro l
  induction l with
  | nil => (first | rw [@fieldDomsResolveF2.eq_1 RState T.I] | rw [@fieldDomsResolveF2.eq_2 RState T.I] | rw [@fieldDomsResolveF2.eq_3 RState T.I] | rw [@fieldDomsResolveF2.eq_4 RState T.I] | rw [@fieldDomsResolveF2.eq_5 RState T.I] | rw [@fieldDomsResolveF2.eq_6 RState T.I] | rw [fieldDomsResolveF2]); dkY
  | cons x xs ih => (first | rw [@fieldDomsResolveF2.eq_1 RState T.I] | rw [@fieldDomsResolveF2.eq_2 RState T.I] | rw [@fieldDomsResolveF2.eq_3 RState T.I] | rw [@fieldDomsResolveF2.eq_4 RState T.I] | rw [@fieldDomsResolveF2.eq_5 RState T.I] | rw [@fieldDomsResolveF2.eq_6 RState T.I] | rw [fieldDomsResolveF2]); dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_fieldDomsResolve)

theorem dkx_idxArgsResolve (fe₀ : EnvV) : ∀ l : List Handle,
    DKX (@idxArgsResolveF2 RState T.I fe₀ l) := by
  intro l
  induction l with
  | nil => (first | rw [@idxArgsResolveF2.eq_1 RState T.I] | rw [@idxArgsResolveF2.eq_2 RState T.I] | rw [@idxArgsResolveF2.eq_3 RState T.I] | rw [@idxArgsResolveF2.eq_4 RState T.I] | rw [@idxArgsResolveF2.eq_5 RState T.I] | rw [@idxArgsResolveF2.eq_6 RState T.I] | rw [idxArgsResolveF2]); dkY
  | cons e esF2 ih => (first | rw [@idxArgsResolveF2.eq_1 RState T.I] | rw [@idxArgsResolveF2.eq_2 RState T.I] | rw [@idxArgsResolveF2.eq_3 RState T.I] | rw [@idxArgsResolveF2.eq_4 RState T.I] | rw [@idxArgsResolveF2.eq_5 RState T.I] | rw [@idxArgsResolveF2.eq_6 RState T.I] | rw [idxArgsResolveF2]); dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_idxArgsResolve)

theorem dkx_ensureSortK (hT : KeepsExtTop T) (fe : EnvV) (d : Nat) (i : Handle) :
    DKX (ensureSortK (T.K fe ConLecheX86.Prove.F7.fuelTop false) d i) := by
  unfold ensureSortK
  refine DKX.bind (fun σ v σ' h => (hT.1 fe ConLecheX86.Prove.F7.fuelTop false).2.2.1 d i σ v σ' h)
    (fun w => ?_)
  refine DKX.bind (Levels.DKX_get (st := RState.store)) (fun s => ?_)
  split
  · exact DKX.pure _
  · exact dkx_throwE _
  · exact dkx_throwE _

theorem dkx_ensureSortCore (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (fuel d : Nat)
    (e : Handle) : DKX (@Ind.ensureSortCore RState T.I mode fe fuel d e) := by
  unfold Ind.ensureSortCore
  rw [T.ensureSort_eq]
  exact dkx_ensureSortK T hT fe d e
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_ensureSortCore)

/-! ## The field and constructor stages -/

theorem dkx_checkStructDomsAt (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (off : Nat)
    (fvs doms : List Handle) : ∀ j : Nat,
    DKX (@checkStructDomsAt RState T.I mode fe off fvs doms j) := by
  intro j
  induction j with
  | zero => unfold checkStructDomsAt; dkY
  | succ j ih => unfold checkStructDomsAt; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_checkStructDomsAt)

theorem dkx_checkStructFieldSortsI (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV)
    (isProp large : Bool) (sh : Handle) (nP : Nat) (fvs idxArgs : List Handle) : ∀ j : Nat,
    DKX (@checkStructFieldSortsIF2 RState T.I mode fe isProp large sh nP fvs idxArgs j) := by
  intro j
  induction j with
  | zero => (first | rw [@checkStructFieldSortsIF2.eq_1 RState T.I] | rw [@checkStructFieldSortsIF2.eq_2 RState T.I] | rw [@checkStructFieldSortsIF2.eq_3 RState T.I] | rw [@checkStructFieldSortsIF2.eq_4 RState T.I] | rw [@checkStructFieldSortsIF2.eq_5 RState T.I] | rw [@checkStructFieldSortsIF2.eq_6 RState T.I] | rw [checkStructFieldSortsIF2]); dkY
  | succ j ih => (first | rw [@checkStructFieldSortsIF2.eq_1 RState T.I] | rw [@checkStructFieldSortsIF2.eq_2 RState T.I] | rw [@checkStructFieldSortsIF2.eq_3 RState T.I] | rw [@checkStructFieldSortsIF2.eq_4 RState T.I] | rw [@checkStructFieldSortsIF2.eq_5 RState T.I] | rw [@checkStructFieldSortsIF2.eq_6 RState T.I] | rw [checkStructFieldSortsIF2]); dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_checkStructFieldSortsI)

theorem dkx_checkSumCtor (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe₀ fe : EnvV) (Ty : Handle)
    (lps : List Handle) (nP nIdx : Nat) (resSort : Handle) (isProp large : Bool) (cvC : CValH)
    (nF : Nat) (cvTa : CValH) :
    DKX (@checkSumCtorMkF2 RState T.I mode fe₀ fe Ty lps nP nIdx resSort isProp large cvC nF cvTa) := by
  unfold checkSumCtorMkF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_checkSumCtor)

theorem dkx_checkSumCtors (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe₀ fe : EnvV) (Ty : Handle)
    (lps : List Handle) (nP nIdx : Nat) (resSort : Handle) (isProp large : Bool) (cvTa : CValH) :
    ∀ cs : List (CValH × Nat),
    DKX (@checkSumCtorsF2 RState T.I mode fe₀ fe Ty lps nP nIdx resSort isProp large cvTa cs) := by
  intro cs
  induction cs with
  | nil => (first | rw [@checkSumCtorsF2.eq_1 RState T.I] | rw [@checkSumCtorsF2.eq_2 RState T.I] | rw [@checkSumCtorsF2.eq_3 RState T.I] | rw [@checkSumCtorsF2.eq_4 RState T.I] | rw [@checkSumCtorsF2.eq_5 RState T.I] | rw [@checkSumCtorsF2.eq_6 RState T.I] | rw [checkSumCtorsF2]); dkY
  | cons c cs ih => (first | rw [@checkSumCtorsF2.eq_1 RState T.I] | rw [@checkSumCtorsF2.eq_2 RState T.I] | rw [@checkSumCtorsF2.eq_3 RState T.I] | rw [@checkSumCtorsF2.eq_4 RState T.I] | rw [@checkSumCtorsF2.eq_5 RState T.I] | rw [@checkSumCtorsF2.eq_6 RState T.I] | rw [checkSumCtorsF2]); dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_checkSumCtors)

theorem dkx_checkBlockCtors (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe₀ fe : EnvV)
    (p : BlockShape) : ∀ ms : List MemberShape,
    DKX (@checkBlockCtorsF2 RState T.I mode fe₀ fe p ms) := by
  intro ms
  induction ms with
  | nil => (first | rw [@checkBlockCtorsF2.eq_1 RState T.I] | rw [@checkBlockCtorsF2.eq_2 RState T.I] | rw [@checkBlockCtorsF2.eq_3 RState T.I] | rw [@checkBlockCtorsF2.eq_4 RState T.I] | rw [@checkBlockCtorsF2.eq_5 RState T.I] | rw [@checkBlockCtorsF2.eq_6 RState T.I] | rw [checkBlockCtorsF2]); dkY
  | cons m rest ih => (first | rw [@checkBlockCtorsF2.eq_1 RState T.I] | rw [@checkBlockCtorsF2.eq_2 RState T.I] | rw [@checkBlockCtorsF2.eq_3 RState T.I] | rw [@checkBlockCtorsF2.eq_4 RState T.I] | rw [@checkBlockCtorsF2.eq_5 RState T.I] | rw [@checkBlockCtorsF2.eq_6 RState T.I] | rw [checkBlockCtorsF2]); dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_checkBlockCtors)
