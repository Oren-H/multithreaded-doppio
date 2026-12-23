import ConLecheX86.M4b.IotaRead
import ConLecheX86.Prove.F11.EnvKeepRead
import ConLecheX86.Prove.F11.BelowKeep.DK
import ConLecheX86.Prove.Env.Step

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.DKA

namespace ConLecheX86.Prove.F11.BelowKeep.IotaRead

/-! ## The two store walks -/

theorem liftEnter_of {u : MemoPolicy} {amount x : Nat}
    (hgo : ∀ (c : Nat) (s : WS) (r : Handle) (s' : WS), liftGo u amount x c s = some (r, s') →
      ExtTop s.st s'.st)
    {c : Nat} {s : WS} {r : Handle} {s' : WS} (he : liftEnter u amount x c s = some (r, s')) :
    ExtTop s.st s'.st := by
  rw [liftEnter] at he
  split at he
  · wcloseB he
  · exact hgo _ _ _ _ he

/-- A binder's body: through `enter` below the saturation, as it is from there on. -/
theorem liftBody_of {u : MemoPolicy} {amount x : Nat}
    (hgo : ∀ (c : Nat) (s : WS) (r : Handle) (s' : WS), liftGo u amount x c s = some (r, s') →
      ExtTop s.st s'.st)
    {c : Nat} {s : WS} {r : Handle} {s' : WS}
    (he : (if c < satLbr then liftEnter u amount x (c + 1) s else some (x, s)) = some (r, s')) :
    ExtTop s.st s'.st := by
  split at he
  · exact liftEnter_of hgo he
  · wcloseB he

theorem liftGo_decl (u : MemoPolicy) (amount : Nat) :
    ∀ (h c : Nat) (s : WS) (r : Handle) (s' : WS),
      liftGo u amount h c s = some (r, s') → ExtTop s.st s'.st := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
  intro c s r s' hg
  rw [liftGo] at hg
  repeat' split at hg
  all_goals
    fwd [ws_internX,
      ws_withMemoX (fun _ _ hk => by
        repeat' split at hk
        all_goals fwd [liftEnter_of (ih _ (by assumption)), liftBody_of (ih _ (by assumption)), ws_internX]
        all_goals wcloseB hk)]
  all_goals wcloseB hg

theorem liftLBW_decl {u : MemoPolicy} {st st' : Store} {amount : Nat} {e r : Handle} {c : Nat}
    (hg : liftLBW u st amount e c = some (r, st')) : ExtTop st st' := by
  unfold liftLBW at hg
  repeat' split at hg
  all_goals fwd [liftGo_decl u amount _ _ _ _ _]
  all_goals wcloseB hg

theorem instLiftEnter_of {u : MemoPolicy} {vs : Array Handle} {x : Nat}
    (hgo : ∀ (d : Nat) (s : WS) (r : Handle) (s' : WS), instLiftGo u vs x d s = some (r, s') →
      ExtTop s.st s'.st)
    {d : Nat} {s : WS} {r : Handle} {s' : WS} (he : instLiftEnter u vs x d s = some (r, s')) :
    ExtTop s.st s'.st := by
  rw [instLiftEnter] at he
  split at he
  · wcloseB he
  · exact hgo _ _ _ _ he

/-- A binder's body: through `enter` below the saturation, as it is from there on. -/
theorem instLiftBody_of {u : MemoPolicy} {vs : Array Handle} {x : Nat}
    (hgo : ∀ (d : Nat) (s : WS) (r : Handle) (s' : WS), instLiftGo u vs x d s = some (r, s') →
      ExtTop s.st s'.st)
    {d : Nat} {s : WS} {r : Handle} {s' : WS}
    (he : (if d < satLbr then instLiftEnter u vs x (d + 1) s else some (x, s)) = some (r, s')) :
    ExtTop s.st s'.st := by
  split at he
  · exact instLiftEnter_of hgo he
  · wcloseB he

theorem instLiftGo_decl (u : MemoPolicy) (vs : Array Handle) :
    ∀ (h d : Nat) (s : WS) (r : Handle) (s' : WS),
      instLiftGo u vs h d s = some (r, s') → ExtTop s.st s'.st := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
  intro d s r s' hg
  rw [instLiftGo] at hg
  repeat' split at hg
  all_goals
    fwd [ws_internX, liftLBW_decl,
      ws_withMemoX (fun _ _ hk => by
        repeat' split at hk
        all_goals fwd [instLiftEnter_of (ih _ (by assumption)), instLiftBody_of (ih _ (by assumption)), ws_internX]
        all_goals wcloseB hk)]
  all_goals wcloseB hg

theorem instLiftW_decl {u : MemoPolicy} {st st' : Store} {e r : Handle} {vs : Array Handle} {d : Nat}
    (hg : instLiftW u st e vs d = some (r, st')) : ExtTop st st' := by
  unfold instLiftW at hg
  repeat' split at hg
  all_goals fwd [instLiftGo_decl u vs _ _ _ _ _]
  all_goals wcloseB hg

/-! ## The readers and makers `recsRead` reaches, at a tier -/

variable (T : TierI)

theorem dkr_viewApp (h : Handle) : DKX (@Ind.viewApp RState T.I h) := by unfold Ind.viewApp; dkY
theorem dkr_viewBVar (h : Handle) : DKX (@Ind.viewBVar RState T.I h) := by unfold Ind.viewBVar; dkY
theorem dkr_viewConst (h : Handle) : DKX (@Ind.viewConst RState T.I h) := by unfold Ind.viewConst; dkY
theorem dkr_viewLet (h : Handle) : DKX (@Ind.viewLet RState T.I h) := by unfold Ind.viewLet; dkY
theorem dkr_viewProj (h : Handle) : DKX (@Ind.viewProj RState T.I h) := by unfold Ind.viewProj; dkY
theorem dkr_viewL (h : Handle) : DKX (@Ind.viewL RState T.I h) := by unfold Ind.viewL; dkY
theorem dkr_viewLsLen (h : Handle) : DKX (@Ind.viewLsLen RState T.I h) := by unfold Ind.viewLsLen; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_viewApp)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_viewBVar)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_viewConst)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_viewLet)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_viewProj)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_viewL)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_viewLsLen)

/-- `lvlEq?` is the tier's `isEquivL`, which is `isEquivLH` (`TierI.isEquivL_eq`). -/
theorem dkr_lvlEqQ (u v : Handle) : DKX (@lvlEq? RState T.I u v) := by
  intro σ r σ' h
  have h' : isEquivLH u v σ = .ok (r, σ') := by
    rw [← T.isEquivL_eq]; exact h
  exact ConLecheX86.Prove.F11.BelowKeep.Levels.isEquivLH_dkX u v σ r σ' h'
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_lvlEqQ)

theorem dkr_lvlsEqHQ : ∀ (us vs : List Handle), DKX (@lvlsEqH? RState T.I us vs) := by
  intro us
  induction us with
  | nil => intro vs; cases vs <;> (rw [@lvlsEqH?.eq_def RState T.I]; dkY)
  | cons u us ih => intro vs; cases vs <;> (rw [@lvlsEqH?.eq_def RState T.I]; dkY)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_lvlsEqHQ)

theorem dkr_lvlsEqQ (us vs : Handle) : DKX (@lvlsEq? RState T.I us vs) := by unfold lvlsEq?; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_lvlsEqQ)

theorem dkr_paramLevels_go : ∀ (lps : List Handle), DKX (@paramLevels.go RState T.I lps) := by
  intro lps
  induction lps with
  | nil => rw [@paramLevels.go.eq_def RState T.I]; dkY
  | cons n ns ih => rw [@paramLevels.go.eq_def RState T.I]; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_paramLevels_go)

theorem dkr_paramLevels (lps : List Handle) : DKX (@paramLevels RState T.I lps) := by unfold paramLevels; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_paramLevels)

theorem dkr_zeroLevel : DKX (@zeroLevel RState T.I) := by unfold zeroLevel; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_zeroLevel)

theorem dkr_liftLooseBVarsFast (fuel amount c : Nat) (e : Handle) :
    DKX (@liftLooseBVarsFast RState T.I fuel amount c e) :=
  dkx_storeW T _ fun _ _ _ hr => liftLBW_decl hr
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_liftLooseBVarsFast)

theorem dkr_instantiateLiftFast (fuel : Nat) (e : Handle) (vs : Array Handle) (d : Nat) :
    DKX (@instantiateLiftFast RState T.I fuel e vs d) :=
  dkx_storeW T _ fun _ _ _ hr => instLiftW_decl hr
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_instantiateLiftFast)

theorem dkr_addWord (a b : Nat) : DKX (@addWord RState a b) := by unfold addWord; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_addWord)

theorem dkr_exprGetD (xs : List Handle) (i : Nat) : DKX (@exprGetD RState T.I xs i) := by unfold exprGetD; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_exprGetD)

theorem dkr_stripPis : ∀ (k : Nat) (h : Handle), DKX (@stripPis RState T.I k h) := by
  intro k
  induction k with
  | zero => intro h; rw [@stripPis.eq_def RState T.I]; dkY
  | succ k ih => intro h; rw [@stripPis.eq_def RState T.I]; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_stripPis)

theorem dkr_getAppFn : ∀ (fuel : Nat) (h : Handle), DKX (@getAppFn RState T.I fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro h; rw [@getAppFn.eq_def RState T.I]; dkY
  | succ k ih => intro h; rw [@getAppFn.eq_def RState T.I]; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_getAppFn)

theorem dkr_getAppArgs : ∀ (fuel : Nat) (h : Handle), DKX (@getAppArgs RState T.I fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro h; rw [@getAppArgs.eq_def RState T.I]; dkY
  | succ k ih => intro h; rw [@getAppArgs.eq_def RState T.I]; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_getAppArgs)

theorem dkr_exprDropVars : ∀ (n : Nat) (e : Handle), DKX (@exprDropVars RState T.I n e) := by
  intro n
  induction n with
  | zero => intro e; rw [@exprDropVars.eq_def RState T.I]; dkY
  | succ k ih => intro e; rw [@exprDropVars.eq_def RState T.I]; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_exprDropVars)

theorem dkr_piTele : ∀ (fuel : Nat) (h : Handle), DKX (@piTele RState T.I fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro h; rw [@piTele.eq_def RState T.I]; dkY
  | succ k ih => intro h; rw [@piTele.eq_def RState T.I]; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_piTele)

/-! ## `recsRead`'s own functions -/

theorem dkr_iotaFrame (cv : CValH) (mI rP : Nat) : DKX (@iotaFrame RState T.I cv mI rP) := by
  unfold iotaFrame; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_iotaFrame)

theorem dkr_isMinorAt (pre : List Handle) (mot q : Nat) : DKX (@isMinorAt RState T.I pre mot q) := by
  unfold isMinorAt; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_isMinorAt)

theorem dkr_minorsFrom (pre : List Handle) (mot : Nat) :
    ∀ (n q : Nat), pre.length - q = n → DKX (@minorsFrom RState T.I pre mot q) := by
  intro n
  induction n with
  | zero =>
    intro q hq
    rw [@minorsFrom.eq_def RState T.I]
    have : ¬ q < pre.length := by omega
    simp only [this, ↓reduceIte]
    exact DKX.pure _
  | succ n ih =>
    intro q hq
    rw [@minorsFrom.eq_def RState T.I]
    have hlt : q < pre.length := by omega
    simp only [hlt, ↓reduceIte]
    exact DKX.bind (dkr_isMinorAt T pre mot q) fun b =>
      DKX.bind (ih (q + 1) (by omega)) fun rest => by dkY
theorem dkr_minorsFrom' (pre : List Handle) (mot q : Nat) : DKX (@minorsFrom RState T.I pre mot q) :=
  dkr_minorsFrom T pre mot _ q rfl
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_minorsFrom')

theorem dkr_iotaRecMajor (pre doms : List Handle) (nIdx rP k : Nat) :
    DKX (@iotaRecMajor RState T.I pre doms nIdx rP k) := by
  unfold iotaRecMajor; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_iotaRecMajor)

theorem dkr_iotaRecOf (cv : CValH) (mI rP : Nat) : DKX (@iotaRecOf RState T.I cv mI rP) := by
  unfold iotaRecOf; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_iotaRecOf)

theorem dkr_liftFieldDoms (amt : Nat) : ∀ (l : List Handle) (j : Nat), DKX (@liftFieldDoms RState T.I amt l j) := by
  intro l
  induction l with
  | nil => intro j; rw [@liftFieldDoms.eq_def RState T.I]; dkY
  | cons d ds ih => intro j; rw [@liftFieldDoms.eq_def RState T.I]; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_liftFieldDoms)

theorem dkr_liftIdxArgs (amt nT nF : Nat) : ∀ (l : List Handle), DKX (@liftIdxArgs RState T.I amt nT nF l) := by
  intro l
  induction l with
  | nil => rw [@liftIdxArgs.eq_def RState T.I]; dkY
  | cons a as ih => rw [@liftIdxArgs.eq_def RState T.I]; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_liftIdxArgs)

theorem dkr_iotaPartsOfAt (rr : IotaRec) (rP nIdx i : Nat) (rl : RecRuleH) :
    DKX (@iotaPartsOfAt RState T.I rr rP nIdx i rl) := by
  unfold iotaPartsOfAt; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_iotaPartsOfAt)

theorem dkr_ctorLevelsAt (rl : RecRuleH) (lps : List Handle) : DKX (@ctorLevelsAt RState T.I rl lps) := by
  unfold ctorLevelsAt; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_ctorLevelsAt)

theorem dkr_iotaBVars (rP n : Nat) : ∀ (m i : Nat), n - i = m → DKX (@iotaBVars RState T.I rP n i) := by
  intro m
  induction m with
  | zero =>
    intro i hi
    rw [@iotaBVars.eq_def RState T.I]
    have : ¬ i < n := by omega
    simp only [this, ↓reduceIte]
    exact DKX.pure _
  | succ m ih =>
    intro i hi
    rw [@iotaBVars.eq_def RState T.I]
    have hlt : i < n := by omega
    simp only [hlt, ↓reduceIte]
    exact DKX.bind (dkx_internBVarE T _) fun b =>
      DKX.bind (ih (i + 1) (by omega)) fun rest => DKX.pure _
theorem dkr_iotaBVars' (rP n i : Nat) : DKX (@iotaBVars RState T.I rP n i) := dkr_iotaBVars T rP n _ i rfl
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_iotaBVars')

theorem dkr_iotaParamsAt (rl : RecRuleH) (rP cnP : Nat) : DKX (@iotaParamsAt RState T.I rl rP cnP) := by
  unfold iotaParamsAt; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_iotaParamsAt)

theorem dkr_iotaPartsAtBody (cnP mI rP : Nat) (rl : RecRuleH) (lvls : Handle) (params pd : List Handle)
    (ctorBody : Handle) : DKX (@iotaPartsAtBody RState T.I cnP mI rP rl lvls params pd ctorBody) := by
  unfold iotaPartsAtBody; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_iotaPartsAtBody)

theorem dkr_iotaPartsAt (cvj : CValH) (cnP mI rP : Nat) (rl : RecRuleH) :
    DKX (@iotaPartsAt RState T.I cvj cnP mI rP rl) := by
  unfold iotaPartsAt; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_iotaPartsAt)

theorem dkr_lvlEq : ∀ (fuel : Nat) (a b : Handle), DKX (@lvlEq RState T.I fuel a b) := by
  intro fuel
  induction fuel with
  | zero => intro a b; rw [@lvlEq.eq_def RState T.I]; dkY
  | succ k ih => intro a b; rw [@lvlEq.eq_def RState T.I]; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_lvlEq)

theorem dkr_topName (x : String) : DKX (@topName RState T.I x) := by unfold topName; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_topName)

theorem dkr_annWitness (fe : EnvV) (D : Handle) : DKX (@annWitness RState T.I fe D) := by
  unfold annWitness; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_annWitness)

theorem dkr_annIdentBody (fe : EnvV) (p p' : Handle) (arity : Nat) (b : Handle) :
    DKX (@annIdentBody RState T.I fe p p' arity b) := by
  unfold annIdentBody; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_annIdentBody)

theorem dkr_annIdentVal (fe : EnvV) (lps : List Handle) (arity : Nat) (v : Handle) :
    DKX (@annIdentVal RState T.I fe lps arity v) := by
  unfold annIdentVal; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_annIdentVal)

theorem dkr_annIdent (fe : EnvV) (n : Handle) (arity : Nat) : DKX (@annIdent RState T.I fe n arity) := by
  unfold annIdent; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_annIdent)

theorem dkr_annEq (fe : EnvV) : ∀ (fuel : Nat) (s c : Handle), DKX (@annEq RState T.I fe fuel s c) := by
  intro fuel
  induction fuel with
  | zero => intro s c; rw [@annEq.eq_def RState T.I]; dkY
  | succ k ih => intro s c; rw [@annEq.eq_def RState T.I]; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_annEq)

theorem dkr_listLvlEq : ∀ (as bs : List Handle), DKX (@listLvlEq RState T.I as bs) := by
  intro as
  induction as with
  | nil => intro bs; cases bs <;> (rw [@listLvlEq.eq_def RState T.I]; dkY)
  | cons a as ih => intro bs; cases bs <;> (rw [@listLvlEq.eq_def RState T.I]; dkY)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_listLvlEq)

theorem dkr_listAnnEq (fe : EnvV) : ∀ (as bs : List Handle), DKX (@listAnnEq RState T.I fe as bs) := by
  intro as
  induction as with
  | nil => intro bs; cases bs <;> (rw [@listAnnEq.eq_def RState T.I]; dkY)
  | cons a as ih => intro bs; cases bs <;> (rw [@listAnnEq.eq_def RState T.I]; dkY)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_listAnnEq)

theorem dkr_paramsAnnEq (fe : EnvV) (cnP : Nat) (cv : CValH) (pd : List Handle) :
    DKX (@paramsAnnEq RState T.I fe cnP cv pd) := by
  unfold paramsAnnEq; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_paramsAnnEq)

theorem dkr_iotaPartsRel (fe : EnvV) (cnP : Nat) (cv : CValH) (rl : RecRuleH) (p' p : IIotaParts)
    (pd : List Handle) : DKX (@iotaPartsRel RState T.I fe cnP cv rl p' p pd) := by
  unfold iotaPartsRel; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_iotaPartsRel)

theorem dkr_ruleReads (fe : EnvV) (cv : CValH) (rr : Option IotaRec) (mI rP i : Nat) (rl : RecRuleH) :
    DKX (@ruleReads RState T.I fe cv rr mI rP i rl) := by
  unfold ruleReads; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_ruleReads)

theorem dkr_rulesRead (fe : EnvV) (cv : CValH) (rr : Option IotaRec) (mI rP : Nat) :
    ∀ (l : List RecRuleH) (i : Nat), DKX (@rulesRead RState T.I fe cv rr mI rP l i) := by
  intro l
  induction l with
  | nil => intro i; rw [@rulesRead.eq_def RState T.I]; dkY
  | cons rl rest ih => intro i; rw [@rulesRead.eq_def RState T.I]; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_rulesRead)

theorem dkr_recReads (fe : EnvV) (ci : CInfoH) : DKX (@recReads RState T.I fe ci) := by
  unfold recReads; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkr_recReads)

/-- **`recsRead` declares nothing**, at every tier (no hypothesis on the tier). -/
theorem dkr_recsRead (fe : EnvV) : ∀ (l : List CInfoH), DKX (@recsRead RState T.I fe l) := by
  intro l
  induction l with
  | nil => rw [@recsRead.eq_def RState T.I]; dkY
  | cons ci rest ih => rw [@recsRead.eq_def RState T.I]; dkY

/-- **An accepting run of `recsRead` extends the store and keeps every node below the old top**, at every
tier (no hypothesis on the tier). -/
theorem recsRead_extTop {fe : EnvV} {cs : List CInfoH} {σ σ' : RState} {v : Bool}
    (h : @recsRead RState T.I fe cs σ = .ok (v, σ')) : ExtTop σ.store σ'.store :=
  dkr_recsRead T fe cs σ v σ' h

end ConLecheX86.Prove.F11.BelowKeep.IotaRead
