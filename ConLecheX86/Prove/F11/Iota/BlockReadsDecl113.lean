import ConLecheX86.M4b.IotaRead
import ConLecheX86.Prove.F11.EnvKeepRead
import ConLecheX86.Prove.F11.DgenDeclKeepA
import ConLecheX86.Prove.F11.DgenDeclKeepB
import ConLecheX86.Prove.Env.Step

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.DeclKeepA

namespace ConLecheX86.Prove.F11.BlockReadsDecl

/-! ## The two store walks -/

theorem liftEnter_of {u : MemoPolicy} {amount x : Nat}
    (hgo : ∀ (c : Nat) (s : WS) (r : Handle) (s' : WS), liftGo u amount x c s = some (r, s') →
      DeclFlags s.st s'.st)
    {c : Nat} {s : WS} {r : Handle} {s' : WS} (he : liftEnter u amount x c s = some (r, s')) :
    DeclFlags s.st s'.st := by
  rw [liftEnter] at he
  split at he
  · wclose he
  · exact hgo _ _ _ _ he

/-- A binder's body: through `enter` below the saturation, as it is from there on. -/
theorem liftBody_of {u : MemoPolicy} {amount x : Nat}
    (hgo : ∀ (c : Nat) (s : WS) (r : Handle) (s' : WS), liftGo u amount x c s = some (r, s') →
      DeclFlags s.st s'.st)
    {c : Nat} {s : WS} {r : Handle} {s' : WS}
    (he : (if c < satLbr then liftEnter u amount x (c + 1) s else some (x, s)) = some (r, s')) :
    DeclFlags s.st s'.st := by
  split at he
  · exact liftEnter_of hgo he
  · wclose he

theorem liftGo_decl (u : MemoPolicy) (amount : Nat) :
    ∀ (h c : Nat) (s : WS) (r : Handle) (s' : WS),
      liftGo u amount h c s = some (r, s') → DeclFlags s.st s'.st := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
  intro c s r s' hg
  rw [liftGo] at hg
  repeat' split at hg
  all_goals
    fwd [ws_intern,
      ws_withMemo (fun _ _ hk => by
        repeat' split at hk
        all_goals fwd [liftEnter_of (ih _ (by assumption)), liftBody_of (ih _ (by assumption)), ws_intern]
        all_goals wclose hk)]
  all_goals wclose hg

theorem liftLBW_decl {u : MemoPolicy} {st st' : Store} {amount : Nat} {e r : Handle} {c : Nat}
    (hg : liftLBW u st amount e c = some (r, st')) : DeclFlags st st' := by
  unfold liftLBW at hg
  repeat' split at hg
  all_goals fwd [liftGo_decl u amount _ _ _ _ _]
  all_goals wclose hg

theorem instLiftEnter_of {u : MemoPolicy} {vs : Array Handle} {x : Nat}
    (hgo : ∀ (d : Nat) (s : WS) (r : Handle) (s' : WS), instLiftGo u vs x d s = some (r, s') →
      DeclFlags s.st s'.st)
    {d : Nat} {s : WS} {r : Handle} {s' : WS} (he : instLiftEnter u vs x d s = some (r, s')) :
    DeclFlags s.st s'.st := by
  rw [instLiftEnter] at he
  split at he
  · wclose he
  · exact hgo _ _ _ _ he

/-- A binder's body: through `enter` below the saturation, as it is from there on. -/
theorem instLiftBody_of {u : MemoPolicy} {vs : Array Handle} {x : Nat}
    (hgo : ∀ (d : Nat) (s : WS) (r : Handle) (s' : WS), instLiftGo u vs x d s = some (r, s') →
      DeclFlags s.st s'.st)
    {d : Nat} {s : WS} {r : Handle} {s' : WS}
    (he : (if d < satLbr then instLiftEnter u vs x (d + 1) s else some (x, s)) = some (r, s')) :
    DeclFlags s.st s'.st := by
  split at he
  · exact instLiftEnter_of hgo he
  · wclose he

theorem instLiftGo_decl (u : MemoPolicy) (vs : Array Handle) :
    ∀ (h d : Nat) (s : WS) (r : Handle) (s' : WS),
      instLiftGo u vs h d s = some (r, s') → DeclFlags s.st s'.st := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
  intro d s r s' hg
  rw [instLiftGo] at hg
  repeat' split at hg
  all_goals
    fwd [ws_intern, liftLBW_decl,
      ws_withMemo (fun _ _ hk => by
        repeat' split at hk
        all_goals fwd [instLiftEnter_of (ih _ (by assumption)), instLiftBody_of (ih _ (by assumption)), ws_intern]
        all_goals wclose hk)]
  all_goals wclose hg

theorem instLiftW_decl {u : MemoPolicy} {st st' : Store} {e r : Handle} {vs : Array Handle} {d : Nat}
    (hg : instLiftW u st e vs d = some (r, st')) : DeclFlags st st' := by
  unfold instLiftW at hg
  repeat' split at hg
  all_goals fwd [instLiftGo_decl u vs _ _ _ _ _]
  all_goals wclose hg

/-! ## The readers and makers `recsRead` reaches, at a tier -/

variable (T : TierI)

theorem dk_viewApp (h : Handle) : DK (@Ind.viewApp RState T.I h) := by unfold Ind.viewApp; dkA
theorem dk_viewBVar (h : Handle) : DK (@Ind.viewBVar RState T.I h) := by unfold Ind.viewBVar; dkA
theorem dk_viewConst (h : Handle) : DK (@Ind.viewConst RState T.I h) := by unfold Ind.viewConst; dkA
theorem dk_viewLet (h : Handle) : DK (@Ind.viewLet RState T.I h) := by unfold Ind.viewLet; dkA
theorem dk_viewProj (h : Handle) : DK (@Ind.viewProj RState T.I h) := by unfold Ind.viewProj; dkA
theorem dk_viewL (h : Handle) : DK (@Ind.viewL RState T.I h) := by unfold Ind.viewL; dkA
theorem dk_viewLsLen (h : Handle) : DK (@Ind.viewLsLen RState T.I h) := by unfold Ind.viewLsLen; dkA
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_viewApp)
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_viewBVar)
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_viewConst)
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_viewLet)
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_viewProj)
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_viewL)
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_viewLsLen)

/-- `lvlEq?` is the tier's `isEquivL`, which is `isEquivLH` (`TierI.isEquivL_eq`). -/
theorem dk_lvlEqQ (u v : Handle) : DK (@lvlEq? RState T.I u v) := by
  intro σ r σ' h
  have h' : isEquivLH u v σ = .ok (r, σ') := by
    rw [← T.isEquivL_eq]; exact h
  exact DgenDeclKeepB.isEquivLH_dk u v σ r σ' h'
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_lvlEqQ)

theorem dk_lvlsEqHQ : ∀ (us vs : List Handle), DK (@lvlsEqH? RState T.I us vs) := by
  intro us
  induction us with
  | nil => intro vs; cases vs <;> (rw [@lvlsEqH?.eq_def RState T.I]; dkA)
  | cons u us ih => intro vs; cases vs <;> (rw [@lvlsEqH?.eq_def RState T.I]; dkA)
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_lvlsEqHQ)

theorem dk_lvlsEqQ (us vs : Handle) : DK (@lvlsEq? RState T.I us vs) := by unfold lvlsEq?; dkA
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_lvlsEqQ)

theorem dk_paramLevels_go : ∀ (lps : List Handle), DK (@paramLevels.go RState T.I lps) := by
  intro lps
  induction lps with
  | nil => rw [@paramLevels.go.eq_def RState T.I]; dkA
  | cons n ns ih => rw [@paramLevels.go.eq_def RState T.I]; dkA
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_paramLevels_go)

theorem dk_paramLevels (lps : List Handle) : DK (@paramLevels RState T.I lps) := by unfold paramLevels; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_paramLevels)

theorem dk_zeroLevel : DK (@zeroLevel RState T.I) := by unfold zeroLevel; dkA
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_zeroLevel)

theorem dk_liftLooseBVarsFast (fuel amount c : Nat) (e : Handle) :
    DK (@liftLooseBVarsFast RState T.I fuel amount c e) :=
  dk_storeW T _ fun _ _ _ hr => liftLBW_decl hr
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_liftLooseBVarsFast)

theorem dk_instantiateLiftFast (fuel : Nat) (e : Handle) (vs : Array Handle) (d : Nat) :
    DK (@instantiateLiftFast RState T.I fuel e vs d) :=
  dk_storeW T _ fun _ _ _ hr => instLiftW_decl hr
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_instantiateLiftFast)

theorem dk_addWord (a b : Nat) : DK (@addWord RState a b) := by unfold addWord; dkA
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_addWord)

theorem dk_exprGetD (xs : List Handle) (i : Nat) : DK (@exprGetD RState T.I xs i) := by unfold exprGetD; dkA
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_exprGetD)

theorem dk_stripPis : ∀ (k : Nat) (h : Handle), DK (@stripPis RState T.I k h) := by
  intro k
  induction k with
  | zero => intro h; rw [@stripPis.eq_def RState T.I]; dkA
  | succ k ih => intro h; rw [@stripPis.eq_def RState T.I]; dkA
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_stripPis)

theorem dk_getAppFn : ∀ (fuel : Nat) (h : Handle), DK (@getAppFn RState T.I fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro h; rw [@getAppFn.eq_def RState T.I]; dkA
  | succ k ih => intro h; rw [@getAppFn.eq_def RState T.I]; dkA
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_getAppFn)

theorem dk_getAppArgs : ∀ (fuel : Nat) (h : Handle), DK (@getAppArgs RState T.I fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro h; rw [@getAppArgs.eq_def RState T.I]; dkA
  | succ k ih => intro h; rw [@getAppArgs.eq_def RState T.I]; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_getAppArgs)

theorem dk_exprDropVars : ∀ (n : Nat) (e : Handle), DK (@exprDropVars RState T.I n e) := by
  intro n
  induction n with
  | zero => intro e; rw [@exprDropVars.eq_def RState T.I]; dkA
  | succ k ih => intro e; rw [@exprDropVars.eq_def RState T.I]; dkA
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_exprDropVars)

theorem dk_piTele : ∀ (fuel : Nat) (h : Handle), DK (@piTele RState T.I fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro h; rw [@piTele.eq_def RState T.I]; dkA
  | succ k ih => intro h; rw [@piTele.eq_def RState T.I]; dkA
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_piTele)

/-! ## `recsRead`'s own functions -/

theorem dk_iotaFrame (cv : CValH) (mI rP : Nat) : DK (@iotaFrame RState T.I cv mI rP) := by
  unfold iotaFrame; dkA
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_iotaFrame)

theorem dk_isMinorAt (pre : List Handle) (mot q : Nat) : DK (@isMinorAt RState T.I pre mot q) := by
  unfold isMinorAt; dkA
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_isMinorAt)

theorem dk_minorsFrom (pre : List Handle) (mot : Nat) :
    ∀ (n q : Nat), pre.length - q = n → DK (@minorsFrom RState T.I pre mot q) := by
  intro n
  induction n with
  | zero =>
    intro q hq
    rw [@minorsFrom.eq_def RState T.I]
    have : ¬ q < pre.length := by omega
    simp only [this, ↓reduceIte]
    exact DK.pure _
  | succ n ih =>
    intro q hq
    rw [@minorsFrom.eq_def RState T.I]
    have hlt : q < pre.length := by omega
    simp only [hlt, ↓reduceIte]
    exact DK.bind (dk_isMinorAt T pre mot q) fun b =>
      DK.bind (ih (q + 1) (by omega)) fun rest => by dkA
theorem dk_minorsFrom' (pre : List Handle) (mot q : Nat) : DK (@minorsFrom RState T.I pre mot q) :=
  dk_minorsFrom T pre mot _ q rfl
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_minorsFrom')

theorem dk_iotaRecMajor (pre doms : List Handle) (nIdx rP k : Nat) :
    DK (@iotaRecMajor RState T.I pre doms nIdx rP k) := by
  unfold iotaRecMajor; dkA
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_iotaRecMajor)

theorem dk_iotaRecOf (cv : CValH) (mI rP : Nat) : DK (@iotaRecOf RState T.I cv mI rP) := by
  unfold iotaRecOf; dkA
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_iotaRecOf)

theorem dk_liftFieldDoms (amt : Nat) : ∀ (l : List Handle) (j : Nat), DK (@liftFieldDoms RState T.I amt l j) := by
  intro l
  induction l with
  | nil => intro j; rw [@liftFieldDoms.eq_def RState T.I]; dkA
  | cons d ds ih => intro j; rw [@liftFieldDoms.eq_def RState T.I]; dkA
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_liftFieldDoms)

theorem dk_liftIdxArgs (amt nT nF : Nat) : ∀ (l : List Handle), DK (@liftIdxArgs RState T.I amt nT nF l) := by
  intro l
  induction l with
  | nil => rw [@liftIdxArgs.eq_def RState T.I]; dkA
  | cons a as ih => rw [@liftIdxArgs.eq_def RState T.I]; dkA
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_liftIdxArgs)

theorem dk_iotaPartsOfAt (rr : IotaRec) (rP nIdx i : Nat) (rl : RecRuleH) :
    DK (@iotaPartsOfAt RState T.I rr rP nIdx i rl) := by
  unfold iotaPartsOfAt; dkA
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_iotaPartsOfAt)

theorem dk_ctorLevelsAt (rl : RecRuleH) (lps : List Handle) : DK (@ctorLevelsAt RState T.I rl lps) := by
  unfold ctorLevelsAt; dkA
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_ctorLevelsAt)

theorem dk_iotaBVars (rP n : Nat) : ∀ (m i : Nat), n - i = m → DK (@iotaBVars RState T.I rP n i) := by
  intro m
  induction m with
  | zero =>
    intro i hi
    rw [@iotaBVars.eq_def RState T.I]
    have : ¬ i < n := by omega
    simp only [this, ↓reduceIte]
    exact DK.pure _
  | succ m ih =>
    intro i hi
    rw [@iotaBVars.eq_def RState T.I]
    have hlt : i < n := by omega
    simp only [hlt, ↓reduceIte]
    exact DK.bind (dk_internBVarE T _) fun b =>
      DK.bind (ih (i + 1) (by omega)) fun rest => DK.pure _
theorem dk_iotaBVars' (rP n i : Nat) : DK (@iotaBVars RState T.I rP n i) := dk_iotaBVars T rP n _ i rfl
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_iotaBVars')

theorem dk_iotaParamsAt (rl : RecRuleH) (rP cnP : Nat) : DK (@iotaParamsAt RState T.I rl rP cnP) := by
  unfold iotaParamsAt; dkA
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_iotaParamsAt)

theorem dk_iotaPartsAtBody (cnP mI rP : Nat) (rl : RecRuleH) (lvls : Handle) (params pd : List Handle)
    (ctorBody : Handle) : DK (@iotaPartsAtBody RState T.I cnP mI rP rl lvls params pd ctorBody) := by
  unfold iotaPartsAtBody; dkA
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_iotaPartsAtBody)

theorem dk_iotaPartsAt (cvj : CValH) (cnP mI rP : Nat) (rl : RecRuleH) :
    DK (@iotaPartsAt RState T.I cvj cnP mI rP rl) := by
  unfold iotaPartsAt; dkA
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_iotaPartsAt)

theorem dk_lvlEq : ∀ (fuel : Nat) (a b : Handle), DK (@lvlEq RState T.I fuel a b) := by
  intro fuel
  induction fuel with
  | zero => intro a b; rw [@lvlEq.eq_def RState T.I]; dkA
  | succ k ih => intro a b; rw [@lvlEq.eq_def RState T.I]; dkA
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_lvlEq)

theorem dk_topName (x : String) : DK (@topName RState T.I x) := by unfold topName; dkA
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_topName)

theorem dk_annWitness (fe : EnvV) (D : Handle) : DK (@annWitness RState T.I fe D) := by
  unfold annWitness; dkA
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_annWitness)

theorem dk_annIdentBody (fe : EnvV) (p p' : Handle) (arity : Nat) (b : Handle) :
    DK (@annIdentBody RState T.I fe p p' arity b) := by
  unfold annIdentBody; dkA
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_annIdentBody)

theorem dk_annIdentVal (fe : EnvV) (lps : List Handle) (arity : Nat) (v : Handle) :
    DK (@annIdentVal RState T.I fe lps arity v) := by
  unfold annIdentVal; dkA
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_annIdentVal)

theorem dk_annIdent (fe : EnvV) (n : Handle) (arity : Nat) : DK (@annIdent RState T.I fe n arity) := by
  unfold annIdent; dkA
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_annIdent)

theorem dk_annEq (fe : EnvV) : ∀ (fuel : Nat) (s c : Handle), DK (@annEq RState T.I fe fuel s c) := by
  intro fuel
  induction fuel with
  | zero => intro s c; rw [@annEq.eq_def RState T.I]; dkA
  | succ k ih => intro s c; rw [@annEq.eq_def RState T.I]; dkA
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_annEq)

theorem dk_listLvlEq : ∀ (as bs : List Handle), DK (@listLvlEq RState T.I as bs) := by
  intro as
  induction as with
  | nil => intro bs; cases bs <;> (rw [@listLvlEq.eq_def RState T.I]; dkA)
  | cons a as ih => intro bs; cases bs <;> (rw [@listLvlEq.eq_def RState T.I]; dkA)
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_listLvlEq)

theorem dk_listAnnEq (fe : EnvV) : ∀ (as bs : List Handle), DK (@listAnnEq RState T.I fe as bs) := by
  intro as
  induction as with
  | nil => intro bs; cases bs <;> (rw [@listAnnEq.eq_def RState T.I]; dkA)
  | cons a as ih => intro bs; cases bs <;> (rw [@listAnnEq.eq_def RState T.I]; dkA)
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_listAnnEq)

theorem dk_paramsAnnEq (fe : EnvV) (cnP : Nat) (cv : CValH) (pd : List Handle) :
    DK (@paramsAnnEq RState T.I fe cnP cv pd) := by
  unfold paramsAnnEq; dkA
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_paramsAnnEq)

theorem dk_iotaPartsRel (fe : EnvV) (cnP : Nat) (cv : CValH) (rl : RecRuleH) (p' p : IIotaParts)
    (pd : List Handle) : DK (@iotaPartsRel RState T.I fe cnP cv rl p' p pd) := by
  unfold iotaPartsRel; dkA
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_iotaPartsRel)

theorem dk_ruleReads (fe : EnvV) (cv : CValH) (rr : Option IotaRec) (mI rP i : Nat) (rl : RecRuleH) :
    DK (@ruleReads RState T.I fe cv rr mI rP i rl) := by
  unfold ruleReads; dkA
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_ruleReads)

theorem dk_rulesRead (fe : EnvV) (cv : CValH) (rr : Option IotaRec) (mI rP : Nat) :
    ∀ (l : List RecRuleH) (i : Nat), DK (@rulesRead RState T.I fe cv rr mI rP l i) := by
  intro l
  induction l with
  | nil => intro i; rw [@rulesRead.eq_def RState T.I]; dkA
  | cons rl rest ih => intro i; rw [@rulesRead.eq_def RState T.I]; dkA
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_rulesRead)

theorem dk_recReads (fe : EnvV) (ci : CInfoH) : DK (@recReads RState T.I fe ci) := by
  unfold recReads; dkA
local macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_recReads)

/-- **`recsRead` declares nothing**, at every tier (no hypothesis on the tier). -/
theorem dk_recsRead (fe : EnvV) : ∀ (l : List CInfoH), DK (@recsRead RState T.I fe l) := by
  intro l
  induction l with
  | nil => rw [@recsRead.eq_def RState T.I]; dkA
  | cons ci rest ih => rw [@recsRead.eq_def RState T.I]; dkA

/-! ## The row's form -/

/-- **`ib_block_reads`' model keeps the declaration numbers of the block's names**: an accepting run of
`blockReadsC`'s model `fun x fe => @recsRead RState T.I fe x.cs` leaves `declOf` at every constant's name of
`cs` as it found it. -/
theorem recsRead_declKept {fe : EnvV} {cs : List CInfoH} {σ σ' : RState} {v : Bool}
    (h : @recsRead RState T.I fe cs σ = .ok (v, σ')) :
    ∀ c ∈ cs, σ'.store.declOf c.cv.name = σ.store.declOf c.cv.name := by
  intro c _
  exact ConLecheX86.Prove.Env.declOf_eq (DeclFlags.parts (dk_recsRead T fe cs σ v σ' h)).1 _

/-- The three numbers, as `StoreStep` asks them (`DeclFlags.parts`). -/
theorem recsRead_flags {fe : EnvV} {cs : List CInfoH} {σ σ' : RState} {v : Bool}
    (h : @recsRead RState T.I fe cs σ = .ok (v, σ')) : DeclFlags σ.store σ'.store :=
  dk_recsRead T fe cs σ v σ' h

end ConLecheX86.Prove.F11.BlockReadsDecl
