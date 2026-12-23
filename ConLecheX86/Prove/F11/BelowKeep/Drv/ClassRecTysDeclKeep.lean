import ConLecheX86.Prove.F11.Drv.PrefixBindersDeclKeep
import ConLecheX86.Prove.F11.Drv.ClassRecsRulesDeclKeep
import ConLecheX86.Prove.F11.Drv.OpenPisDeclKeep
import ConLecheX86.Prove.F11.Drv.ReduceMembersDeclKeep
import ConLecheX86.Prove.F11.Drv.BlockDeclKeepShared
import ConLecheX86.Prove.F11.BelowKeep.Arms
import ConLecheX86.Prove.F11.BelowKeep.ArmsAxioms
import ConLecheX86.Prove.F11.BelowKeep.Base
import ConLecheX86.Prove.F11.BelowKeep.Blk.InstallDeclKeep
import ConLecheX86.Prove.F11.BelowKeep.BlockDelta
import ConLecheX86.Prove.F11.BelowKeep.Bodies
import ConLecheX86.Prove.F11.BelowKeep.ClassLiveRun
import ConLecheX86.Prove.F11.BelowKeep.ClassWalk
import ConLecheX86.Prove.F11.BelowKeep.DK
import ConLecheX86.Prove.F11.BelowKeep.Defeq
import ConLecheX86.Prove.F11.BelowKeep.Drv.CheckBlockDeclKeep
import ConLecheX86.Prove.F11.BelowKeep.EnvDecOK
import ConLecheX86.Prove.F11.BelowKeep.IndRoute
import ConLecheX86.Prove.F11.BelowKeep.IndRoute2
import ConLecheX86.Prove.F11.BelowKeep.Infer
import ConLecheX86.Prove.F11.BelowKeep.Iota
import ConLecheX86.Prove.F11.BelowKeep.IotaRead
import ConLecheX86.Prove.F11.BelowKeep.Levels
import ConLecheX86.Prove.F11.BelowKeep.M3a
import ConLecheX86.Prove.F11.BelowKeep.M3aShared
import ConLecheX86.Prove.F11.BelowKeep.M3c
import ConLecheX86.Prove.F11.BelowKeep.NatPins.Tier
import ConLecheX86.Prove.F11.BelowKeep.NatPins.Walk
import ConLecheX86.Prove.F11.BelowKeep.NestAnch
import ConLecheX86.Prove.F11.BelowKeep.NestAnchRead
import ConLecheX86.Prove.F11.BelowKeep.NestLiveC
import ConLecheX86.Prove.F11.BelowKeep.NestLiveClosed
import ConLecheX86.Prove.F11.BelowKeep.NestLivePos
import ConLecheX86.Prove.F11.BelowKeep.NestWalk
import ConLecheX86.Prove.F11.BelowKeep.PosWalk
import ConLecheX86.Prove.F11.BelowKeep.PropPW
import ConLecheX86.Prove.F11.BelowKeep.QuotAt
import ConLecheX86.Prove.F11.BelowKeep.QuotAtJoin
import ConLecheX86.Prove.F11.BelowKeep.QuotAtWalk
import ConLecheX86.Prove.F11.BelowKeep.Replace
import ConLecheX86.Prove.F11.BelowKeep.Shared
import ConLecheX86.Prove.F11.BelowKeep.Tier
import ConLecheX86.Prove.F11.BelowKeep.WhnfCore
import ConLecheX86.Prove.F11.BelowKeep.Drv.PrefixBindersDeclKeep
import ConLecheX86.Prove.F11.BelowKeep.Drv.ClassRecsRulesDeclKeep
import ConLecheX86.Prove.F11.BelowKeep.Drv.ReduceMembersDeclKeep

open Kraken.X64

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.BelowKeep.Drv.DeclKeepCRT
open ConLecheX86.Prove.F11.BelowKeep.ArmsKeep
open ConLecheX86.Prove.F11.BelowKeep
open ConLecheX86.Prove.F11.BelowKeep.Blk.InstKeep
open ConLecheX86.Prove.F11.BelowKeep.IndRoute
open ConLecheX86.Prove.F11.BelowKeep.Bodies
open ConLecheX86.Prove.F11.BelowKeep.ClassLiveRun
open ConLecheX86.Prove.F11.BelowKeep.ClassWalk
open ConLecheX86.Prove.F11.BelowKeep.DKA
open ConLecheX86.Prove.F11.BelowKeep.Defeq
open ConLecheX86.Prove.F11.BelowKeep.Drv.DeclKeep
open ConLecheX86.Prove.F11.BelowKeep.TierLaw
open ConLecheX86.Prove.F11.BelowKeep.Infer
open ConLecheX86.Prove.F11.BelowKeep.Iota
open ConLecheX86.Prove.F11.BelowKeep.IotaRead
open ConLecheX86.Prove.F11.BelowKeep.Levels
open ConLecheX86.Prove.F11.BelowKeep.M3a
open ConLecheX86.Prove.F11.BelowKeep.M3aShared
open ConLecheX86.Prove.F11.BelowKeep.M3c
open ConLecheX86.Prove.F11.BelowKeep.NatPinsX
open ConLecheX86.Prove.F11.BelowKeep.NestAnch
open ConLecheX86.Prove.F11.BelowKeep.NestAnchRead
open ConLecheX86.Prove.F11.BelowKeep.NestLiveC
open ConLecheX86.Prove.F11.BelowKeep.NestWalk
open ConLecheX86.Prove.F11.BelowKeep.PosWalk
open ConLecheX86.Prove.F11.BelowKeep.PropPW
open ConLecheX86.Prove.F11.BelowKeep.QuotAtX
open ConLecheX86.Prove.F11.BelowKeep.PinnedX
open ConLecheX86.Prove.F11.BelowKeep.Replace
open ConLecheX86.Prove.F11.BelowKeep.Shared
open ConLecheX86.Prove.F11.BelowKeep.WhnfCore

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.BelowKeep.DKA
open ConLecheX86.Prove.F11.BelowKeep.Drv.DeclKeepPB
open ConLecheX86.Prove.F11.BelowKeep.Drv.ClassRecsRulesDeclKeep

variable (T : TierI)

/-! ## The three calls of the declaration level -/

scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply ConLecheX86.Prove.F11.BelowKeep.Shared.dkx_isDefEqCore)

scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply ConLecheX86.Prove.F11.BelowKeep.Shared.dkx_ensureSortCore)

/-! ## The pinned literal shapes -/

theorem dkx_litShapeOk (c : CInfoH) : DKX (@litShapeOk RState T.I c) := by
  unfold litShapeOk pinStringOfByteArray pinListNil pinListCons pinByteArrayMk pinArrayMk pinUInt8OfNat
    natIndOkSh natZeroOkSh natSuccOkSh stringTyOkSh stringOfByteArrayTyOkSh byteArrayTyOkSh byteArrayMkTyOkSh
    uint8TyOkSh uint8OfNatTyOkSh arrayTyOkSh arrayMkTyOkSh listTyOkSh listNilTyOkSh listConsTyOkSh
    sortOneSh constESh pinEmptyLevels
  dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_litShapeOk)

/-! ## The generated type -/

/-- `classGenRecTy`: the prefix, the class's indices and its major, closed over the
motive applied to them. -/
theorem dkx_classGenRecTy
    (h_ipw : ∀ (ds : List Handle) (ty : Handle), DKX (@instPisWith RState T.I ds ty))
    (g : ClassGen) (c : Nat) : DKX (@classGenRecTy RState T.I g c) := by
  have h_opf := ConLecheX86.Prove.F11.BelowKeep.Shared.dkx_openPisAtFvarsF T
  unfold classGenRecTy; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_classGenRecTy)

/-! ## The check of a generated constant -/

/-- `classConstOk`: the guards in con-leche's order, then the type inferred and a sort
made of it. -/
theorem dkx_classConstOk (hT : KeepsExtTop T)
    (h_lsh : ∀ c : CInfoH, DKX (@litShapeOk RState T.I c))
    (hALPD : ∀ (lps : List Handle) (e : Handle), DKX (@allLevelParamsDefined RState T.I lps e))
    (hCRF : ∀ (fe : EnvV) (e : Handle), DKX (@constsResolveFFast RState T.I fe e))
    (mode : ConLeche.CheckMode) (fe : EnvV) (cv : CValH) :
    DKX (@classConstOk RState T.I mode fe cv) := by
  unfold classConstOk; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_classConstOk)

/-- `classRecTyCheck`: the generated constant checked and compared with the stream's
type. -/
theorem dkx_classRecTyCheck (hT : KeepsExtTop T)
    (h_lsh : ∀ c : CInfoH, DKX (@litShapeOk RState T.I c))
    (hALPD : ∀ (lps : List Handle) (e : Handle), DKX (@allLevelParamsDefined RState T.I lps e))
    (hCRF : ∀ (fe : EnvV) (e : Handle), DKX (@constsResolveFFast RState T.I fe e))
    (mode : ConLeche.CheckMode) (fe : EnvV) (cvRi cvG : CValH) :
    DKX (@classRecTyCheck RState T.I mode fe cvRi cvG) := by
  unfold classRecTyCheck; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_classRecTyCheck)

/-- `classRecTyOk`: one recursor's record read, its generated type built and checked. -/
theorem dkx_classRecTyOk (hT : KeepsExtTop T)
    (h_ipw : ∀ (ds : List Handle) (ty : Handle), DKX (@instPisWith RState T.I ds ty))
    (h_lsh : ∀ c : CInfoH, DKX (@litShapeOk RState T.I c))
    (hALPD : ∀ (lps : List Handle) (e : Handle), DKX (@allLevelParamsDefined RState T.I lps e))
    (hCRF : ∀ (fe : EnvV) (e : Handle), DKX (@constsResolveFFast RState T.I fe e))
    (mode : ConLeche.CheckMode) (fe : EnvV) (g : ClassGen) (k : Nat) (rc : RecShape) (cvRi : CValH)
    (c : Nat) : DKX (@classRecTyOk RState T.I mode fe g k rc cvRi c) := by
  unfold classRecTyOk; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_classRecTyOk)

/-- **The row.** `classRecTysOk`: every recursor's generated type, pairwise with the
stream's checked types and the recursors' classes, keeps the three declaration numbers. -/
theorem dkx_classRecTysOk (hT : KeepsExtTop T)
    (h_ipw : ∀ (ds : List Handle) (ty : Handle), DKX (@instPisWith RState T.I ds ty))
    (h_lsh : ∀ c : CInfoH, DKX (@litShapeOk RState T.I c))
    (hALPD : ∀ (lps : List Handle) (e : Handle), DKX (@allLevelParamsDefined RState T.I lps e))
    (hCRF : ∀ (fe : EnvV) (e : Handle), DKX (@constsResolveFFast RState T.I fe e))
    (mode : ConLeche.CheckMode) (fe : EnvV) (g : ClassGen) (k : Nat) :
    ∀ (rcs : List RecShape) (cvs : List CValH) (cs : List Nat),
      DKX (@classRecTysOk RState T.I mode fe g k rcs cvs cs) := by
  intro rcs
  induction rcs with
  | nil => intro cvs cs; unfold classRecTysOk; dkY
  | cons rc rcs ih =>
    intro cvs cs
    cases cvs with
    | nil => unfold classRecTysOk; dkY
    | cons cvRi cvs =>
      cases cs with
      | nil => unfold classRecTysOk; dkY
      | cons c cs => unfold classRecTysOk; dkY

/-- The row in the form a caller reads it: an accepting run of `classRecTysOk` leaves `decl`, `natRes` and
`strRes` as it found them. -/
theorem class_rec_tys_ok_decl (hT : KeepsExtTop T)
    (h_ipw : ∀ (ds : List Handle) (ty : Handle), DKX (@instPisWith RState T.I ds ty))
    (h_lsh : ∀ c : CInfoH, DKX (@litShapeOk RState T.I c))
    (hALPD : ∀ (lps : List Handle) (e : Handle), DKX (@allLevelParamsDefined RState T.I lps e))
    (hCRF : ∀ (fe : EnvV) (e : Handle), DKX (@constsResolveFFast RState T.I fe e))
    {mode : ConLeche.CheckMode} {fe : EnvV} {g : ClassGen} {k : Nat} {rcs : List RecShape}
    {cvs : List CValH} {cs : List Nat} {σ σ' : RState} {v : List CValH}
    (h : @classRecTysOk RState T.I mode fe g k rcs cvs cs σ = .ok (v, σ')) :
    ExtTop σ.store σ'.store :=
  dkx_classRecTysOk T hT h_ipw h_lsh hALPD hCRF mode fe g k rcs cvs cs σ v σ' h

end ConLecheX86.Prove.F11.BelowKeep.Drv.DeclKeepCRT
