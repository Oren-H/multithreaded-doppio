import ConLecheX86.Prove.F11.Drv.PrefixBindersDeclKeep
import ConLecheX86.Prove.F11.Drv.ClassRecsRulesDeclKeep
import ConLecheX86.Prove.F11.Drv.OpenPisDeclKeep
import ConLecheX86.Prove.F11.Drv.ReduceMembersDeclKeep
import ConLecheX86.Prove.F11.Drv.BlockDeclKeepShared

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.Drv.DeclKeepCRT

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.DeclKeepA
open ConLecheX86.Prove.F11.Drv.DeclKeepPB
open ConLecheX86.Prove.F11.Drv.ClassRecsRulesDeclKeep

variable (T : TierI)

/-! ## The three calls of the declaration level -/

open ConLecheX86.Prove.F11.Drv.DeclKeepRM (dk_isDefEqCore) in
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_isDefEqCore)

open ConLecheX86.Prove.F11.Drv.DeclKeepShared (dk_ensureSortCore) in
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_ensureSortCore)

/-! ## The pinned literal shapes -/

theorem dk_litShapeOk (c : CInfoH) : DK (@litShapeOk RState T.I c) := by
  unfold litShapeOk pinStringOfByteArray pinListNil pinListCons pinByteArrayMk pinArrayMk pinUInt8OfNat
    natIndOkSh natZeroOkSh natSuccOkSh stringTyOkSh stringOfByteArrayTyOkSh byteArrayTyOkSh byteArrayMkTyOkSh
    uint8TyOkSh uint8OfNatTyOkSh arrayTyOkSh arrayMkTyOkSh listTyOkSh listNilTyOkSh listConsTyOkSh
    sortOneSh constESh pinEmptyLevels
  dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_litShapeOk)

/-! ## The generated type -/

/-- `classGenRecTy`: the prefix, the class's indices and its major, closed over the
motive applied to them. -/
theorem dk_classGenRecTy
    (h_ipw : ∀ (ds : List Handle) (ty : Handle), DK (@instPisWith RState T.I ds ty))
    (g : ClassGen) (c : Nat) : DK (@classGenRecTy RState T.I g c) := by
  have h_opf := ConLecheX86.Prove.F11.Drv.OpenPisDeclKeep.dk_openPisAtFvarsF T
  unfold classGenRecTy; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_classGenRecTy)

/-! ## The check of a generated constant -/

/-- `classConstOk`: the guards in con-leche's order, then the type inferred and a sort
made of it. -/
theorem dk_classConstOk (hT : KeepsFlags T)
    (h_lsh : ∀ c : CInfoH, DK (@litShapeOk RState T.I c))
    (hALPD : ∀ (lps : List Handle) (e : Handle), DK (@allLevelParamsDefined RState T.I lps e))
    (hCRF : ∀ (fe : EnvV) (e : Handle), DK (@constsResolveFFast RState T.I fe e))
    (mode : ConLeche.CheckMode) (fe : EnvV) (cv : CValH) :
    DK (@classConstOk RState T.I mode fe cv) := by
  unfold classConstOk; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_classConstOk)

/-- `classRecTyCheck`: the generated constant checked and compared with the stream's
type. -/
theorem dk_classRecTyCheck (hT : KeepsFlags T)
    (h_lsh : ∀ c : CInfoH, DK (@litShapeOk RState T.I c))
    (hALPD : ∀ (lps : List Handle) (e : Handle), DK (@allLevelParamsDefined RState T.I lps e))
    (hCRF : ∀ (fe : EnvV) (e : Handle), DK (@constsResolveFFast RState T.I fe e))
    (mode : ConLeche.CheckMode) (fe : EnvV) (cvRi cvG : CValH) :
    DK (@classRecTyCheck RState T.I mode fe cvRi cvG) := by
  unfold classRecTyCheck; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_classRecTyCheck)

/-- `classRecTyOk`: one recursor's record read, its generated type built and checked. -/
theorem dk_classRecTyOk (hT : KeepsFlags T)
    (h_ipw : ∀ (ds : List Handle) (ty : Handle), DK (@instPisWith RState T.I ds ty))
    (h_lsh : ∀ c : CInfoH, DK (@litShapeOk RState T.I c))
    (hALPD : ∀ (lps : List Handle) (e : Handle), DK (@allLevelParamsDefined RState T.I lps e))
    (hCRF : ∀ (fe : EnvV) (e : Handle), DK (@constsResolveFFast RState T.I fe e))
    (mode : ConLeche.CheckMode) (fe : EnvV) (g : ClassGen) (k : Nat) (rc : RecShape) (cvRi : CValH)
    (c : Nat) : DK (@classRecTyOk RState T.I mode fe g k rc cvRi c) := by
  unfold classRecTyOk; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_classRecTyOk)

/-- **The row.** `classRecTysOk`: every recursor's generated type, pairwise with the
stream's checked types and the recursors' classes, keeps the three declaration numbers. -/
theorem dk_classRecTysOk (hT : KeepsFlags T)
    (h_ipw : ∀ (ds : List Handle) (ty : Handle), DK (@instPisWith RState T.I ds ty))
    (h_lsh : ∀ c : CInfoH, DK (@litShapeOk RState T.I c))
    (hALPD : ∀ (lps : List Handle) (e : Handle), DK (@allLevelParamsDefined RState T.I lps e))
    (hCRF : ∀ (fe : EnvV) (e : Handle), DK (@constsResolveFFast RState T.I fe e))
    (mode : ConLeche.CheckMode) (fe : EnvV) (g : ClassGen) (k : Nat) :
    ∀ (rcs : List RecShape) (cvs : List CValH) (cs : List Nat),
      DK (@classRecTysOk RState T.I mode fe g k rcs cvs cs) := by
  intro rcs
  induction rcs with
  | nil => intro cvs cs; unfold classRecTysOk; dkA
  | cons rc rcs ih =>
    intro cvs cs
    cases cvs with
    | nil => unfold classRecTysOk; dkA
    | cons cvRi cvs =>
      cases cs with
      | nil => unfold classRecTysOk; dkA
      | cons c cs => unfold classRecTysOk; dkA

/-- The row in the form a caller reads it: an accepting run of `classRecTysOk` leaves `decl`, `natRes` and
`strRes` as it found them. -/
theorem class_rec_tys_ok_decl (hT : KeepsFlags T)
    (h_ipw : ∀ (ds : List Handle) (ty : Handle), DK (@instPisWith RState T.I ds ty))
    (h_lsh : ∀ c : CInfoH, DK (@litShapeOk RState T.I c))
    (hALPD : ∀ (lps : List Handle) (e : Handle), DK (@allLevelParamsDefined RState T.I lps e))
    (hCRF : ∀ (fe : EnvV) (e : Handle), DK (@constsResolveFFast RState T.I fe e))
    {mode : ConLeche.CheckMode} {fe : EnvV} {g : ClassGen} {k : Nat} {rcs : List RecShape}
    {cvs : List CValH} {cs : List Nat} {σ σ' : RState} {v : List CValH}
    (h : @classRecTysOk RState T.I mode fe g k rcs cvs cs σ = .ok (v, σ')) :
    DeclFlags σ.store σ'.store :=
  dk_classRecTysOk T hT h_ipw h_lsh hALPD hCRF mode fe g k rcs cvs cs σ v σ' h

end ConLecheX86.Prove.F11.Drv.DeclKeepCRT
