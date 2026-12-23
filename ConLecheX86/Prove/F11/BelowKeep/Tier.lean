import ConLecheX86.Prove.F11.BelowKeep.Base
import ConLecheX86.Prove.F11.KeepsFlagsTier

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.Knot

namespace ConLecheX86.Prove.F11.BelowKeep.TierLaw

section Law

variable (T : TierI)

/-- **The tier law at `ExtTop`**: a successful `infer`, `defeq`, `whnf` or `inferIO` of the knot,
at every view, rank and tower, and a successful `checkConstantVal` of the tier's context, extend the store. -/
def KeepsExtTop : Prop :=
  (∀ fe n e,
    (∀ d h σ r σ', (T.K fe n e).infer d h σ = .ok (r, σ') → ExtTop σ.store σ'.store) ∧
    (∀ d a b σ r σ', (T.K fe n e).defeq d a b σ = .ok (r, σ') → ExtTop σ.store σ'.store) ∧
    (∀ d h σ r σ', (T.K fe n e).whnf d h σ = .ok (r, σ') → ExtTop σ.store σ'.store) ∧
    (∀ d h σ r σ', (T.K fe n e).inferIO d h σ = .ok (r, σ') → ExtTop σ.store σ'.store)) ∧
  (∀ fe cv a b c σ v σ', T.I.checkConstantVal fe cv a b c σ = .ok (v, σ') → ExtTop σ.store σ'.store)

end Law

/-- **The tier law at `ExtTop`, for every tier whose knot is `knotH`.** The knot's four slots come from
`knotH_keepsX` (the rank is the knot's own fuel); `checkConstantVal` is handed through. -/
theorem keepsExtTop_of_knotH {T : TierI} {B : EnvV → Bodies}
    (hK : ∀ fe f e, T.K fe f e = knotH fe (B fe) f e) (hB : ∀ fe, BodiesKeepX (B fe))
    (hccv : ∀ fe cv a b c (σ : RState) v σ', T.I.checkConstantVal fe cv a b c σ = .ok (v, σ') →
      ExtTop σ.store σ'.store) :
    KeepsExtTop T := by
  refine ⟨fun fe n e => ?_, hccv⟩
  have h : KnotKeepsX (T.K fe n e) := by
    rw [hK]; exact knotH_keepsX fe (hB fe) n e
  exact ⟨fun d hh σ r σ' hr => h.infer d hh σ σ' r hr,
    fun d a b σ r σ' hr => h.defeq d a b σ σ' r hr,
    fun d hh σ r σ' hr => h.whnf d hh σ σ' r hr,
    fun d hh σ r σ' hr => h.inferIO d hh σ σ' r hr⟩

/-- **`ensureSortK` extends the store**: one `whnf` of the knot, then a read of the answer's view. -/
theorem kExtKeep_ensureSortK {k : KnotH} (hk : KnotKeepsX k) (d : Nat) (i : Handle) :
    KExtKeep (ensureSortK k d i) := by
  refine kExtKeep_bind (hk.whnf d i) (fun w => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame Knot.kStateSame_get) (fun s => ?_)
  split
  · exact kExtKeep_pure _
  · exact kExtKeep_throw _
  · exact kExtKeep_throw _

/-- **`checkConstantValAt` extends the store**: its guards are pure reads of the store and `resolveAt` hands
its state back unchanged; the only runs that change the state are the core's `infer` and `ensureSort`, which
at `knotCore` are the knot's own slots at `knotFuel`. -/
theorem ccvAt_extTop_knotCore {mkB : EnvV → Bodies} (Kc : ConLecheX86.Model.ColdI (knotCore mkB))
    (hk : ∀ fe : EnvV, KnotKeepsX (knotH fe (mkB fe) knotFuel false))
    (fe : EnvV) (cv : CValH) (a b c : Bool) (σ : RState) (v : Unit) (σ' : RState)
    (h : Arms.checkConstantValAt (knotCore mkB) Kc fe cv a b c σ = .ok (v, σ')) :
    ExtTop σ.store σ'.store := by
  simp only [Arms.checkConstantValAt] at h
  repeat' split at h
  all_goals try cases h
  rename_i _x2 c1 hres _x1 ty c3 hinf _x0 ty2 hens
  rw [KeepsFlagsTier.resolveAt_state hres] at hinf
  exact ((hk fe).infer 0 cv.type σ c3 ty hinf).trans
    (kExtKeep_ensureSortK (hk fe) 0 ty c3 σ' ty2 hens)

end ConLecheX86.Prove.F11.BelowKeep.TierLaw
