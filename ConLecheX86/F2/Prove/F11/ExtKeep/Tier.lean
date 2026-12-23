import ConLecheX86.Prove.F11.ExtKeep.Tier
import ConLecheX86.Prove.F11.ExtKeep.Base
import ConLecheX86.F2.Prove.F11.ExtKeep.Base
import ConLecheX86.Prove.F11.KeepsFlagsTier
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
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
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
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.Hand.Prove.F11.ResolveKeepsR
import ConLecheX86.Hand.Model.ResolveMark

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.ExtKeep ConLecheX86.Prove.F11.ExtKeep.Knot
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep

namespace ConLecheX86.F2.Prove.F11.ExtKeep.TierLaw
open_if_ns ConLecheX86.Prove.F11.ExtKeep.TierLaw
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.ExtKeep.TierLaw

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
theorem keepsExtTop_of_knotH {T : TierI} (L : Lim2) {B : EnvV → Bodies}
    (hK : ∀ fe f e, T.K fe f e = knotHF2 L fe (B fe) f e) (hB : ∀ fe, BodiesKeepX (B fe))
    (hccv : ∀ fe cv a b c (σ : RState) v σ', T.I.checkConstantVal fe cv a b c σ = .ok (v, σ') →
      ExtTop σ.store σ'.store) :
    KeepsExtTop T := by
  refine ⟨fun fe n e => ?_, hccv⟩
  have h : KnotKeepsX (T.K fe n e) := by
    rw [hK]; exact Knot.knotH_keepsX L fe (hB fe) n e
  exact ⟨fun d hh σ r σ' hr => h.infer d hh σ σ' r hr,
    fun d a b σ r σ' hr => h.defeq d a b σ σ' r hr,
    fun d hh σ r σ' hr => h.whnf d hh σ σ' r hr,
    fun d hh σ r σ' hr => h.inferIO d hh σ σ' r hr⟩

/-- **`checkConstantValAtR` extends the store**: its guards are pure reads of the store; the marking resolve step
changes at most the store's R bits (`ExtTop`); the other runs that change the state are the core's `infer`
and `ensureSort`, which at `knotCore` are the knot's own slots at `knotFuel`. -/
theorem ccvAt_extTop_knotCore (L : Lim2) {mkB : EnvV → Bodies} (Kc : ConLecheX86.Model.ColdI (knotCoreF2 L mkB))
    (hk : ∀ fe : EnvV, KnotKeepsX (knotHF2 L fe (mkB fe) knotFuel false))
    (fe : EnvV) (cv : CValH) (a b c : Bool) (σ : RState) (v : Unit) (σ' : RState)
    (h : Arms.checkConstantValAtR (knotCoreF2 L mkB) Kc fe cv a b c σ = .ok (v, σ')) :
    ExtTop σ.store σ'.store := by
  simp only [Arms.checkConstantValAtR] at h
  repeat' split at h
  all_goals try cases h
  rename_i _x2 c1 hres _x1 ty c3 hinf _x0 ty2 hens
  exact (ConLecheX86.Prove.F11.ExtKeep.TierLaw.resolveAtR_extTop hres).trans (((hk fe).infer 0 cv.type c1 c3 ty
    hinf).trans (kExtKeep_ensureSortK (hk fe) 0 ty c3 σ' ty2 hens))

end ConLecheX86.F2.Prove.F11.ExtKeep.TierLaw
