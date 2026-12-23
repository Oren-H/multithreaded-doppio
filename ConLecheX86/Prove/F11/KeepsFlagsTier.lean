import ConLecheX86.Prove.F11.DgenDeclKeepA
import ConLecheX86.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.M4a.Arms

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11.EnvKeepRead

namespace ConLecheX86.Prove.F11.KeepsFlagsTier

variable [XHost]

omit [XHost] in
/-- **The tier law at the three store numbers, for every tier whose knot is `knotH`.** The knot's three slots
come from `Knot.knotH_keeps` (the rank is the knot's own fuel); `checkConstantVal` is handed through. The bodies
are indexed by the view, as `Knot.theKnot` builds them. -/
theorem keepsFlags_of_knotH {T : TierI} {B : EnvV → Bodies}
    (hK : ∀ fe f e, T.K fe f e = knotH fe (B fe) f e) (hB : ∀ fe, Knot.BodiesKeep (B fe))
    (hccv : ∀ fe cv a b c (σ : RState) v σ', T.I.checkConstantVal fe cv a b c σ = .ok (v, σ') →
      DeclFlags σ.store σ'.store) :
    DeclKeepA.KeepsFlags T := by
  refine ⟨fun fe n e => ?_, hccv⟩
  have h : Knot.KnotKeeps (T.K fe n e) := by
    rw [hK]; exact Knot.knotH_keeps fe (hB fe) n e
  exact ⟨fun d hh σ r σ' hr => h.infer d hh σ σ' r hr,
    fun d a b σ r σ' hr => h.defeq d a b σ σ' r hr,
    fun d hh σ r σ' hr => h.whnf d hh σ σ' r hr⟩

omit [XHost] in
/-- **`ensureSortK` keeps the three numbers**: one `whnf` of the knot, then a read of the answer's view. -/
theorem kDeclKeep_ensureSortK {k : KnotH} (hk : Knot.KnotKeeps k) (d : Nat) (i : Handle) :
    Knot.KDeclKeep (ensureSortK k d i) := by
  refine Knot.kDeclKeep_bind (hk.whnf d i) (fun w => ?_)
  refine Knot.kDeclKeep_bind (Knot.kDeclKeep_of_stateSame Knot.kStateSame_get) (fun s => ?_)
  split
  · exact Knot.kDeclKeep_pure _
  · exact Knot.kDeclKeep_throw _
  · exact Knot.kDeclKeep_throw _

omit [XHost] in
/-- **`resolveAt` hands its state back**: the cold check `constsResolveH` is a
pure read of the store, and the answering arm returns the state it was given. -/
theorem resolveAt_state {mkB : EnvV → Bodies} {Kc : ConLecheX86.Model.ColdI (knotCore mkB)} {fe : EnvV}
    {i : Handle} {σ σ' : RState} {u : Unit}
    (h : Arms.resolveAt (knotCore mkB) Kc fe i σ = .ok (u, σ')) : σ' = σ := by
  simp only [Arms.resolveAt] at h
  split at h
  · cases h; rfl
  · cases h
  · cases h

omit [XHost] in
theorem ccvAt_keeps_knotCore {mkB : EnvV → Bodies} (Kc : ConLecheX86.Model.ColdI (knotCore mkB))
    (hk : ∀ fe : EnvV, Knot.KnotKeeps (knotH fe (mkB fe) knotFuel false))
    (fe : EnvV) (cv : CValH) (a b c : Bool) (σ : RState) (v : Unit) (σ' : RState)
    (h : Arms.checkConstantValAt (knotCore mkB) Kc fe cv a b c σ = .ok (v, σ')) :
    DeclFlags σ.store σ'.store := by
  simp only [Arms.checkConstantValAt] at h
  repeat' split at h
  all_goals try cases h
  rename_i _x2 c1 hres _x1 ty c3 hinf _x0 ty2 hens
  rw [resolveAt_state hres] at hinf
  exact DeclFlags.trans' ((hk fe).infer 0 cv.type σ c3 ty hinf)
    (kDeclKeep_ensureSortK (hk fe) 0 ty c3 σ' ty2 hens)

/-- **The tier law at `tierE`**: the check-block chain's tier, whose knot is the parameter `K`. -/
theorem keepsFlags_tierE (W : KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (KView.withEnv W) S B x)) {B : EnvV → Bodies}
    (hK : ∀ fe f e, K fe f e = knotH fe (B fe) f e) (hB : ∀ fe, Knot.BodiesKeep (B fe))
    (hccv : ∀ fe cv a b c (σ : RState) v σ', I.checkConstantVal fe cv a b c σ = .ok (v, σ') →
      DeclFlags σ.store σ'.store) :
    DeclKeepA.KeepsFlags (ConLecheX86.Prove.F11.Drv.tierE W K I hI hN) :=
  keepsFlags_of_knotH hK hB hccv

end ConLecheX86.Prove.F11.KeepsFlagsTier
