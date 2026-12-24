import ConLecheX86.F2.Prove.F7.Infer.AppModel
import ConLecheX86.Hand.Prove.F7.Infer.MissHit
import ConLecheX86.F2.Model2.U5
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.Infer.AppWantModel
import ConLecheX86.Hand.F2.Model2.CopyR

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.Infer.Body.App
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

section

variable (lr : Handle → Array Handle → RM Handle) (mt : Handle → Array Handle → Handle → RM Bool)
  (on : Bool) (probe : Handle → RM (Option Handle)) (put : Handle → Handle → RM Unit)
  (bodyW : Nat → Handle → Handle → RM (Handle × Bool)) (k : KnotH) (fe : EnvV) (d : Nat)

theorem spineR_nil (ty : Handle) (acc : Array Handle) (σ : RState) :
    inferSpineRHF2 lr mt on probe put bodyW k fe d ty acc [] σ = lr ty acc σ := by
  rw [inferSpineRH_nilF2]

/-- Not the lambda's case, and the domain MATCHES the argument's type. -/
theorem spineR_pi_hit {ty dom body a ta : Handle} {acc : Array Handle} {rest : List Handle}
    {σ σ₁ : RState} (hv : σ.store.viewE? ty = some (.forallE dom body)) (hc : caseH on probe dom a σ = .ok (false, σ))
    (h1 : k.infer d a σ = .ok (ta, σ₁)) (hm : mt dom acc ta σ₁ = .ok (true, σ₁)) :
    inferSpineRHF2 lr mt on probe put bodyW k fe d ty acc (a :: rest) σ
      = inferSpineRHF2 lr mt on probe put bodyW k fe d body (acc.push a) rest σ₁ := by
  rw [inferSpineRH_consF2, RM.bind_ok (viewE_ok.2 ⟨hv, rfl⟩)]
  simp only
  unfold caseH at hc
  rw [RM.bind_ok hc]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [RM.bind_ok h1, RM.bind_ok hm]
  rfl

/-- Not the lambda's case, and the domain does NOT match. -/
theorem spineR_pi_miss {ty dom body a ta dom' : Handle} {acc : Array Handle} {rest : List Handle}
    {σ σ₁ σ₂ σ₃ : RState} (hv : σ.store.viewE? ty = some (.forallE dom body)) (hc : caseH on probe dom a σ = .ok (false, σ))
    (h1 : k.infer d a σ = .ok (ta, σ₁)) (hm : mt dom acc ta σ₁ = .ok (false, σ₁))
    (h2 : lr dom acc σ₁ = .ok (dom', σ₂)) (h3 : defeqArgH k fe d a ta dom' σ₂ = .ok (true, σ₃)) :
    inferSpineRHF2 lr mt on probe put bodyW k fe d ty acc (a :: rest) σ
      = inferSpineRHF2 lr mt on probe put bodyW k fe d body (acc.push a) rest σ₃ := by
  rw [inferSpineRH_consF2, RM.bind_ok (viewE_ok.2 ⟨hv, rfl⟩)]
  simp only
  unfold caseH at hc
  rw [RM.bind_ok hc]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [RM.bind_ok h1, RM.bind_ok hm]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [RM.bind_ok h2, RM.bind_ok h3]
  rfl

/-- Not a `∀`. -/
theorem spineR_npi {ty a ty' w dom body ta : Handle} {v : NodeE} {acc : Array Handle} {rest : List Handle}
    {σ σ₁ σ₂ σ₃ σ₄ : RState} (hv : σ.store.viewE? ty = some v) (hnp : tagOf (.e v) ≠ 7)
    (h1 : lr ty acc σ = .ok (ty', σ₁)) (h2 : k.whnf d ty' σ₁ = .ok (w, σ₂))
    (hw : σ₂.store.viewE? w = some (.forallE dom body)) (h0 : σ₂.store.lbr w = 0) (h3 : k.infer d a σ₂ = .ok (ta, σ₃))
    (h4 : defeqArgH k fe d a ta dom σ₃ = .ok (true, σ₄)) :
    inferSpineRHF2 lr mt on probe put bodyW k fe d ty acc (a :: rest) σ
      = inferSpineWHF2 on probe put bodyW k fe d body #[a] rest σ₄ := by
  rw [inferSpineRH_consF2, RM.bind_ok (viewE_ok.2 ⟨hv, rfl⟩)]
  cases v
  case forallE => exact absurd rfl hnp
  all_goals
    simp only
    rw [RM.bind_ok h1, RM.bind_ok h2, RM.bind_ok (viewE_ok.2 ⟨hw, rfl⟩)]
    simp only
    rw [RM.bind_ok (show noVarH w σ₂ = .ok (true, σ₂) from congrArg (fun b => Except.ok (b, σ₂)) (by rw [h0]; rfl))]
    simp only [↓reduceIte]
    rw [RM.bind_ok h3, RM.bind_ok h4]
    rfl

/-- Not a `∀`, and its weak head normal form has a loose variable by its header: the walk without the short ways. -/
theorem spineR_npi_open {ty a ty' w dom body : Handle} {v : NodeE} {acc : Array Handle} {rest : List Handle}
    {σ σ₁ σ₂ : RState} (hv : σ.store.viewE? ty = some v) (hnp : tagOf (.e v) ≠ 7)
    (h1 : lr ty acc σ = .ok (ty', σ₁)) (h2 : k.whnf d ty' σ₁ = .ok (w, σ₂))
    (hw : σ₂.store.viewE? w = some (.forallE dom body)) (h0 : σ₂.store.lbr w ≠ 0) :
    inferSpineRHF2 lr mt on probe put bodyW k fe d ty acc (a :: rest) σ = inferSpineEHF2 k fe d w #[] (a :: rest) σ₂ := by
  rw [inferSpineRH_consF2, RM.bind_ok (viewE_ok.2 ⟨hv, rfl⟩)]
  cases v
  case forallE => exact absurd rfl hnp
  all_goals
    simp only
    rw [RM.bind_ok h1, RM.bind_ok h2, RM.bind_ok (viewE_ok.2 ⟨hw, rfl⟩)]
    simp only
    rw [RM.bind_ok (noVarH_run w σ₂), show (σ₂.store.lbr w == 0) = false by simpa using h0]
    rfl

/-- **The lambda's case, the answer is the domain, exact**: the type is kept, the next argument. -/
theorem spineR_lam_same {ty dom body a dom' : Handle} {acc : Array Handle} {rest : List Handle}
    {σ σ₁ σ₂ σ₃ : RState} (hv : σ.store.viewE? ty = some (.forallE dom body)) (hc : caseH on probe dom a σ = .ok (true, σ))
    (h1 : lr dom acc σ = .ok (dom', σ₁)) (h2 : bodyW d dom' a σ₁ = .ok ((dom', false), σ₂))
    (h3 : put a dom' σ₂ = .ok ((), σ₃)) :
    inferSpineRHF2 lr mt on probe put bodyW k fe d ty acc (a :: rest) σ
      = inferSpineRHF2 lr mt on probe put bodyW k fe d body (acc.push a) rest σ₃ := by
  rw [inferSpineRH_consF2, RM.bind_ok (viewE_ok.2 ⟨hv, rfl⟩)]
  simp only
  unfold caseH at hc
  rw [RM.bind_ok hc]
  simp only [↓reduceIte]
  rw [RM.bind_ok h1, RM.bind_ok h2]
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [RM.bind_ok h3]

/-- **The lambda's case, the answer is the domain, accepted**: nothing is kept, the next argument. -/
theorem spineR_lam_acc {ty dom body a dom' : Handle} {acc : Array Handle} {rest : List Handle}
    {σ σ₁ σ₂ : RState} (hv : σ.store.viewE? ty = some (.forallE dom body)) (hc : caseH on probe dom a σ = .ok (true, σ))
    (h1 : lr dom acc σ = .ok (dom', σ₁)) (h2 : bodyW d dom' a σ₁ = .ok ((dom', true), σ₂)) :
    inferSpineRHF2 lr mt on probe put bodyW k fe d ty acc (a :: rest) σ
      = inferSpineRHF2 lr mt on probe put bodyW k fe d body (acc.push a) rest σ₂ := by
  rw [inferSpineRH_consF2, RM.bind_ok (viewE_ok.2 ⟨hv, rfl⟩)]
  simp only
  unfold caseH at hc
  rw [RM.bind_ok hc]
  simp only [↓reduceIte]
  rw [RM.bind_ok h1, RM.bind_ok h2]
  simp only [↓reduceIte]

/-- **The lambda's case, the answer is another term** (the lambda's own type): it is kept, then the argument check. -/
theorem spineR_lam_other {ty dom body a dom' ta : Handle} {b : Bool} {acc : Array Handle} {rest : List Handle}
    {σ σ₁ σ₂ σ₃ σ₄ : RState} (hv : σ.store.viewE? ty = some (.forallE dom body)) (hc : caseH on probe dom a σ = .ok (true, σ))
    (h1 : lr dom acc σ = .ok (dom', σ₁)) (h2 : bodyW d dom' a σ₁ = .ok ((ta, b), σ₂)) (hne : ta ≠ dom')
    (h3 : put a ta σ₂ = .ok ((), σ₃)) (h4 : defeqArgH k fe d a ta dom' σ₃ = .ok (true, σ₄)) :
    inferSpineRHF2 lr mt on probe put bodyW k fe d ty acc (a :: rest) σ
      = inferSpineRHF2 lr mt on probe put bodyW k fe d body (acc.push a) rest σ₄ := by
  rw [inferSpineRH_consF2, RM.bind_ok (viewE_ok.2 ⟨hv, rfl⟩)]
  simp only
  unfold caseH at hc
  rw [RM.bind_ok hc]
  simp only [↓reduceIte]
  rw [RM.bind_ok h1, RM.bind_ok h2]
  simp only [hne, ↓reduceIte]
  rw [RM.bind_ok h3, RM.bind_ok h4]
  rfl

end

/-! ## The body at an application -/

theorem bodyR_raw {L2 : Lim2} {F : RawFns} {k : KnotH} {fe : EnvV} {d : Nat} {e : Handle} {f a hd ty : Handle} {args : List Handle} {σ σ₁ : RState}
    (hv : σ.store.viewE? e = some (.app f a)) (hh : Red.appFnS σ.store e = some hd)
    (ha : Red.appArgsAccS σ.store e [] = some args) (hr : rawHeadH F.first false fe e hd args.length σ = .ok (some ty, σ)) (hm : F.mark hd σ = .ok ((), σ₁)) :
    inferBodyRHF2 L2 F false k fe d e σ
      = inferSpineRHF2 (F.lr fe hd) (F.mt fe hd) true (keptTypeH false) (putUMF2 L2 fe false .infer) (inferLamKH false fe fun d W a => inferLamWHF2 (probeU fe false .infer) k d W a) k fe d ty #[] args σ₁ := by
  delta inferBodyRHF2
  rw [RM.bind_ok (viewE_ok.2 ⟨hv, rfl⟩)]
  simp only
  delta getAppFnH getAppArgsH Red.appFn Red.appArgs
  rw [RM.bind_ok (Red.readS_ok.2 ⟨hh, rfl⟩), RM.bind_ok (Red.readS_ok.2 ⟨ha, rfl⟩)]
  rw [RM.bind_ok hr]
  simp only
  rw [RM.bind_ok hm]

theorem bodyR_old {L2 : Lim2} {F : RawFns} {eager : Bool} {k : KnotH} {fe : EnvV} {d : Nat} {e : Handle} {f a hd : Handle} {args : List Handle} {σ : RState}
    (hv : σ.store.viewE? e = some (.app f a)) (hh : Red.appFnS σ.store e = some hd)
    (ha : Red.appArgsAccS σ.store e [] = some args) (hr : rawHeadH F.first eager fe e hd args.length σ = .ok (none, σ)) :
    inferBodyRHF2 L2 F eager k fe d e σ = inferBodyWHF2 L2 eager k fe d e σ := by
  delta inferBodyRHF2 inferBodyWHF2
  rw [RM.bind_ok (viewE_ok.2 ⟨hv, rfl⟩), RM.bind_ok (viewE_ok.2 ⟨hv, rfl⟩)]
  simp only
  delta getAppFnH getAppArgsH Red.appFn Red.appArgs
  rw [RM.bind_ok (Red.readS_ok.2 ⟨hh, rfl⟩), RM.bind_ok (Red.readS_ok.2 ⟨ha, rfl⟩), RM.bind_ok (Red.readS_ok.2 ⟨hh, rfl⟩), RM.bind_ok (Red.readS_ok.2 ⟨ha, rfl⟩)]
  rw [RM.bind_ok hr]

end ConLecheX86.F2.Prove.F7.Infer.Body.App
