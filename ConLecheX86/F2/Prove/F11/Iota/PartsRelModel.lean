import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.Prove.F11.G0.StripModel
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F7 (LiveE)

namespace ConLecheX86.F2.Prove.F11.Iota.PartsRelM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

open ConLecheX86.Prove.F11.G0.StripModel (stripP bindT stripPis_ok)

/-- The part of `iotaPartsRel` after `listLvlEq` answered `false`: the rule's fire kind. -/
noncomputable def iprK (I : IndCtx RState) (fe : EnvV) (cnP : Nat) (cv : CValH) (rl : RecRuleH) (p' p : IIotaParts)
    (pd : List Handle) : AM RState Bool :=
  match rl.fire with
  | .plain => do
    if ← @paramsAnnEqF2 RState I fe cnP cv pd then @listAnnEqF2 RState I fe p'.fieldDoms p.fieldDoms else pure false
  | _ => pure false

theorem ipr_idx {I : IndCtx RState} {fe : EnvV} {cnP : Nat} {cv : CValH} {rl : RecRuleH} {p' p : IIotaParts}
    {pd : List Handle} (h : (p'.idx == p.idx) = false) (σ : RState) :
    (@iotaPartsRelF2 RState I fe cnP cv rl p' p pd : AM RState Bool) σ = .ok (false, σ) := by
  show (if p'.idx == p.idx then _ else (pure false : AM RState Bool)) σ = _
  rw [h]; rfl

theorem ipr_us {I : IndCtx RState} {fe : EnvV} {cnP : Nat} {cv : CValH} {rl : RecRuleH} {p' p : IIotaParts}
    {pd : List Handle} (h1 : (p'.idx == p.idx) = true) (h : (p'.us == p.us) = false) (σ : RState) :
    (@iotaPartsRelF2 RState I fe cnP cv rl p' p pd : AM RState Bool) σ = .ok (false, σ) := by
  show (if p'.idx == p.idx then (if p'.us == p.us then _ else (pure false : AM RState Bool)) else _) σ = _
  rw [h1, h]; rfl

theorem ipr_par {I : IndCtx RState} {fe : EnvV} {cnP : Nat} {cv : CValH} {rl : RecRuleH} {p' p : IIotaParts}
    {pd : List Handle} (h1 : (p'.idx == p.idx) = true) (h2 : (p'.us == p.us) = true)
    (h : (p'.params == p.params) = false) (σ : RState) :
    (@iotaPartsRelF2 RState I fe cnP cv rl p' p pd : AM RState Bool) σ = .ok (false, σ) := by
  show (if p'.idx == p.idx then (if p'.us == p.us then (if p'.params == p.params then _ else
    (pure false : AM RState Bool)) else _) else _) σ = _
  rw [h1, h2, h]; rfl

theorem ipr_all {I : IndCtx RState} {fe : EnvV} {cnP : Nat} {cv : CValH} {rl : RecRuleH} {p' p : IIotaParts}
    {pd : List Handle} (h1 : (p'.idx == p.idx) = true) (h2 : (p'.us == p.us) = true)
    (h3 : (p'.params == p.params) = true) :
    (@iotaPartsRelF2 RState I fe cnP cv rl p' p pd : AM RState Bool) =
      (do if ← @listLvlEq RState I p'.fieldDoms p.fieldDoms then pure true else iprK I fe cnP cv rl p' p pd) := by
  show (if p'.idx == p.idx then (if p'.us == p.us then (if p'.params == p.params then _ else _) else _) else _) = _
  rw [h1, h2, h3]; rfl

/-- `listLvlEq` answered `true`: the answer `true`. -/
theorem lvl_true {x : AM RState Bool} {z : AM RState Bool} {σ σ₁ : RState} (h : x σ = .ok (true, σ₁)) :
    ((do if ← x then pure true else z) : AM RState Bool) σ = .ok (true, σ₁) := by
  rm_simp [h]

/-- `listLvlEq` answered `false`: the fire kind decides. -/
theorem lvl_false {x : AM RState Bool} {z : AM RState Bool} {σ σ₁ : RState} (h : x σ = .ok (false, σ₁)) :
    ((do if ← x then pure true else z) : AM RState Bool) σ = z σ₁ := by
  rm_simp [h]

theorem iprK_other {I : IndCtx RState} {fe : EnvV} {cnP : Nat} {cv : CValH} {rl : RecRuleH} {p' p : IIotaParts}
    {pd : List Handle} (h : rl.fire ≠ .plain) (σ : RState) :
    iprK I fe cnP cv rl p' p pd σ = .ok (false, σ) := by
  unfold iprK
  cases hf : rl.fire with
  | plain => exact absurd hf h
  | nested _ _ => rfl
  | levels _ => rfl

theorem iprK_plain {I : IndCtx RState} {fe : EnvV} {cnP : Nat} {cv : CValH} {rl : RecRuleH} {p' p : IIotaParts}
    {pd : List Handle} (h : rl.fire = .plain) :
    iprK I fe cnP cv rl p' p pd =
      (do if ← @paramsAnnEqF2 RState I fe cnP cv pd then @listAnnEqF2 RState I fe p'.fieldDoms p.fieldDoms else pure false) := by
  unfold iprK; rw [h]

/-- `paramsAnnEq`'s body (rfl). -/
theorem pae_def {I : IndCtx RState} (fe : EnvV) (cnP : Nat) (cv : CValH) (pd : List Handle) :
    (@paramsAnnEqF2 RState I fe cnP cv pd : AM RState Bool) = (do
      match ← @stripPis RState I cnP cv.type with
      | some (rd, _) => @listAnnEqF2 RState I fe rd pd
      | none => pure false) := rfl

theorem pae_none {I : IndCtx RState} {fe : EnvV} {cnP : Nat} {cv : CValH} {pd : List Handle} {σ : RState}
    (h : (@stripPis RState I cnP cv.type : AM RState _) σ = .ok (none, σ)) :
    (@paramsAnnEqF2 RState I fe cnP cv pd : AM RState Bool) σ = .ok (false, σ) := by
  rw [pae_def]; rm_simp [h]

theorem pae_some {I : IndCtx RState} {fe : EnvV} {cnP : Nat} {cv : CValH} {pd : List Handle} {σ : RState}
    {rd : List Handle} {b : Handle}
    (h : (@stripPis RState I cnP cv.type : AM RState _) σ = .ok (some (rd, b), σ)) :
    (@paramsAnnEqF2 RState I fe cnP cv pd : AM RState Bool) σ = (@listAnnEqF2 RState I fe rd pd) σ := by
  rw [pae_def]; rm_simp [h]

/-! ## What a strip of `forallE`s hands back -/

theorem bindT7 {v : NodeE} {t b : Handle} (h : bindT 7 v = some (t, b)) : v = .forallE t b := by
  cases v <;> simp_all [bindT]

/-- **The strip of `n` `forallE`s from a live node**: `n` domains, each live, and a live body. -/
theorem stripP_facts {st : Store} (hwf : st.WF2) :
    ∀ (n : Nat) (h : Handle), LiveE st h → ∀ {rd : List Handle} {b : Handle},
      stripP st 7 n h = some (rd, b) → rd.length = n ∧ LiveE st b ∧ ∀ d ∈ rd, LiveE st d
  | 0, h, hl, rd, b, hs => by
    rw [G0.StripModel.stripP_zero] at hs
    cases hs
    exact ⟨rfl, hl, fun _ hd => absurd hd (List.not_mem_nil)⟩
  | n + 1, h, hl, rd, b, hs => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
    cases hb : bindT 7 v with
    | none =>
      rw [G0.StripModel.stripP_ne hv hb] at hs
      cases hs
    | some p =>
      obtain ⟨t, b'⟩ := p
      rw [G0.StripModel.stripP_bind hv hb] at hs
      have hvf := bindT7 hb
      have hk := ConLecheX86.Prove.F11.echild2 hwf.toWF hv (Or.inr (Or.inr hvf))
      cases hr : stripP st 7 n b' with
      | none => rw [hr] at hs; cases hs
      | some q =>
        obtain ⟨rd', b''⟩ := q
        rw [hr] at hs
        cases hs
        obtain ⟨hlen, hlb, hld⟩ := stripP_facts hwf n b' hk.2.1 hr
        refine ⟨by simp only [List.length_cons, hlen], hlb, ?_⟩
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hk.1
        · exact hld d hd

end ConLecheX86.F2.Prove.F11.Iota.PartsRelM
