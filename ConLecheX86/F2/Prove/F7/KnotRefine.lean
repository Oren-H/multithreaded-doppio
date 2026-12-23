import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KCallX

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7

/-- **One knot contract from the same knot contract over another ghost record** (the general bridge): if every
call the CALLER's form admits is a call the CALLEE's form admits, under a map `g` of the ghosts, and the callee's
model function and result are the caller's, then the callee's `Meets` is the caller's `Meets`.

* `hregs`: what the caller promises of the registers gives what the callee asks;
* `hcells`, `hxacc`: the argument buffer handed over is the same memory, with the same access facts;
* `hneed`: the callee uses no more stack below `rsp` than the caller leaves;
* `hm`: the two model functions agree (usually `rfl`);
* `hres`: what the callee promises of the result is what the caller expects. -/
theorem rmC_refine [XHost] {V : ConLecheX86.F2.Prove.F7.KView} {α₁ α₂ β : Type}
    {sig₁ : ConLecheX86.Prove.F7.KSig α₁ β} {sig₂ : ConLecheX86.Prove.F7.KSig α₂ β}
    {m₁ : α₁ → EnvV → Bool → RM β} {m₂ : α₂ → EnvV → Bool → RM β}
    {n : Nat} {entry : Int64} (g : α₁ → α₂)
    (hregs : ∀ σ x t, sig₁.regs σ x t → sig₂.regs σ (g x) t)
    (hcells : ∀ x, sig₁.xcells x = sig₂.xcells (g x))
    (hxacc : ∀ x, sig₁.xacc x → sig₂.xacc (g x))
    (hneed : sig₂.need ≤ sig₁.need)
    (hm : ∀ x fe e, m₂ (g x) fe e = m₁ x fe e)
    (hres : ∀ v σ' s, sig₂.res v σ' s → sig₁.res v σ' s)
    (h : (rmC V sig₂ m₂ n).Meets 0 entry) :
    (rmC V sig₁ m₁ n).Meets 0 entry := by
  refine h.refine ?_
  intro y t _ _ hargs hacc _
  refine ⟨{ y with a := g y.a }, emp, ?_, ?_, ?_, ?_, fun _ h => h, fun _ _ h => h⟩
  · simp only [rmC, sepConj_emp, hcells]
    exact entails_refl _
  · obtain ⟨h14, h15, hr, hrep, hφ, hφ2, hlim, hlo⟩ := hargs
    refine ⟨h14, h15, hregs _ _ _ hr, hrep, hφ, hφ2, hlim, ?_⟩
    dsimp only at hlo ⊢
    omega
  · obtain ⟨hk, hx, ha⟩ := hacc
    exact ⟨hk, hxacc _ hx, ha⟩
  · intro s
    simp only [rmC, sepConj_emp, hcells, pure_sepConj, sepExists]
    rintro hh ⟨v, σ', x', φ', ⟨hok, hrs, hrep', hgeom, hext, hle, hext_pk⟩, hmem⟩
    exact ⟨v, σ', x', φ',
      ⟨by rw [← hm]; exact hok, hres _ _ _ hrs, hrep', hgeom, hext, hle, hext_pk⟩, hmem⟩

theorem rmC_refine_at [XHost] {V : ConLecheX86.F2.Prove.F7.KView} {α₁ α₂ β : Type}
    {sig₁ : ConLecheX86.Prove.F7.KSig α₁ β} {sig₂ : ConLecheX86.Prove.F7.KSig α₂ β}
    {m₁ : α₁ → EnvV → Bool → RM β} {m₂ : α₂ → EnvV → Bool → RM β}
    {n : Nat} {entry : Int64} (g : α₁ → α₂)
    (hregs : ∀ σ x t, sig₁.regs σ x t → sig₂.regs σ (g x) t)
    (hcells : ∀ x, sig₁.xcells x = sig₂.xcells (g x))
    (hxacc : ∀ x, sig₁.xacc x → sig₂.xacc (g x))
    (hneed : sig₂.need ≤ sig₁.need)
    (hm : ∀ (fe : EnvV) (x : KImg V) (σ : RState) (a : α₁) (e : Bool) (t : MachineData) (v : β) (σ' : RState),
      sig₁.regs σ a t → KRep V fe x σ → m₂ (g a) fe e σ = .ok (v, σ') → m₁ a fe e σ = .ok (v, σ'))
    (hres : ∀ v σ' s, sig₂.res v σ' s → sig₁.res v σ' s)
    (h : (rmC V sig₂ m₂ n).Meets 0 entry) :
    (rmC V sig₁ m₁ n).Meets 0 entry := by
  refine h.refine ?_
  intro y t _ _ hargs hacc _
  refine ⟨{ y with a := g y.a }, emp, ?_, ?_, ?_, ?_, fun _ h => h, fun _ _ h => h⟩
  · simp only [rmC, sepConj_emp, hcells]
    exact entails_refl _
  · obtain ⟨h14, h15, hr, hrep, hφ, hφ2, hlim, hlo⟩ := hargs
    refine ⟨h14, h15, hregs _ _ _ hr, hrep, hφ, hφ2, hlim, ?_⟩
    dsimp only at hlo ⊢
    omega
  · obtain ⟨hk, hx, ha⟩ := hacc
    exact ⟨hk, hxacc _ hx, ha⟩
  · obtain ⟨_, _, hr, hrep, _⟩ := hargs
    intro s
    simp only [rmC, sepConj_emp, hcells, pure_sepConj, sepExists]
    rintro hh ⟨v, σ', x', φ', ⟨hok, hrs, hrep', hgeom, hext, hle, hext_pk⟩, hmem⟩
    exact ⟨v, σ', x', φ',
      ⟨hm _ _ _ _ _ _ _ _ hr hrep hok, hres _ _ _ hrs, hrep', hgeom, hext, hle, hext_pk⟩, hmem⟩

end ConLecheX86.F2.Prove.F7
