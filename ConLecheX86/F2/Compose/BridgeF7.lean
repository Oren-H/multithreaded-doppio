import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.WhnfCoreLemmas
import ConLecheX86.F2.Prove.F7.ReduceProjC
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.ProjPair

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.BridgeF7

open ConLecheX86.Prove.F7

/-- **One knot contract from the same knot contract over another ghost record** (the general bridge): if every
call the CALLER's form admits is a call the CALLEE's form admits, under a map `g` of the ghosts, and the callee's
model function and result are the caller's, then the callee's `Meets` is the caller's `Meets`.

* `hregs`: what the caller promises of the registers gives what the callee asks;
* `hcells`, `hxacc`: the argument buffer handed over is the same memory, with the same access facts;
* `hneed`: the callee uses no more stack below `rsp` than the caller leaves;
* `hm`: the two model functions agree (usually `rfl`);
* `hres`: what the callee promises of the result is what the caller expects. -/
theorem rmC_refine [XHost] {V : ConLecheX86.F2.Prove.F7.KView} {α₁ α₂ β : Type}
    {sig₁ : KSig α₁ β} {sig₂ : KSig α₂ β}
    {m₁ : α₁ → EnvV → Bool → RM β} {m₂ : α₂ → EnvV → Bool → RM β}
    {n : Nat} {entry : Int64} (g : α₁ → α₂)
    (hregs : ∀ σ x t, sig₁.regs σ x t → sig₂.regs σ (g x) t)
    (hcells : ∀ x, sig₁.xcells x = sig₂.xcells (g x))
    (hxacc : ∀ x, sig₁.xacc x → sig₂.xacc (g x))
    (hneed : sig₂.need ≤ sig₁.need)
    (hm : ∀ x fe e, m₂ (g x) fe e = m₁ x fe e)
    (hres : ∀ v σ' s, sig₂.res v σ' s → sig₁.res v σ' s)
    (h : (ConLecheX86.F2.Prove.F7.rmC V sig₂ m₂ n).Meets 0 entry) :
    (ConLecheX86.F2.Prove.F7.rmC V sig₁ m₁ n).Meets 0 entry := by
  refine h.refine ?_
  intro y t _ _ hargs hacc _
  refine ⟨{ y with a := g y.a }, emp, ?_, ?_, ?_, ?_, fun _ h => h, fun _ _ h => h⟩
  · simp only [ConLecheX86.F2.Prove.F7.rmC, sepConj_emp, hcells]
    exact entails_refl _
  · obtain ⟨h14, h15, hr, hrep, hφ, hφ2, hlim, hlo⟩ := hargs
    refine ⟨h14, h15, hregs _ _ _ hr, hrep, hφ, hφ2, hlim, ?_⟩
    dsimp only at hlo ⊢
    omega
  · obtain ⟨hk, hx, ha⟩ := hacc
    exact ⟨hk, hxacc _ hx, ha⟩
  · intro s
    simp only [ConLecheX86.F2.Prove.F7.rmC, sepConj_emp, hcells, pure_sepConj, sepExists]
    rintro hh ⟨v, σ', x', φ', ⟨hok, hrs, hrep', hgeom, hext, hle, hext_pk⟩, hmem⟩
    exact ⟨v, σ', x', φ',
      ⟨by rw [← hm]; exact hok, hres _ _ _ hrs, hrep', hgeom, hext, hle, hext_pk⟩, hmem⟩

/-- **The same for `rmCX`** (the knot form that also asks a fact about the caller's image): one more side
condition, that the caller's image fact gives the callee's. -/
theorem rmCX_refine [XHost] {V : ConLecheX86.F2.Prove.F7.KView} {α₁ α₂ β : Type}
    {sig₁ : KSig α₁ β} {sig₂ : KSig α₂ β}
    {xi₁ : α₁ → ConLecheX86.F2.Prove.F7.KImg V → Prop} {xi₂ : α₂ → ConLecheX86.F2.Prove.F7.KImg V → Prop}
    {m₁ : α₁ → EnvV → Bool → RM β} {m₂ : α₂ → EnvV → Bool → RM β}
    {n : Nat} {entry : Int64} (g : α₁ → α₂)
    (hregs : ∀ σ x t, sig₁.regs σ x t → sig₂.regs σ (g x) t)
    (hcells : ∀ x, sig₁.xcells x = sig₂.xcells (g x))
    (hxacc : ∀ x, sig₁.xacc x → sig₂.xacc (g x))
    (hneed : sig₂.need ≤ sig₁.need)
    (hxi : ∀ x img, xi₁ x img → xi₂ (g x) img)
    (hm : ∀ x fe e, m₂ (g x) fe e = m₁ x fe e)
    (hres : ∀ v σ' s, sig₂.res v σ' s → sig₁.res v σ' s)
    (h : (ConLecheX86.F2.Prove.F7.rmCX V sig₂ xi₂ m₂ n).Meets 0 entry) :
    (ConLecheX86.F2.Prove.F7.rmCX V sig₁ xi₁ m₁ n).Meets 0 entry := by
  refine h.refine ?_
  intro y t _ _ hargs hacc _
  refine ⟨{ y with a := g y.a }, emp, ?_, ?_, ?_, ?_, fun _ h => h, fun _ _ h => h⟩
  · simp only [ConLecheX86.F2.Prove.F7.rmCX, ConLecheX86.F2.Prove.F7.rmC, sepConj_emp, hcells]
    exact entails_refl _
  · obtain ⟨⟨h14, h15, hr, hrep, hφ, hφ2, hlim, hlo⟩, hx⟩ := hargs
    refine ⟨⟨h14, h15, hregs _ _ _ hr, hrep, hφ, hφ2, hlim, ?_⟩, hxi _ _ hx⟩
    dsimp only at hlo ⊢
    omega
  · obtain ⟨hk, hx, ha⟩ := hacc
    exact ⟨hk, hxacc _ hx, ha⟩
  · intro s
    simp only [ConLecheX86.F2.Prove.F7.rmCX, ConLecheX86.F2.Prove.F7.rmC, sepConj_emp, hcells, pure_sepConj, sepExists]
    rintro hh ⟨v, σ', x', φ', ⟨hok, hrs, hrep', hgeom, hext, hle, hext_pk⟩, hmem⟩
    exact ⟨v, σ', x', φ',
      ⟨by rw [← hm]; exact hok, hres _ _ _ hrs, hrep', hgeom, hext, hle, hext_pk⟩, hmem⟩

/-! ## The two bridges of family F7 -/

theorem whnfCore_rp_of_rp [XHost] {W : ConLecheX86.F2.Prove.F7.KView} {K : EnvV → Nat → Bool → KnotH} {nr f : Nat}
    (h : (ConLecheX86.F2.Prove.F7.rpC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K f).Meets 0 (Kraken.Labels.label! "reduce_proj")) :
    (ConLecheX86.F2.Prove.F7.WhnfCore.rpC W K nr f).Meets 0 (Kraken.Labels.label! "reduce_proj") :=
  rmC_refine (fun x : WhnfCore.RP => ({ sn := x.sn, i := x.i, c := x.c, d := x.d } : RPArgs))
    (fun _ _ _ hh => hh) (fun _ => rfl) (fun _ _ => trivial) (Nat.zero_le _)
    (fun _ _ _ => rfl) (fun _ _ _ hh => hh) h

theorem whnfCore_ir_of_iotaRec [XHost] {W : ConLecheX86.F2.Prove.F7.KView} {K : EnvV → Nat → Bool → KnotH} {ni f : Nat}
    (h : (ConLecheX86.F2.Prove.F7.iotaRecC W K f).Meets 0 (Kraken.Labels.label! "iota_rec")) :
    (ConLecheX86.F2.Prove.F7.WhnfCore.irC W K ni f).Meets 0 (Kraken.Labels.label! "iota_rec") := by
  refine rmCX_refine (fun x : WhnfCore.IR =>
    ({ R := x.R, base := x.base, us := x.us, buf := x.buf, vs := x.cs, d := x.d, c := x.cv.name,
       cv := x.cv, mI := x.mI, rP := x.rP, isK := x.isK, rules := x.rules } : ConLecheX86.F2.Prove.F7.IRA))
    ?_ (fun _ => rfl) (fun _ hh => hh) (Nat.zero_le _) (fun _ _ hh => hh) (fun _ _ _ => rfl)
    (fun _ _ _ hh => hh) h
  rintro σ x t ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  exact ⟨h1, h2, h3, h4, h5, h6, ⟨h11, h9, h12, h10⟩, h7, h8, rfl, h13, h14.1, h14.2.1, h14.2.2⟩

theorem projPair_rp_of_rp [XHost] {V : ConLecheX86.F2.Prove.F7.KView} {K : ConLecheX86.Model.EnvV → Nat → Bool → KnotH} {n : Nat}
    {entry : Int64} (h : (ConLecheX86.F2.Prove.F7.rpC V K n).Meets 0 entry) : (ConLecheX86.F2.Prove.F7.ProjPair.rpC V K n).Meets 0 entry :=
  rmC_refine (fun x : ConLecheX86.F2.Prove.F7.ProjPair.RPArgs => ({ sn := x.sn, i := x.i, c := x.c, d := x.d } : RPArgs))
    (fun _ _ _ hh => hh) (fun _ => rfl) (fun _ _ => trivial) (Nat.zero_le _)
    (fun _ _ _ => rfl) (fun _ _ _ hh => hh) h

end ConLecheX86.F2.Compose.BridgeF7

/-! Axiom guards. -/
