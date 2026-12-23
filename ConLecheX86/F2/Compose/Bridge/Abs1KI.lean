import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.Prove.F7.IotaBModel
import ConLecheX86.Prove.Walk.AbsModel
import ConLecheX86.M3a.RedLink
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Compose.Bridge.Abs1KI
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

private theorem rmC_refine_atL62 [XHost] {V : ConLecheX86.F2.Prove.F7.KView} {α₁ α₂ β : Type}
    {sig₁ : KSig α₁ β} {sig₂ : KSig α₂ β}
    {m₁ : α₁ → EnvV → Bool → RM β} {m₂ : α₂ → EnvV → Bool → RM β}
    {n : Nat} {entry : Int64} (g : α₁ → α₂)
    (hregs : ∀ σ x t, sig₁.regs σ x t → sig₂.regs σ (g x) t)
    (hcells : ∀ x, sig₁.xcells x = sig₂.xcells (g x))
    (hxacc : ∀ x, sig₁.xacc x → sig₂.xacc (g x))
    (hneed : sig₂.need ≤ sig₁.need)
    (hm : ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg V) (σ : RState) (a : α₁) (e : Bool) (t : MachineData)
      (v : β) (σ' : RState),
      sig₁.regs σ a t → ConLecheX86.F2.Prove.F7.KRep V fe x σ → m₂ (g a) fe e σ = .ok (v, σ') →
        m₁ a fe e σ = .ok (v, σ'))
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
  · obtain ⟨_, _, hr, hrep, _⟩ := hargs
    intro s
    simp only [ConLecheX86.F2.Prove.F7.rmC, sepConj_emp, hcells, pure_sepConj, sepExists]
    rintro hh ⟨v, σ', x', φ', ⟨hok, hrs, hrep', hgeom, hext, hle, hext_pk⟩, hmem⟩
    exact ⟨v, σ', x', φ',
      ⟨hm _ _ _ _ _ _ _ _ hr hrep hok, hres _ _ _ hrs, hrep', hgeom, hext, hle, hext_pk⟩, hmem⟩

theorem abs1H_ok_iff
    (hpol : ∀ (p q : MemoPolicy) {st : Store}, st.WF → ∀ {e : Handle}, (st.decodeE e).isSome → ∀ (d k : Nat),
      abs1WF2 p st e d k = abs1WF2 q st e d k)
    {σ σ' : RState} (hwf : σ.store.WF) {e : Handle} (hd : (σ.store.decodeE e).isSome)
    (d : Nat) (v : Handle) :
    M3c.abs1HF2 e d σ = .ok (v, σ') ↔ abstract1HF2 e d 0 σ = .ok (v, σ') := by
  unfold M3c.abs1HF2 abstract1HF2
  simp only [ConLecheX86.Link.Red.runW_ok, hpol memoNever memoAlways hwf hd d 0]

theorem decode_of_regs0 {V : ConLecheX86.F2.Prove.F7.KView} {fe : EnvV} {x : ConLecheX86.F2.Prove.F7.KImg V}
    {σ : RState} {a : HD} {t : MachineData}
    (hr : HD.regs0 σ a t) (hrep : ConLecheX86.F2.Prove.F7.KRep V fe x σ) : (σ.store.decodeE a.i).isSome :=
  ConLecheX86.Prove.F7.IotaB.Mdl.decodeE_isSome_of_live hrep.1.wf hr.2.2.2

theorem abs1K_of_abs1I [XHost]
    (hpol : ∀ (p q : MemoPolicy) {st : Store}, st.WF → ∀ {e : Handle}, (st.decodeE e).isSome → ∀ (d k : Nat),
      abs1WF2 p st e d k = abs1WF2 q st e d k)
    {V : ConLecheX86.F2.Prove.F7.KView} {nd : Nat} {entry : Int64}
    (h : (ConLecheX86.F2.Prove.F7.Infer.abs1I V nd).Meets 0 entry) :
    (ConLecheX86.F2.Prove.F7.abs1K V nd).Meets 0 entry :=
  rmC_refine_atL62 id (fun _ _ _ hr => hr) (fun _ => rfl) (fun _ hx => hx) (Nat.le_refl _)
    (fun _ _ _ a _ _ v _ hr hrep hok =>
      (abs1H_ok_iff hpol hrep.1.wf (decode_of_regs0 hr hrep) a.d v).2 hok)
    (fun _ _ _ hs => hs) h

end ConLecheX86.F2.Compose.Bridge.Abs1KI
