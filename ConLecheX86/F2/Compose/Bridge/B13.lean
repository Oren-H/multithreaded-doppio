import ConLecheX86.Compose.Bridge.B13
import ConLecheX86.Prove.F9.EnsureSort
import ConLecheX86.F2.Prove.F9.EnsureSort
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Compose.Bridge.B13
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.B13

/-! ## The model side -/

section Machine

variable [XHost]

/-! ## The bridge, for any model that agrees with `ensureSortH` at every tower -/

theorem ensureSortRm_of_ensureSortC {T : ConLecheX86.F2.Prove.F11.TierI} {nd : Nat} (hnd : 16 ≤ nd)
    {m : HD → EnvV → Bool → RM Handle}
    (hm : ∀ (x : HD) (fe : EnvV) (e : Bool) (σ : RState) (p : Handle × RState),
      ensureSortH (T.K fe fuelTop e) x.d x.i σ = .ok p → m x fe e σ = .ok p)
    (h : (ConLecheX86.F2.Prove.F9.ESort.ensureSortC T.V T.K fuelTop).Meets 0 (Kraken.Labels.label! "ensure_sort")) :
    (rmC T.V { regs := HD.regs, res := ConLecheX86.Prove.F11.resL, need := nd } m fuelTop).Meets 0
      (Kraken.Labels.label! "ensure_sort") := by
  refine Contract.Meets.refine h ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, hregs, hrep, hφn, hφt, hslack, hneed⟩ := hargs
  have hneed' : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  refine ⟨y, emp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [sepConj_emp]; exact entails_refl _
  ·
    refine ⟨h14, h15, hregs, hrep, hφn, hφt, hslack, ?_⟩
    show y.lo.toNat + 16 ≤ t.noMem.regs.rsp.toBitVec.toNat
    omega
  ·
    exact hacc
  ·
    intro s
    rw [sepConj_emp]
    refine Entails.sepExists_elim fun v => Entails.sepExists_elim fun σ' => Entails.sepExists_elim fun x' =>
      Entails.sepExists_elim fun φ' => ?_
    refine SepProp.pure_elim fun hp => ?_
    obtain ⟨hrun, hres, hrep', hgeo, hext, hφ, hext_pk⟩ := hp
    have hres' : ConLecheX86.Prove.F9.ESort.resL v σ' s := hres
    exact Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x'
      (Entails.sepExists_right φ' (SepProp.pure_intro
        ⟨hm y.a y.fe y.e y.σ (v, σ') hrun, hres'.1, hrep', hgeo, hext, hφ, hext_pk⟩))))
  ·
    intro _ _; trivial
  ·
    intro _ _ he; exact he

/-! ## `ensureSortKC` with its model at the ghost's tower -/

/-- **`ensure_sort(rdi e, rsi d)` with the model at the ghost's tower**: `ensureSortKC T nd`
with `T.I.ensureSort fe` at the plain tower (definitionally `ensureSortKC`'s model there) and the knot's eager
record `ensureSortK (T.K fe fuelTop true)` at the eager tower. -/
def ensureSortKCt (T : ConLecheX86.F2.Prove.F11.TierI) (nd : Nat) : Contract (KArgs T.V HD) :=
  rmC T.V { regs := HD.regs, res := ConLecheX86.Prove.F11.resL, need := nd }
    (fun x fe e => bif e then ensureSortK (T.K fe fuelTop true) x.d x.i else T.I.ensureSort fe x.d x.i) fuelTop

theorem ensureSortKCt_of_ensureSortC {T : ConLecheX86.F2.Prove.F11.TierI} {nd : Nat} (hnd : 16 ≤ nd)
    (h : (ConLecheX86.F2.Prove.F9.ESort.ensureSortC T.V T.K fuelTop).Meets 0 (Kraken.Labels.label! "ensure_sort")) :
    (ensureSortKCt T nd).Meets 0 (Kraken.Labels.label! "ensure_sort") := by
  refine ensureSortRm_of_ensureSortC hnd ?_ h
  intro x fe e σ p hp
  cases e with
  | false =>
    show T.I.ensureSort fe x.d x.i σ = .ok p
    rw [T.ensureSort_eq]
    exact ensureSortK_of_H hp
  | true =>
    exact ensureSortK_of_H hp

theorem ensureSortKC_of_ensureSortC {T : ConLecheX86.F2.Prove.F11.TierI} {nd : Nat} (hnd : 16 ≤ nd)
    (h : (ConLecheX86.F2.Prove.F9.ESort.ensureSortC T.V T.K fuelTop).Meets 0 (Kraken.Labels.label! "ensure_sort")) :
    (F2.Prove.F11.ensureSortKC T nd).Meets 0 (Kraken.Labels.label! "ensure_sort") :=
  ensureSortKCt_of_ensureSortC hnd h

end Machine

end ConLecheX86.F2.Compose.Bridge.B13
