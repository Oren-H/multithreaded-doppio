import ConLecheX86.F2.Prove.F5c.LiftIlpX

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.View (WholeLaws wholeKView)

namespace ConLecheX86.F2.Prove.F5c.Lift.IlpX

variable [XHost]

/-- **The knot form's arguments give `LpsFit`** (`Leaf.ilpXA`'s `.ro` arm is the no-wrap), so the form with the gap
is the plain form. -/
theorem instLPXK_of_lpsFit {T : ConLecheX86.F2.Prove.F11.TierI} {L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V}
    {nd : Nat} {entry : Int64}
    (h : (withLpsFit (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T L nd)).Meets 0 entry) :
    (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T L nd).Meets 0 entry := by
  refine Contract.Meets.refine h ?_
  intro y t _ _ hargs hacc _
  refine ⟨y, emp, ?_, ⟨hargs, ?_⟩, hacc, ?_, fun _ hr => hr, fun _ _ he => he⟩
  · rw [sepConj_emp]
    exact Entails.of_eq rfl
  · obtain ⟨-, hx⟩ := hargs
    change ConLecheX86.F2.Prove.F11.Leaf.ilpXA T L y t.noMem at hx
    unfold ConLecheX86.F2.Prove.F11.Leaf.ilpXA at hx
    first
      | unfold ConLecheX86.F2.Prove.F5c.Lift.IlpX.LpsFit
      | unfold ConLecheX86.Prove.F5c.Lift.IlpX.LpsFit
    revert hx
    cases y.a.loc with
    | ro A => exact fun hx => hx
    | env A => exact fun _ => trivial
  · intro s
    rw [sepConj_emp]
    exact Entails.of_eq rfl

theorem instLPXK_of_native_plain_dw {L2 : ConLecheX86.Model.Lim2} (Lw : WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hTV : T.V = wholeKView Lw)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {nd : Nat} (hnd : 32 ≤ nd)
    (hn : ∀ i0, (ConLecheX86.F2.Prove.F5c.ilpC
      (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0))).Meets 0
      (Kraken.Labels.label! "inst_lparams")) :
    (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T L nd).Meets 0 (Kraken.Labels.label! "inst_lparams") :=
  instLPXK_of_lpsFit (instLPXK_of_native_dw Lw T hTV L hnd hn)

end ConLecheX86.F2.Prove.F5c.Lift.IlpX
