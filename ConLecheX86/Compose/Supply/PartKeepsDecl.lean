import ConLecheX86.Compose.Values.F9PinsWhole
import ConLecheX86.Prove.F11.EnvKeepRead
import AsmRead
import Kraken.X64.Parser
import X86WP.Policy

open Kraken.X64

open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F11.EnvKeepRead

namespace ConLecheX86.Compose.PartKd

open ConLecheX86.Prove.F9.Arms

/-- **What one conjunct of `KeepsDecl` says of one step**: the declaration words and the environment table
both stay. -/
abbrev KdE {C : CoreI} (σ σ' : DS C) : Prop :=
  (C.store σ'.core).decl = (C.store σ.core).decl ∧ σ'.env = σ.env

/-- **What a core step must give** for the lifts below: the declaration words stay. -/
abbrev KdC (C : CoreI) {α : Type} (m : WM C.CS α) : Prop :=
  Keeps (fun c c' => (C.store c').decl = (C.store c).decl) m

/-- **The projection from F11's spelling.** A knot-level `KDeclKeep` keeps the triple
`(decl, natRes, strRes)`; a conjunct of `KeepsDecl` asks for `decl` alone. -/
theorem kdC_of_kDeclKeep {mkB : EnvV → Bodies} {α : Type} {m : WM (knotCore mkB).CS α}
    (h : Knot.KDeclKeep m) : KdC (knotCore mkB) m :=
  fun c c' a hm => (DeclFlags.parts (h c c' a hm)).1

/-! ## The two lifts -/

/-- **A core call inside the arms' monad**: the environment table is untouched by construction, the
declaration words by the core's own fact. -/
theorem kdE_of_liftC {C : CoreI} {α : Type} {m : WM C.CS α} (h : KdC C m)
    {σ σ' : DS C} {a : α} (hm : liftC C m σ = .ok (a, σ')) : KdE σ σ' := by
  unfold liftC at hm
  split at hm
  · rename_i a' c' he
    simp only [Except.ok.injEq, Prod.mk.injEq] at hm
    obtain ⟨-, rfl⟩ := hm
    exact ⟨h _ _ _ he, rfl⟩
  · cases hm

/-- **A core call that also writes the pin state back**: the same, the pin state being no part of `KdE`. -/
theorem kdE_of_pinC {C : CoreI} {m : WM C.CS Pins.PinSt} (h : KdC C m)
    {σ σ' : DS C} {a : Unit} (hm : pinC C m σ = .ok (a, σ')) : KdE σ σ' := by
  unfold pinC at hm
  split at hm
  · rename_i p c' he
    simp only [Except.ok.injEq, Prod.mk.injEq] at hm
    obtain ⟨-, rfl⟩ := hm
    exact ⟨h _ _ _ he, rfl⟩
  · cases hm

end ConLecheX86.Compose.PartKd
