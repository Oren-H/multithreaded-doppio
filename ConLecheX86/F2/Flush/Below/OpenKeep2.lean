import ConLecheX86.F2.Flush.Below.Intern2Flags
import ConLecheX86.F2.Flush.Below.Intern2Below
import ConLecheX86.F2.Prove.F11.OpenRun
import ConLecheX86.Prove.F11.BelowKeep.Base

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.Prove.F11.EnvKeepRead ConLecheX86.Prove.F11.EnvKeepRead.Knot

namespace ConLecheX86.F2.Prove.F11.EnvKeepRead.Knot

/-- **An opened binder**: behind the body the open context is put back, so what the body keeps is kept. -/
theorem kDeclKeep_withOpenF2 {α : Type} {d : Nat} {T : Handle} {body : Handle → RM α} {first : Bool} (hb : ∀ v, KDeclKeep (body v)) :
    KDeclKeep (withOpenF2 d T body first) := fun s s' r h => by
  obtain ⟨-, -, v, st, s₁, hi, -, hr, rfl⟩ := ConLecheX86.F2.Prove.F11.OpenRun.withOpen_run h
  have h1 := hi (fun a b => DeclFlags a b) (fun _ => rfl) (fun _ _ _ h1 h2 => h2.trans h1) (fun _ _ _ _ h => ConLecheX86.F2.Prove.F11.EnvKeepRead.intern_flags2 h)
  have h2 := hb v _ s₁ r hr
  simp only [Prod.mk.injEq] at h1 h2 ⊢
  exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, rfl⟩

/-- A nest closed: nodes are interned, nothing else. -/
theorem kDeclKeep_closeHF2 (d : Nat) (vs : List Handle) (e : Handle) (c : Nat) : KDeclKeep (closeHF2 d vs e c) := fun s s' r h => by
  obtain ⟨st, h1, rfl⟩ := ConLecheX86.Prove.F11.OpenRun.runW_ok h
  exact ConLecheX86.F2.Prove.F11.OpenRun.closeW_interned h1 (fun a b => DeclFlags a b) (fun _ => rfl) (fun _ _ _ h1 h2 => h2.trans h1)
    (fun _ _ _ _ h => ConLecheX86.F2.Prove.F11.EnvKeepRead.intern_flags2 h)

end ConLecheX86.F2.Prove.F11.EnvKeepRead.Knot

namespace ConLecheX86.F2.Prove.F11.BelowKeep.Knot
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.Knot

end ConLecheX86.F2.Prove.F11.BelowKeep.Knot
