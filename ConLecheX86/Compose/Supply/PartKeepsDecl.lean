import ConLecheX86.Compose.Values.F9PinsWhole
import ConLecheX86.Prove.F11.EnvKeepRead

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

/-! ## The two lifts -/

end ConLecheX86.Compose.PartKd
