import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F11.G0.Code
import ConLecheX86.Prove.F11.WalkArena
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.M4b.Proof.Facts.ExprOps
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind

set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.G0.PiResult

open ConLecheX86.Prove.F11.WalkPureAux (kids lt3 lt_fuel fuel_lt ok_bind)
open ConLecheX86.Link.Ind.Facts (ExprOpsAux.tagOf_apply ExprOpsAux.viewBind_apply)

variable {σ : Type} [IndCtx σ]

/-! ## The arena: a node's tag byte and word 1 -/

open ConLecheX86.Prove.Store (ArenaOK FieldsOK pack fld pack_toNat)
open ConLecheX86.Prove.F11 (words_e_ge)

theorem tag_pi_iff (v : NodeE) : ConLecheX86.Prove.Store.tagOf (.e v) = 7 ↔ ∃ ty b, v = .forallE ty b := by
  cases v <;> simp [ConLecheX86.Prove.Store.tagOf]

/-! ## The cut table -/

variable [XHost]

end ConLecheX86.Prove.F11.G0.PiResult
