import ConLecheX86.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.Prove.F11.Drv.BlockFlagsCheckCode
import ConLecheX86.Prove.F11.StreamRO
import ConLecheX86.Prove.Env.Base
import X86WP.Loop.Tactic
import X86WP.Heap.Narrow

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace ConLecheX86.Prove.F11.Drv.BlockFlagsCheck

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLeche (IndFlags Level)

variable {σ : Type} [IndCtx σ]

/-! ## The model's side -/

/-! ## The machine's side: the facts the cuts carry -/

variable [XHost]

/-! ## Helpers -/

omit [XHost] in
/-- Three read-only copies taken out of the chunks. -/
theorem ro_take3 {R : RO} {a b c : BitVec 64} {A B C : List (BitVec 64)} (ha : InRO R a A) (hb : InRO R b B)
    (hc : InRO R c C) : ROCells R ⊢ ROCells R ∗ (a ↦₆₄ᵣ* A) ∗ (b ↦₆₄ᵣ* B) ∗ (c ↦₆₄ᵣ* C) := by
  refine SepProp.entails_trans (ro_take ha) ?_
  refine SepProp.entails_trans (sepConj_mono_left (ro_take hb)) ?_
  refine SepProp.entails_trans (sepConj_mono_left (sepConj_mono_left (ro_take hc))) ?_
  xent

omit [XHost] in
theorem ro_give3 {R : RO} {a b c : BitVec 64} {A B C : List (BitVec 64)} (ha : InRO R a A) (hb : InRO R b B)
    (hc : InRO R c C) : ROCells R ∗ (a ↦₆₄ᵣ* A) ∗ (b ↦₆₄ᵣ* B) ∗ (c ↦₆₄ᵣ* C) ⊢ ROCells R := by
  refine SepProp.entails_trans ?_ (ro_give ha)
  refine SepProp.entails_trans ?_ (sepConj_mono_left (ro_give hb))
  refine SepProp.entails_trans ?_ (sepConj_mono_left (sepConj_mono_left (ro_give hc)))
  xent

/-- A record of the chunks is readable. -/
theorem InRO.rd {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (hR : ROAcc R) (h : InRO R a rec) :
    RdOK a (8 * rec.length) := by
  induction R with
  | nil => obtain ⟨c, hc, -⟩ := h; cases hc
  | cons c R ih =>
    obtain ⟨c', hc', o, rfl, hl, hr⟩ := h
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hR.1.sub _ _ (by omega)
    · exact ih hR.2 ⟨c', hc', o, rfl, hl, hr⟩

/-! ## The regions -/

/-! ## The theorem -/

end ConLecheX86.Prove.F11.Drv.BlockFlagsCheck
