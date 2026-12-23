import ConLecheX86.Prove.F11.InstPisWithC
import ConLecheX86.Prove.F11.InstPisWithModel
import ConLecheX86.Prove.F11.WalkArena
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.Store.StoreLemmas
import AsmRead
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.Prove.F11.InstPis

open ConLecheX86.Prove.F11

/-! ## The proof of the contract -/

section Contracts

variable [XHost] (T : TierI)

/-! ## Small facts -/

/-! ## The cuts -/

omit [XHost] in
theorem sat_pure {m : Mem 64} {φ : Prop} {P : SepProp} (h : m ⊨ ⌜φ⌝ ∗ P) : φ ∧ m ⊨ P := by
  obtain ⟨hh, hp, hk⟩ := h
  rw [pure_sepConj] at hp
  exact ⟨hp.1, hh, hp.2, hk⟩

end Contracts

end ConLecheX86.Prove.F11.InstPis
