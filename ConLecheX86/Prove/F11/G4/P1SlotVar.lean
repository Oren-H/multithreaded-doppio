import ConLecheX86.Prove.F11.G4.P1Lists
import ConLecheX86.Prove.F11.G4.PiecesCode
import ConLecheX86.Prove.F11.G4.Calls
import ConLecheX86.Prove.F11.KCallees
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.M3a.RedBase
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.Prove.F7.KArm
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.P1

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4.PiecesCode (code code_eq_text)

theorem any_absorb' {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

variable [XHost] (T : TierI)

end ConLecheX86.Prove.F11.G4.P1
