import ConLecheX86.Prove.F11.G4T.KSpec
import ConLecheX86.Prove.F11.KCallees
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F11G4T1
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F7.KArm
import ConLecheX86.Prove.F9.Words32RO
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.Prove.F11.G4T.K53Erase


/-! ## The code: the file's three functions -/

/-! ## The model: `mapM` one element further -/

/-! ## Lists in the room -/

theorem le_round8 (a : Nat) : a ≤ round8 a := by unfold round8; omega

/-! ## The frame: 72 bytes below the entry's `rsp` -/

/-! ## Opening the precondition's existential and pure facts -/

/-! ## The cut table -/

variable (T : TierI)

variable [XHost]

/-! ## The loop -/

/-! ## The entry -/

/-! ## The result -/

end ConLecheX86.Prove.F11.G4T.K53Erase
