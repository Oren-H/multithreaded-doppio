import ConLecheX86.F2.Prove.F11.Drv.PassSizeQSupply
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR10
import ConLecheX86.Prove.F11.DgenMajors

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.Pass
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.Pass

open_if_ns ConLecheX86.F2.Prove.F11.Drv

variable [XHost] (T : TierI)

theorem passIdxQ (FA : FlagsView) (nd : Nat) (a : IArgs T PassA) (t : MachineData) :
    ConLecheX86.F2.Prove.F11.Drv.Pass.PassIdxQ T FA nd a t := by
  intro s g fe1 p1 σ1 σ2 σ3 σ4 r1 hdr0 hdr1 C ctx holes cw rt2 rt3 x rd ms _ _ _ _ hcls M hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hms⟩ := id hcls
  exact (hms M hM).2.2.2.1

end ConLecheX86.F2.Prove.F11.Drv.Pass
