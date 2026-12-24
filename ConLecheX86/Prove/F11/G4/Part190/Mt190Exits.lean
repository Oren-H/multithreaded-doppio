import ConLecheX86.Prove.F11.G4.Part144.MtCuts
import ConLecheX86.Pilot.WordArrays

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.Part190.MtExits

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P6
open ConLecheX86.Prove.F11.G4.Part144 ConLecheX86.Prove.F11.G4.Part144.Mt
open ConLecheX86.Prove.F11.G4.Part144.MinorTy

variable [XHost] (T : TierI)

omit [XHost] in
/-- **The thirteen frame slots at their own addresses.** `cuts … |>.mem (.ret …)` carries them as the
aggregate `cellsDown rsp 13`, and the exits hold them as thirteen separate words below the
caller's `rsp`; this is the one equation that brings the two together. -/
theorem cellsDown13 (r : BitVec 64) :
    cellsDown (r - 136#64) 13 =
      memRegion (r - 136#64) 8 ∗ memRegion (r - 128#64) 8 ∗ memRegion (r - 120#64) 8 ∗
        memRegion (r - 112#64) 8 ∗ memRegion (r - 104#64) 8 ∗ memRegion (r - 96#64) 8 ∗
          memRegion (r - 88#64) 8 ∗ memRegion (r - 80#64) 8 ∗ memRegion (r - 72#64) 8 ∗
            memRegion (r - 64#64) 8 ∗ memRegion (r - 56#64) 8 ∗ memRegion (r - 48#64) 8 ∗
              memRegion (r - 40#64) 8 := by
  simp only [cellsDown, sepConj_emp]
  rw [show r - 136#64 + 8#64 = r - 128#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 128#64 + 8#64 = r - 120#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 120#64 + 8#64 = r - 112#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 112#64 + 8#64 = r - 104#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 104#64 + 8#64 = r - 96#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 96#64 + 8#64 = r - 88#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 88#64 + 8#64 = r - 80#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 80#64 + 8#64 = r - 72#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 72#64 + 8#64 = r - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 64#64 + 8#64 = r - 56#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 56#64 + 8#64 = r - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 48#64 + 8#64 = r - 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-! ## The exit after call 2 (`ib_open_pis` answered `none`) -/

/-! ## The exit after call 3 (`ib_target_pi_doms_with` answered `none`) -/

end ConLecheX86.Prove.F11.G4.Part190.MtExits
