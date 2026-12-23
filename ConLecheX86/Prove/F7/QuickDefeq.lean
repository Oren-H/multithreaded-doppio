import ConLecheX86.Prove.F7.DefeqArms
import X86WP.Heap.Store
import Kraken.X64.Parser
import ConLecheX86.M1.LinkHC
import AsmRead
import ConLecheX86.Prove.Lvl.EquivC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLeche

namespace ConLecheX86.Prove.F7.QuickDefeq

open ConLecheX86.Prove.F7.Arm

/-! ## The code (the text's blocks, in order) -/

/-! ## The model's answers, case by case (run equations) -/

section Model

open ConLecheX86.Link

private theorem fld_unf (w : BitVec 64) (lo n : Nat) : fld w lo n = w.toNat / 2 ^ lo % 2 ^ n := rfl

/-- The tag byte of a node, zero-extended to 32 bits. -/
theorem tag32 {st : Store} {ws : List (BitVec 64)} (har : ArenaOK st ws) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (ws.getD h 0#64)) = BitVec.ofNat 32 (tagOf (.e v)) := by
  have ht := tag_of_viewE har hv
  simp only [fld_unf, Nat.pow_zero, Nat.div_one] at ht
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [ht]

theorem tagOf_lt (v : Node) : tagOf v < 32 := by
  rcases v with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _ | _) | _ | (_ | _ | _) | _ <;>
    exact Nat.le_of_ble_eq_true rfl

end Model

/-! ## The contracts -/

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-! ## The region proof -/

end ConLecheX86.Prove.F7.QuickDefeq
