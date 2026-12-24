import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F0.EntryLayoutSlices
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.Prove.F0.LayoutFactsM
import ConLecheX86.M1.Layout
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Prove.F0.LayoutCapM

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Model.Layout (W_STACK_LO W_STACK_HI C_STACK_SLACK W_END W_SMALL_MIN W_ARENA)
open ConLecheX86.Prove.F0.LayoutMap
open ConLecheX86.Prove.F9.ClCheck
open ConLecheX86.Prove.F9.Decl (room)

namespace ConLecheX86.Prove.F9.ClCheck.ELM

/-! ## Numbers -/

theorem addr_hole_slotM (W : BitVec 64) (h : Nat) (h1 : 2097160 ≤ h) (h2 : h < 2 ^ 64) :
    W + 2097152#64 + BitVec.ofNat 64 (h - 8 - 2097152) = W + BitVec.ofNat 64 h - 8#64 := by
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem addr_hole_topM (W : BitVec 64) (h : Nat) :
    W + BitVec.ofNat 64 h - 8#64 + BitVec.ofNat 64 8 = W + BitVec.ofNat 64 h := by
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem addr_slotM (W : BitVec 64) (h : Nat) (h1 : 8 ≤ h) (h2 : h < 2 ^ 64) :
    W + BitVec.ofNat 64 h - 8#64 = W + BitVec.ofNat 64 (h - 8) := by
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-! ## The fields over the map -/

/-- The map the layout lays out for the call. -/
def mapOf (a : CallArgs) : LMap := ofL (Lof a)

/-- A return of the capped `entry_layout`: L is at least `W_SMALL_MIN`. -/
def ElOK (a : CallArgs) : Prop := W_SMALL_MIN ≤ Lof a

theorem mapOf_is {a : CallArgs} (h : ElOK a) : (mapOf a).Is (Lof a) := ofL_is h

/-- The bottom of the stack area: W' + W_STACK_LO (the same in both maps). -/
def lo (a : CallArgs) : BitVec 64 := Wof a + BitVec.ofNat 64 W_STACK_LO

/-- The arena's base as the layout chose it (the S_ARENA_B word). -/
def B (a : CallArgs) : BitVec 64 := Wof a + BitVec.ofNat 64 (mapOf a).arena

variable [XHost]

open ConLecheX86.Prove.F0.Layout (Args cellsAt at' nb cellsAt_append cellsAt_filter)
open ConLecheX86.Model.Layout (S_STACK_TOP S_ARENA_B S_XREC_LIMIT S_HOISTIX_BYTES S_PBUF_BYTES S_STRBUF_BYTES
  S_SMALL S_ARENA_END S_WBASE S_IN_LEN S_WORK_LEN)

end ConLecheX86.Prove.F9.ClCheck.ELM

/-! Axiom prints: bare in this commit; guarded from its build. -/
