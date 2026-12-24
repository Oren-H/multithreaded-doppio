import ConLecheX86.F2.Prove.F7.ReduceNatBase
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Cached
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open Kraken.X64.Parser
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.ReduceNat
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.ReduceNat

/-! ## Store-free helpers -/

/-- A `wpS` goal at a weaker assertion. -/
theorem be_wpS_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) :
    wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

/-- The return's `rsp`: three pops and the `ret` above the frame's bottom. -/
theorem be_rsp_ret {a b : BitVec 64} (h : a = b - 24#64) : a + 32#64 = b + 8#64 := by rw [h]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem be_off24_16 (a : BitVec 64) : a + 24#64 - 16#64 = a + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem be_off24_8 (a : BitVec 64) : a + 24#64 - 8#64 = a + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- The flag number read at the register's unit is the one at the name node's handle. -/
theorem be_flag_eq {us : List (BitVec 32)} {r : BitVec 64} {c : Nat} (hr : r.toNat = c) :
    (u64At us (r.toNat + 4) >>> 32).toNat % 32 = (u64At us (c + 4) >>> 32).toNat % 32 := by
  rw [hr]

end ConLecheX86.F2.Prove.F7.ReduceNat
