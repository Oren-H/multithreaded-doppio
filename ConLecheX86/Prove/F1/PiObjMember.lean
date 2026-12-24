import ConLecheX86.Prove.F1.PiObjMem
import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Heap.Window
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLeche ConLeche.Frontend

namespace ConLecheX86.Prove.F1.PiObj

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Obj ConLecheX86.Prove.F1.Desc
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs)

variable [XHost]

/-- A load from a read-only word list, stated at the goal (the memory assertion taken from it). -/
theorem wpS_rdRO {prog : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {W : List (BitVec 64)} (i off : Nat) (w : Width) {addr : BitVec 64}
    (h : ∃ F, P ⊢ (a ↦₆₄ᵣ* W) ∗ F) (hi : i < W.length) (hoff : off + w.bytes ≤ 8)
    (haddr : addr = a + BitVec.ofNat 64 (8 * i + off))
    (k : X86WP.MemRd (SepProp.Satisfies P) addr w ((W.getD i 0#64 >>> (8 * off)).setWidth w.bits) →
      X86WP.wpS prog Q E s (SepProp.Satisfies P)) :
    X86WP.wpS prog Q E s (SepProp.Satisfies P) :=
  let ⟨_, hF⟩ := h; k (rdRO_at i off w hF hi hoff haddr)

omit [XHost] in
theorem sw_pow {j : Nat} (hj : j < 32) : BitVec.setWidth 64 (BitVec.ofNat 32 (2 ^ j)) = BitVec.ofNat 64 (2 ^ j) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : 2 ^ j < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hj
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]

end ConLecheX86.Prove.F1.PiObj
