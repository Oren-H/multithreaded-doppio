import ConLecheX86.F2.Prove.Head.RegRecrBase
import ConLecheX86.F2.Prove.Head.CountsC
import ConLecheX86.F2.Prove.Head.Cuts

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

/-! ## The place -/

/-- **The address of a slot counted down from behind the major**: `-4(%r13,%rax)` is the major's, `-8(%r13,%rax)` the one before it. -/
theorem slot_down {b r13 x : BitVec 64} {a j c : Nat} (h13 : r13 = slotAt b a) (hx : x = BitVec.ofNat 64 (4 * (j + c))) (hj : a + j < 2048) (hc : c < 2048) :
    r13 + x - BitVec.ofNat 64 (4 * c) = b + 128#64 + BitVec.ofNat 64 (4 * (a + j)) := by
  subst h13 hx
  unfold slotAt Area.off
  apply BitVec.eq_of_toNat_eq
  have hb := b.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem neg4 : (-4 : Int64).toBitVec = -(BitVec.ofNat 64 (4 * 1)) := by decide

/-! ## The model's ways out -/

section

variable {P : WmP} {s : MS} {σ : RState} {m : Nat}

/-- **No application is asked for**: the tag at which it would be is no node's. -/
theorem rHot_off : rHot P s m σ = .ok (none, σ) := by
  unfold rHot
  rw [ite_eq_left (.inr (by decide))]; rfl

/-- No node has the tag at which it would be asked. -/
theorem tag_noHot (v : NodeE) : tagOf (.e v) ≠ hotMajor := by cases v <;> simp [tagOf, hotMajor]

end

end ConLecheX86.F2.Prove.Head
