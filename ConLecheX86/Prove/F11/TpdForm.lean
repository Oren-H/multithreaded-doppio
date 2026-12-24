import ConLecheX86.Prove.F11.DmatchSpec
import ConLecheX86.Prove.F11.TpdModel
import ConLecheX86.Prove.F11.Code.IbTargetParamsDefeq
import ConLecheX86.Prove.F11.TierLend
import ConLecheX86.Prove.F7.Knot
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.PartTpd

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.TargetParamsDefeq
open ConLecheX86.Prove.F11.Code.IbTargetParamsDefeq (code)

/-! ## The model, pair by pair -/

variable (T : TierI)

/-- The model's depth argument: `|pfvs| + SH_K`. -/
abbrev dArg (a : Args) : Nat := a.M.pfvs.length + a.p.k

/-- The number of pairs the loop runs: `min |ds| |eds|` (`r13`). -/
abbrev nmin (a : Args) : Nat := min a.M.ds.length a.eds.length

/-- The `a` side of the pair at `i` (an element of the class's `ds`) and the `b` side (of the recorded `eds`).
`i < nmin` on every path that reads them, so the default is never taken. -/
abbrev pairA (a : Args) (i : Nat) : Handle := a.M.ds.getD i 0
abbrev pairB (a : Args) (i : Nat) : Handle := a.eds.getD i 0

/-! ## The stack frame: fifteen words (four pushes and 88 bytes) -/

theorem seg8 (b : BitVec 64) (k n : Nat) (h : 8 + n ≤ 2 ^ 64) :
    memRegion (b + BitVec.ofNat 64 k) (8 + n) =
      memRegion (b + BitVec.ofNat 64 k) 8 ∗ memRegion (b + BitVec.ofNat 64 (k + 8)) n := by
  rw [memRegion_split _ 8 n h, BitVec.add_assoc]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

/-- `seg8` at a size `m = 8 + n` named as it stands. -/
theorem seg8' (b : BitVec 64) (k m n : Nat) (hm : m = 8 + n) (h : m ≤ 2 ^ 64) :
    memRegion (b + BitVec.ofNat 64 k) m =
      memRegion (b + BitVec.ofNat 64 k) 8 ∗ memRegion (b + BitVec.ofNat 64 (k + 8)) n := by
  subst hm; exact seg8 b k n h

/-- **The stack area at this function's frame**: fifteen cells of 8 bytes from `b` up (`b` the body's `rsp`,
`b + 120` the entry's), then the area below `b`. -/
theorem frameUp15 {lo b : BitVec 64} (hlo : lo.toNat ≤ b.toNat) (hb : b.toNat + 120 < 2 ^ 64) :
    memRegion lo ((b + 120#64).toNat - lo.toNat) =
      memRegion b 8 ∗ memRegion (b + 8#64) 8 ∗ memRegion (b + 16#64) 8 ∗ memRegion (b + 24#64) 8 ∗
        memRegion (b + 32#64) 8 ∗ memRegion (b + 40#64) 8 ∗ memRegion (b + 48#64) 8 ∗
        memRegion (b + 56#64) 8 ∗ memRegion (b + 64#64) 8 ∗ memRegion (b + 72#64) 8 ∗
        memRegion (b + 80#64) 8 ∗ memRegion (b + 88#64) 8 ∗ memRegion (b + 96#64) 8 ∗
        memRegion (b + 104#64) 8 ∗ memRegion (b + 112#64) 8 ∗
        memRegion lo (b.toNat - lo.toNat) := by
  have e120 : (b + 120#64).toNat = b.toNat + 120 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [e120, show b.toNat + 120 - lo.toNat = (b.toNat - lo.toNat) + 120 by lia,
    memRegion_split _ _ _ (by lia)]
  have eb : lo + BitVec.ofNat 64 (b.toNat - lo.toNat) = b + BitVec.ofNat 64 0 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  rw [eb]
  rw [seg8' b 0 120 112 rfl (by lia), seg8' b (0 + 8) 112 104 rfl (by lia),
    seg8' b (0 + 8 + 8) 104 96 rfl (by lia), seg8' b (0 + 8 + 8 + 8) 96 88 rfl (by lia),
    seg8' b (0 + 8 + 8 + 8 + 8) 88 80 rfl (by lia),
    seg8' b (0 + 8 + 8 + 8 + 8 + 8) 80 72 rfl (by lia),
    seg8' b (0 + 8 + 8 + 8 + 8 + 8 + 8) 72 64 rfl (by lia),
    seg8' b (0 + 8 + 8 + 8 + 8 + 8 + 8 + 8) 64 56 rfl (by lia),
    seg8' b (0 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8) 56 48 rfl (by lia),
    seg8' b (0 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8) 48 40 rfl (by lia),
    seg8' b (0 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8) 40 32 rfl (by lia),
    seg8' b (0 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8) 32 24 rfl (by lia),
    seg8' b (0 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8) 24 16 rfl (by lia),
    seg8' b (0 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8) 16 8 rfl (by lia)]
  simp only [Nat.reduceAdd]
  have z : b + BitVec.ofNat 64 0 = b := by simp
  rw [z, sepConj_comm]
  simp only [sepConj_assoc]

/-- The same fifteen cells named from the entry's `rsp` down (the pushes' form). -/
theorem frameDown15 {lo r : BitVec 64} (hlo : lo.toNat + 120 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 120#64) 8 ∗ memRegion (r - 112#64) 8 ∗ memRegion (r - 104#64) 8 ∗
        memRegion (r - 96#64) 8 ∗ memRegion (r - 88#64) 8 ∗ memRegion (r - 80#64) 8 ∗
        memRegion (r - 72#64) 8 ∗ memRegion (r - 64#64) 8 ∗ memRegion (r - 56#64) 8 ∗
        memRegion (r - 48#64) 8 ∗ memRegion (r - 40#64) 8 ∗ memRegion (r - 32#64) 8 ∗
        memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 ∗
        memRegion lo ((r - 120#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have hb : (r - 120#64).toNat = r.toNat - 120 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have he : r - 120#64 + 120#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have := frameUp15 (lo := lo) (b := r - 120#64) (by lia) (by lia)
  rw [he] at this
  rw [this, show r - 120#64 + 8#64 = r - 112#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 120#64 + 16#64 = r - 104#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 120#64 + 24#64 = r - 96#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 120#64 + 32#64 = r - 88#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 120#64 + 40#64 = r - 80#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 120#64 + 48#64 = r - 72#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 120#64 + 56#64 = r - 64#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 120#64 + 64#64 = r - 56#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 120#64 + 72#64 = r - 48#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 120#64 + 80#64 = r - 40#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 120#64 + 88#64 = r - 32#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 120#64 + 96#64 = r - 24#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 120#64 + 104#64 = r - 16#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 120#64 + 112#64 = r - 8#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-! ## The cuts -/

variable [XHost]

/-- The map record of kind `FMK_CANON` the text writes in its own frame (five words: kind 3, the openers'
address, their count, two unread). -/
def mapWords (a : Args) (tm : List (BitVec 64)) : List (BitVec 64) :=
  [3#64, tmPfvs tm, BitVec.ofNat 64 a.M.pfvs.length, 0#64, 0#64]

/-- The frame's own words at the loop head, from `rsp`: the map record (5), the holes' address, `eds`' address,
`|eds|`, the dead `a'` slot, the depth `d`, the dead `b'` slot. -/
def frameCells (a : Args) (tm : List (BitVec 64)) (sp : BitVec 64) : SepProp :=
  (sp ↦₆₄* mapWords a tm) ∗ ((sp + 40#64) ↦₆₄ a.hA) ∗ ((sp + 48#64) ↦₆₄ a.edsA) ∗
    ((sp + 56#64) ↦₆₄ BitVec.ofNat 64 a.eds.length) ∗ memRegion (sp + 64#64) 8 ∗
    ((sp + 72#64) ↦₆₄ BitVec.ofNat 64 (dArg a)) ∗ memRegion (sp + 80#64) 8

def frameCellsA (a : Args) (tm : List (BitVec 64)) (sp : BitVec 64) (aH : Handle) : SepProp :=
  (sp ↦₆₄* mapWords a tm) ∗ ((sp + 40#64) ↦₆₄ a.hA) ∗ ((sp + 48#64) ↦₆₄ a.edsA) ∗
    ((sp + 56#64) ↦₆₄ BitVec.ofNat 64 a.eds.length) ∗ ((sp + 64#64) ↦₆₄ BitVec.ofNat 64 (aH : Nat)) ∗
    ((sp + 72#64) ↦₆₄ BitVec.ofNat 64 (dArg a)) ∗ memRegion (sp + 80#64) 8

end ConLecheX86.Prove.F11.PartTpd
