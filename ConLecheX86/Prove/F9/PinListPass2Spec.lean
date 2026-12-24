import ConLecheX86.Prove.F9.PinListSpec
import ConLecheX86.Prove.F9.Exh

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link
open ConLecheX86.Prove.Store ConLecheX86.Prove.F9.Pin ConLecheX86.Prove.F9.PinsB ConLecheX86.Prove.F1.Decl

namespace ConLecheX86.Prove.F9.PinList

variable [XHost]

/-! ## The values PASS 2 reads from the frame -/

/-- The block's header word (its three counts). -/
def hw (x : LArgs) : Nat := hdrW x.d.bw x.o

/-- The header's TYPE count. -/
def nTv (x : LArgs) : Nat := cntT (hw x)

/-- The header's TYPE and CTOR counts together. -/
def ntcv (x : LArgs) : Nat := cntT (hw x) + cntC (hw x)

/-- The word index of member `i` of the block. -/
def memb (x : LArgs) (i : Nat) : Nat := memW x.d.bw x.o (ntcv x) i

/-- The address of pin record `r0` (`rsi` at the call, `[rsp+32]`). -/
def Pb (x : LArgs) : BitVec 64 := x.S + BitVec.ofNat 64 (8192 + 4 * recBase x.r0)

/-- The address of the block's header word (`rdi` at the call, `[rsp+24]`). -/
def Hb (x : LArgs) : BitVec 64 := x.d.bb + BitVec.ofNat 64 (8 * x.o)

/-! ## The frame -/

/-! ## The frame is given back to the stack area -/

/-- The 120 bytes of the frame, split into the words the cut names them by. -/
theorem region120 (a : BitVec 64) :
    memRegion a 120 = memRegion a 24 ∗ memRegion (a + 24#64) 8 ∗ memRegion (a + 32#64) 8 ∗ memRegion (a + 40#64) 8 ∗ memRegion (a + 48#64) 8 ∗ memRegion (a + 56#64) 8 ∗ memRegion (a + 64#64) 8 ∗ memRegion (a + 72#64) 8 ∗ memRegion (a + 80#64) 8 ∗ memRegion (a + 88#64) 8 ∗ memRegion (a + 96#64) 8 ∗ memRegion (a + 104#64) 8 ∗ memRegion (a + 112#64) 8 := by
  have e0 : memRegion a 120 = memRegion a 24 ∗ memRegion (a + 24#64) 96 :=
    memRegion_split a 24 96 (by decide)
  have e1 : memRegion (a + 24#64) 96 = memRegion (a + 24#64) 8 ∗ memRegion (a + 32#64) 88 := by
    rw [show a + 32#64 = a + 24#64 + BitVec.ofNat 64 8 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact memRegion_split (a + 24#64) 8 88 (by decide)
  have e2 : memRegion (a + 32#64) 88 = memRegion (a + 32#64) 8 ∗ memRegion (a + 40#64) 80 := by
    rw [show a + 40#64 = a + 32#64 + BitVec.ofNat 64 8 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact memRegion_split (a + 32#64) 8 80 (by decide)
  have e3 : memRegion (a + 40#64) 80 = memRegion (a + 40#64) 8 ∗ memRegion (a + 48#64) 72 := by
    rw [show a + 48#64 = a + 40#64 + BitVec.ofNat 64 8 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact memRegion_split (a + 40#64) 8 72 (by decide)
  have e4 : memRegion (a + 48#64) 72 = memRegion (a + 48#64) 8 ∗ memRegion (a + 56#64) 64 := by
    rw [show a + 56#64 = a + 48#64 + BitVec.ofNat 64 8 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact memRegion_split (a + 48#64) 8 64 (by decide)
  have e5 : memRegion (a + 56#64) 64 = memRegion (a + 56#64) 8 ∗ memRegion (a + 64#64) 56 := by
    rw [show a + 64#64 = a + 56#64 + BitVec.ofNat 64 8 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact memRegion_split (a + 56#64) 8 56 (by decide)
  have e6 : memRegion (a + 64#64) 56 = memRegion (a + 64#64) 8 ∗ memRegion (a + 72#64) 48 := by
    rw [show a + 72#64 = a + 64#64 + BitVec.ofNat 64 8 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact memRegion_split (a + 64#64) 8 48 (by decide)
  have e7 : memRegion (a + 72#64) 48 = memRegion (a + 72#64) 8 ∗ memRegion (a + 80#64) 40 := by
    rw [show a + 80#64 = a + 72#64 + BitVec.ofNat 64 8 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact memRegion_split (a + 72#64) 8 40 (by decide)
  have e8 : memRegion (a + 80#64) 40 = memRegion (a + 80#64) 8 ∗ memRegion (a + 88#64) 32 := by
    rw [show a + 88#64 = a + 80#64 + BitVec.ofNat 64 8 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact memRegion_split (a + 80#64) 8 32 (by decide)
  have e9 : memRegion (a + 88#64) 32 = memRegion (a + 88#64) 8 ∗ memRegion (a + 96#64) 24 := by
    rw [show a + 96#64 = a + 88#64 + BitVec.ofNat 64 8 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact memRegion_split (a + 88#64) 8 24 (by decide)
  have e10 : memRegion (a + 96#64) 24 = memRegion (a + 96#64) 8 ∗ memRegion (a + 104#64) 16 := by
    rw [show a + 104#64 = a + 96#64 + BitVec.ofNat 64 8 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact memRegion_split (a + 96#64) 8 16 (by decide)
  have e11 : memRegion (a + 104#64) 16 = memRegion (a + 104#64) 8 ∗ memRegion (a + 112#64) 8 := by
    rw [show a + 112#64 = a + 104#64 + BitVec.ofNat 64 8 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact memRegion_split (a + 104#64) 8 8 (by decide)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]

/-! ## The facts that hold through PASS 2 -/

/-! ## The cut table -/

/-- The cuts of PASS 2. `lr` and `lt` carry the rule counter `j`, which the code keeps in the frame word
`[rsp+64]` and not in a register: the measure must see it. -/
inductive Cut2 where
  /-- `pin_list_ok__links`, the entry of PASS 2. -/
  | links
  /-- `pin_list_ok__l`, the member loop (counter `rbp`). -/
  | l
  /-- `pin_list_ok__lr`, the rule loop of the REC member `rbp` (counter `j`). -/
  | lr (j : Nat)
  /-- `pin_list_ok__lt`, the search for the constructor's record by name (counter `rcx`). -/
  | lt (j : Nat)

/-! ## The interface with PASS 1 -/

end ConLecheX86.Prove.F9.PinList
