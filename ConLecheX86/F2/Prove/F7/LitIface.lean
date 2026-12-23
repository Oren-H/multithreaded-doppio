import ConLecheX86.Prove.F7.LitSlots
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.Prove.Env.Contracts
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Views2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7.LitOk

namespace ConLecheX86.F2.Prove.F7.LitC

/-- The ghost values: the store and its image, the view and its image, the fuel, the word `S_LIT_RES`, the H area. -/
structure Args where
  st : Store
  V : EnvV
  img : StoreImg2
  e : EnvImg
  f : Nat
  lr : BitVec 64
  hs : List (BitVec 32)

/-- The two spellings of a list of 32-bit cells are the same assertion. -/
theorem words32_eq (a : BitVec 64) (hs : List (BitVec 32)) :
    X86WP.Heap.pointsToWords32 a hs = ConLecheX86.Prove.Store.pointsToWords32 a hs := by
  induction hs generalizing a with
  | nil => rfl
  | cons v vs ih => simp only [X86WP.Heap.pointsToWords32, ConLecheX86.Prove.Store.pointsToWords32, ih]

/-- The memory of the two functions: the store and the environment (`env_find`'s), the fuel, `S_LIT_RES`, the H
area. -/
def Cells (B S : BitVec 64) (x : Args) (f : Nat) : SepProp :=
  StoreCells2 B S x.img ∗ EnvCells S x.e ∗ ConLecheX86.Prove.Env.FuelCell S f ∗ LitCell S x.lr ∗
    X86WP.Heap.pointsToWords32 (S + 8192#64) x.hs

/-- What both functions ask of the ghost values: the images stand for the store and the view, and the word
`S_LIT_RES` holds the three flags of the table. -/
def Rep (x : Args) : Prop :=
  StoreImgOK2 x.st x.img ∧ ConLecheX86.F2.Prove.Env.EnvRep x.st x.V x.img x.e ∧ x.f < 2 ^ 64 ∧
    x.hs.length = 4096 ∧ LitBasis x.st x.V x.lr x.hs

variable [XHost]

/-- The access facts of both functions. -/
def Acc (B S : BitVec 64) (x : Args) : Prop :=
  StoreAcc2 B S x.img ∧ EnvAcc x.e ∧ RdOK (S + 8192#64) 16384

/-- The contract of `lit_ok` at the mask `m`: `1` (a `Nat` literal), `4` (a byte array literal), `2` (a string
literal). -/
def litOkX (m : Nat) : Contract Args where
  pre x t := Cells t.regs.r15.toBitVec t.regs.r14.toBitVec x x.f
  args x t := Rep x ∧ (m = 1 ∨ m = 2 ∨ m = 4) ∧ t.regs.rdi.toBitVec.toNat % 2 ^ 32 = m ∧
    NamesAt x.st x.hs (slotsOf m)
  acc x t := Acc t.regs.r15.toBitVec t.regs.r14.toBitVec x
  post x t _ := ∃∗ f' : Nat, ⌜f' ≤ x.f⌝ ∗ Cells t.regs.r15.toBitVec t.regs.r14.toBitVec x f'
  res x _ s := s.regs.rax.toBitVec = if found x.st x.V x.hs (slotsOf m) then 1#64 else 0#64
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted"

/-- The two flags of the literals over bytes at the view: a string literal's and a byte array literal's. -/
def flags (st : Store) (V : EnvV) (hs : List (BitVec 32)) : Bool × Bool :=
  (found st V hs (slotsOf 2), found st V hs (slotsOf 4))

/-- The contract of `lit_stored` at the literal node `h` whose word 1 is `w`. -/
def litStoredX (h w : Nat) : Contract Args where
  pre x t := Cells t.regs.r15.toBitVec t.regs.r14.toBitVec x x.f
  args x t := Rep x ∧ x.st.node? h = some (.e (.strLit w)) ∧ t.regs.rdi.toBitVec.toNat = h ∧
    NamesAt x.st x.hs (slotsOf 2)
  acc x t := Acc t.regs.r15.toBitVec t.regs.r14.toBitVec x
  post x t _ := ∃∗ f' : Nat, ⌜f' ≤ x.f⌝ ∗ Cells t.regs.r15.toBitVec t.regs.r14.toBitVec x f'
  res x _ s := s.regs.rax.toBitVec = if litFlagAt (flags x.st x.V x.hs) w then 1#64 else 0#64
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted"

end ConLecheX86.F2.Prove.F7.LitC
