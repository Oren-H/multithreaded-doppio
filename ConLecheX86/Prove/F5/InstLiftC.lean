import ConLecheX86.Prove.Walk.LiftGoC
import ConLecheX86.M3a.Lift

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk

namespace ConLecheX86.Prove.F5.InstLift

/-- The T14 kind of `inst_lift` (R0 `WM_OFF_ILIFT` = 4 * C_WALK_BYTES). -/
abbrev ilKind : Nat := 4

/-- The values as the model's array: `vs = cs.reverse`, as handles. -/
def valsOf (cs : List (BitVec 32)) : Array Handle := (cs.reverse.map (·.toNat)).toArray

/-- The ghost values of a call of `inst_lift`. -/
structure Args (V : Tables) where
  st : Store
  img : StoreImg
  vi : V.Img
  ws : List (BitVec 64)
  wbase : BitVec 64
  gen : BitVec 32
  lim : BitVec 64
  /-- the range cells from `top - 4k` upward -/
  cs : List (BitVec 32)
  /-- the old words at `S_ILIFT_TOP` and `S_ILIFT_K` -/
  o1 : BitVec 64
  o2 : BitVec 64

/-- The address of the range's first cell, `top - 4k`. -/
abbrev rangeAt (t : MachineData) : BitVec 64 := t.regs.rsi.toBitVec - t.regs.rdx.toBitVec * 4#64

variable [XHost]

/-- **The contract of `inst_lift`** with the makers' reservation `m` and inst_lift_go's reservation `dd`
(the code meets it at `dd + 16`). -/
def instLiftC (V : Tables) (m dd : Nat) : Contract (Args V) where
  pre x t := StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    LiftCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws ∗
    (X86WP.Heap.pointsToWords32 (rangeAt t) x.cs) ∗
    ((t.regs.r14.toBitVec + 472#64) ↦₆₄ x.o1) ∗ ((t.regs.r14.toBitVec + 480#64) ↦₆₄ x.o2)
  args x t := StoreImgOK x.st x.img ∧ V.ok x.st x.img x.vi ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
    x.cs.length = t.regs.rdx.toBitVec.toNat ∧ 4 * x.cs.length ≤ t.regs.rsi.toBitVec.toNat ∧
    (∀ c ∈ x.cs, (x.st.decodeE c.toNat).isSome) ∧
    x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StampsLe x.gen x.ws ∧
    48 + m ≤ x.lim.toNat ∧ 16 ≤ t.regs.rsp.toBitVec.toNat ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 32 + m ≤ dd + x.lim.toNat)
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg, ∃∗ vi' : V.Img, ∃∗ gen' : BitVec 32,
    ∃∗ ws' : List (BitVec 64), ∃∗ n1 : BitVec 64, ∃∗ n2 : BitVec 64,
    ⌜instLiftW memoAlways x.st t.regs.rdi.toBitVec.toNat (valsOf x.cs) t.regs.rcx.toBitVec.toNat =
        some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws' ∧
      ∀ k, k < 16 → k ≠ liftKind → k ≠ ilKind → LiveFrom k x.gen x.ws gen' ws'⌝ ∗
    (StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      LiftCells t.regs.r14.toBitVec x.lim gen' x.wbase ws' ∗
      (X86WP.Heap.pointsToWords32 (rangeAt t) x.cs) ∗
      ((t.regs.r14.toBitVec + 472#64) ↦₆₄ n1) ∗ ((t.regs.r14.toBitVec + 480#64) ↦₆₄ n2))
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    WrOK x.wbase (8 * aWords) ∧ RdOK (rangeAt t) (4 * x.cs.length) ∧
    WrOK (t.regs.r14.toBitVec + 472#64) 16

end ConLecheX86.Prove.F5.InstLift
