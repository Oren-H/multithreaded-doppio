import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.DepthC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.DepthGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.DepthGo

open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost]

/-- **The contract of `ib_depth_go`** for the handles below `n`. -/
def depthGoC (n : Nat) : Contract WalkArgs where
  pre x t := (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.mws ∗
    memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
  args x t := x.st.WF2 ∧ ArenaOK2 x.st x.ws ∧ t.regs.rdi.toBitVec.toNat < n ∧ t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
    (x.st.viewE? t.regs.rdi.toBitVec.toNat).isSome ∧ WalkOK (ConLecheX86.Prove.F11.DepthGo.DepthSlot x.st) ConLecheX86.Prove.F11.DepthGo.depthKind x
  post x t _ := ∃∗ mws' : List (BitVec 64),
    ⌜WalkAfter (ConLecheX86.Prove.F11.DepthGo.DepthSlot x.st) ConLecheX86.Prove.F11.DepthGo.depthKind x mws'⌝ ∗
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase mws' ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))
  res x t s := s.regs.rax.toBitVec.toNat = depthP x.st t.regs.rdi.toBitVec.toNat
  ends _ t a s := GiveUpAt t a s
  acc x t := WalkAcc x t

/-- The arguments of a walk that starts a generation (`ib_depth`, `ib_walk_fuel`): the handle, the walk area, the
stamps at most the generation, the guard's slack, `slack` bytes of frames below `rsp` above `lo`. -/
def TopArgs (slack : Nat) (x : WalkArgs) (t : MachineData) : Prop :=
  x.st.WF2 ∧ ArenaOK2 x.st x.ws ∧ t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
    (x.st.viewE? t.regs.rdi.toBitVec.toNat).isSome ∧ x.mws.length = aWords ∧ StampsLe x.gen x.mws ∧
    x.lo.toNat + 48 ≤ x.lim.toNat ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧
    x.lo.toNat + slack ≤ t.regs.rsp.toBitVec.toNat

/-- What a walk that starts a generation leaves: a new generation `gen'`, the walk words `mws'` with stamps at most
`gen'`, every other kind's live slots kept. -/
def TopPost (x : WalkArgs) (t : MachineData) : SepProp :=
  ∃∗ gen' : BitVec 32, ∃∗ mws' : List (BitVec 64),
    ⌜mws'.length = aWords ∧ StampsLe gen' mws' ∧
      ∀ j, j < 16 → j ≠ ConLecheX86.Prove.F11.DepthGo.depthKind → LiveFrom j x.gen x.mws gen' mws'⌝ ∗
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ WalkCells t.regs.r14.toBitVec x.lim gen' x.wbase mws' ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))

/-- **The contract of `ib_depth`**: `rax` = the memo-free depth of `rdi`'s node. -/
def depthC : Contract WalkArgs where
  pre x t := (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.mws ∗
    memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
  args x t := TopArgs 16 x t
  post x t _ := TopPost x t
  res x t s := s.regs.rax.toBitVec.toNat = depthP x.st t.regs.rdi.toBitVec.toNat
  ends _ t a s := GiveUpAt t a s
  acc x t := WalkAcc x t

/-- **The contract of `ib_walk_fuel`**: `rax` = the memo-free depth of `rdi`'s node + `fuelSlack` (1024), M4b's
`whnfWalkFuel` by `whnfWalkFuel_run`. -/
def walkFuelC : Contract WalkArgs where
  pre x t := (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.mws ∗
    memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
  args x t := TopArgs 32 x t
  post x t _ := TopPost x t
  res x t s := s.regs.rax.toBitVec.toNat = depthP x.st t.regs.rdi.toBitVec.toNat + ConLecheX86.Model.Ind.fuelSlack
  ends _ t a s := GiveUpAt t a s
  acc x t := WalkAcc x t

end ConLecheX86.F2.Prove.F11.DepthGo
