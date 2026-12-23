import ConLecheX86.Prove.F11.G2.Forms
import ConLecheX86.Prove.F11.LeafForm
import ConLecheX86.Prove.F11.FamForm
import ConLecheX86Text.F11Drv1
import ConLecheX86.M4b.BlockTail
import ConLecheX86.M4b.Positivity

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Drv.ReduceMembers

/-! ## The five pins -/

/-! ## The callees' forms -/

section Callees

variable [XHost] (T : TierI)

/-- The ghost of `ib_pi_result(edi e)`. -/
structure PiA where
  e : Handle

end Callees

/-! ## The contract of `ib_reduce_members` -/

/-- The ghost of `ib_reduce_members(rdi p0)`: the mode, the chunks the SHAPE lies in, BLOCK, the SHAPE's address,
the block, the SHAPE's header words and its MS array's words. -/
structure RMA where
  mode : ConLeche.CheckMode
  R : RO
  b : Blk
  pa : BitVec 64
  p : BlockShape
  hdr : List (BitVec 64)
  mw : List (BitVec 64)

def RMA.regs (σ : RState) (x : RMA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.pa ∧ InRO x.R x.pa x.hdr ∧ G2.ShapeHdr x.R x.b x.p x.hdr ∧
    InRO x.R (G2.shMembers x.hdr) x.mw ∧ x.mw.length = 5 * x.p.k ∧ G2.ShapeLive σ.store x.p ∧
    x.b.top ≤ x.b.bw.length

def RMOut (x : RMA) (v : List MemberShape) (s : MachineData) (rt rt' : BitVec 64) : SepProp :=
  ∃∗ hdr' : List (BitVec 64), ∃∗ mw' : List (BitVec 64),
    ⌜s.regs.rax.toBitVec = rt ∧ rt.toNat + 72 + 40 * x.p.k ≤ rt'.toNat ∧
      hdr'.length = 9 ∧ hdr'.getD 6 0#64 = rt + 72#64 ∧ (∀ j, j ≠ 6 → hdr'.getD j 0#64 = x.hdr.getD j 0#64) ∧
      mw'.length = 5 * x.p.k ∧ (∀ j, j % 5 ≠ 0 → mw'.getD j 0#64 = x.mw.getD j 0#64) ∧
      ∀ i, i < x.p.k → lo32 mw' (5 * i) = lo32 x.mw (5 * i) ∧
        (hi32 mw' (5 * i)).toNat = (v.getD i default).cvT.type⌝ ∗
    ((rt ↦₆₄* hdr') ∗ ((rt + 72#64) ↦₆₄* mw') ∗
      memRegion (rt + BitVec.ofNat 64 (72 + 40 * x.p.k)) (rt'.toNat - (rt.toNat + 72 + 40 * x.p.k)))

variable [XHost] (T : TierI)

/-- The signature: `need` = the frame (four pushes, 24 bytes of locals) and a call's return cell, plus `nd`, which
bounds every callee's own `need`. The answer's former types are live. -/
def rmSig (nd : Nat) : ISig RMA (List MemberShape) where
  regs := RMA.regs
  res v σ' _ := ∀ ms ∈ v, LiveE σ'.store ms.cvT.type
  xcells x := ROCells x.R ∗ x.b.cells
  xacc x := ROAcc x.R ∧ x.b.acc
  out := RMOut
  need := 64 + nd

/-- **The contract of `ib_reduce_members`**: M4b's `reduceMembers mode fe p0.nP p0.members` at `T.I`, its answer
in the new records (`RMOut`), the argument records untouched; or a give-up. -/
def rmIC (nd : Nat) : Contract (IArgs T RMA) :=
  ibC T (rmSig nd) (fun x fe => @reduceMembers RState T.I x.mode fe x.p.nP x.p.members)

end ConLecheX86.Prove.F11.Drv.ReduceMembers
