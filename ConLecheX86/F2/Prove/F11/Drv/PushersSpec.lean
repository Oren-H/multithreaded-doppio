import ConLecheX86.Prove.F11.Drv.PushersSpec
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.Prove.F11.Drv.CheckIndsCode
import ConLecheX86.Prove.F11.Drv.ConsRecsBareCode
import ConLecheX86.M4b.BlockTail
import ConLecheX86.M4b.BlockInstall
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv

/-! ## `ib_cons_recs_bare` -/

variable [XHost] (T : TierI)

def crbIC (nd : Nat) : Contract (IArgs T CrbA) :=
  ibC T { regs := CrbA.regs, res := fun _ _ _ => True,
          xcells := fun x => ROCells x.R ∗ x.b.cells, xacc := fun x => ROAcc x.R ∧ x.b.acc,
          view := fun x fe _ => (consBlockRecsBareTemp x.p 0 x.gs fe []).1, need := 48 + nd }
    (fun x fe => @bumpLGenN RState T.I (consBlockRecsBareTemp x.p 0 x.gs fe []).2.length)

/-! ## `ib_check_inds` -/

def withSortIC (nd : Nat) : Contract (IArgs T WsA) :=
  ibC T { regs := fun σ x t => x.toShA.regs σ t ∧ (t.regs.rsi.toBitVec.setWidth 32).toNat = x.s ∧
            (σ.store.decodeL x.s).isSome ∧ x.s < 2 ^ 32,
          res := fun _ _ _ => True,
          xcells := fun x => ROCells x.R ∗ x.b.cells, xacc := fun x => ROAcc x.R ∧ x.b.acc,
          out := fun x p1 s rt rt' => ∃∗ hdr : List (BitVec 64), ∃∗ hdr1 : List (BitVec 64),
            ⌜s.regs.rax.toBitVec = rt ∧ rt.toNat + 72 ≤ rt'.toNat ∧ InRO x.R x.pa hdr ∧ G2.ShapeHdr x.R x.b x.p hdr ∧
              hdr1.length = 9 ∧
              (∀ j, j ≠ 2 → j ≠ 3 → hdr1.getD j 0#64 = hdr.getD j 0#64) ∧ lo32 hdr1 2 = lo32 hdr 2 ∧
              (hi32 hdr1 2).toNat = p1.resSort ∧ hi32 hdr1 3 = hi32 hdr 3 ∧
              (lo32 hdr1 3).getLsbD 1 = p1.isProp ∧
              (∀ i, i ≠ 1 → (lo32 hdr1 3).getLsbD i = (lo32 hdr 3).getLsbD i)⌝ ∗
            ((rt ↦₆₄* hdr1) ∗ memRegion (rt + 72#64) (rt'.toNat - (rt.toNat + 72))),
          need := nd }
    (fun x _ => @BlockShape.withSortF2 RState T.I x.p x.s)

/-- **The contract of `ib_check_inds`**: M4b's `checkBlockInds mode fe p isRec` at `T.I`; the answer `(fe₁, p₁)`:
the view `fe₁` (the `k` formers pushed), `p₁` live at the return, `p₁`'s SHAPE at `rax`, made in the room by `ib_with_sort` (`withSortIC`'s
out, the rest any bytes: the descriptors, the capability lists). The new header is handed back READ-ONLY: `ib_caps_at` reads the SHAPE through read-only chunks only, and a writable header lent to it
cannot be regained past callees whose posts hold the view's own cells. `need`: the frame (four pushes, a local) and a
call's return cell, plus `nd` (the sorts' buffer is room-tested against the limit word, so the callees run above
it). -/
def ciIC (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) : Contract (IArgs T CiA) :=
  ibC T { regs := CiA.regs FA,
          res := fun v σ' _ => G2.ShapeLive σ'.store v.2 ∧ ∀ ms ∈ v.2.members, 3 * (v.2.nP + ms.nIdx) < 2 ^ 32,
          xcells := fun x => ROCells x.R ∗ x.b.cells, xacc := fun x => ROAcc x.R ∧ x.b.acc,
          out := fun x v s rt rt' => ∃∗ r1 : BitVec 64, ∃∗ r2 : BitVec 64, ∃∗ hdr : List (BitVec 64),
            ∃∗ hdr1 : List (BitVec 64),
            ⌜rt.toNat ≤ r1.toNat ∧ r1.toNat + 72 ≤ r2.toNat ∧ r2.toNat ≤ rt'.toNat ∧ s.regs.rax.toBitVec = r1 ∧
              InRO x.R x.pa hdr ∧ hdr.length = 9 ∧ hdr1.length = 9 ∧
              (∀ j, j ≠ 2 → j ≠ 3 → hdr1.getD j 0#64 = hdr.getD j 0#64) ∧ lo32 hdr1 2 = lo32 hdr 2 ∧
              (hi32 hdr1 2).toNat = v.2.resSort ∧ hi32 hdr1 3 = hi32 hdr 3 ∧
              (lo32 hdr1 3).getLsbD 1 = v.2.isProp ∧
              (∀ i, i ≠ 1 → (lo32 hdr1 3).getLsbD i = (lo32 hdr 3).getLsbD i)⌝ ∗
            (memRegion rt (r1.toNat - rt.toNat) ∗ (r1 ↦₆₄ᵣ* hdr1) ∗
              memRegion (r1 + 72#64) (rt'.toNat - (r1.toNat + 72))),
          view := fun _ _ v => v.1, need := 48 + nd }
    (fun x fe => @checkBlockIndsF2 RState T.I x.mode fe x.p x.isRec)

end ConLecheX86.F2.Prove.F11.Drv
