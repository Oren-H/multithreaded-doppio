import ConLecheX86.Prove.F11.Drv.CheckBlockCuts
import ConLecheX86.Prove.F11.Drv.ReduceMembersSpec
import ConLecheX86.M4b.BlockTail
import ConLecheX86.M4b.Ovl
import ConLecheX86.Prove.F11.Drv.CheckBlockOvl
import ConLecheX86.Compose.Bridge.Ovl
import ConLecheX86.Prove.F11.Tbl.BtTabLive
import ConLecheX86.Prove.F11.RoomTile

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Drv.CheckBlock

open ConLecheX86.Prove.F11.Drv.CheckBlockCode
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F11.G0 (nameNodupC NArgs StackMem)
open ConLecheX86.Prove.F11.Drv.ReduceMembers (RMA RMOut rmIC rmSig)

section Done

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
  (hI : I = indCtxK K I.checkConstantVal false)
  (hN : ∀ S B x, SepProp.NoRO (KCells (KView.withEnv W) S B x))
  (QV : TablesView) (BK : BlockRel) (FA : FlagsView) (PS : PassShapeB) (nd : Nat)

/-- The transfer of the pass's SHAPE fact `PS` to the reduced SHAPE that `ib_reduce_members` wrote (the
hypothesis of the stated theorem, word for word). -/
def PSTransfer : Prop :=
  ∀ (st st' : Store) (R R1 : RO) (b : Blk) (block : List CInfoH) (pa rt : BitVec 64) (p : BlockShape)
    (hdr mw hdr' mw' : List (BitVec 64)) (v : List MemberShape),
    PS st R b block pa p → InRO R pa hdr → InRO R (G2.shMembers hdr) mw →
    hdr.length = 9 → mw.length = 5 * p.k → (∀ a x y, InRO R a x → InRO R a y → x.length = y.length → x = y) →
    st.Ext st' →
    hdr'.length = 9 → hdr'.getD 6 0#64 = rt + 72#64 → (∀ j, j ≠ 6 → hdr'.getD j 0#64 = hdr.getD j 0#64) →
    mw'.length = 5 * p.k → (∀ j, j % 5 ≠ 0 → mw'.getD j 0#64 = mw.getD j 0#64) →
    (∀ i, i < p.k → lo32 mw' (5 * i) = lo32 mw (5 * i) ∧ (hi32 mw' (5 * i)).toNat = (v.getD i default).cvT.type) →
    v.length = p.members.length →
    (∀ i (h : i < p.members.length),
      v[i]? = some { p.members[i] with cvT := { p.members[i].cvT with type := (v.getD i default).cvT.type } }) →
    (∀ ms ∈ v, LiveE st' ms.cvT.type) →
    PS st' (R1 ++ (rt, hdr') :: (rt + 72#64, mw') :: R) b block rt { p with members := v }

end Done

end ConLecheX86.Prove.F11.Drv.CheckBlock
