import ConLecheX86.F2.Prove.F11.Drv.CheckBlockCuts
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockFrz
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockFreeze
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockLoops
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockOvlT
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockDoneTail
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockLookup
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTabLive
import ConLecheX86.F2.Prove.F11.Drv.RoomTileRb247
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockCode
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockOvl
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersCode
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Model.Ind ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.CheckBlock
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.CheckBlock

open ConLecheX86.F2.Prove.F11.Drv.CheckBlockCode
open ConLecheX86.Prove.F11.Drv.CheckBlockCode (code)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F11.G0 (nameNodupC NArgs StackMem)
open ConLecheX86.Prove.F11.Drv.ReduceMembers (RMA RMOut rmSig)
open ConLecheX86.F2.Prove.F11.Drv.ReduceMembers (rmIC)

section Done

variable [XHost] (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
  (hI : I = indCtxK K I.checkConstantVal false)
  (hN : ∀ S B x, SepProp.NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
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

theorem fe5_grows (a : IArgs (tierE W K I hI hN) CbA) {p : BlockShape} {isRec : Bool} {q : BlockPass}
    {Q : List ProjTableH} {fe5 : EnvV} {s2 s3 s4 s5 : RState}
    (hp : @checkBlockPassOnceF2 RState I a.a.mode a.fe p isRec s2 = .ok (q, s3))
    (hl : @checkBlockTailF2 RState I a.a.mode a.a.block q Q s4 = .ok (fe5, s5)) :
    ∃ o, fe5 = { a.fe with ovl := o ++ a.fe.ovl } :=
  let ⟨o1, h1⟩ := ConLecheX86.F2.Model.Ind.pass_ovl_grows a.a.mode a.fe p isRec q s2 s3 hp
  let ⟨o2, h2⟩ := ConLecheX86.F2.Model.Ind.t168_tail_ovl_grows a.a.mode a.a.block q Q fe5 s4 s5 hl
  ⟨o2 ++ o1, EnvV.ovl_grows_trans h1 h2⟩

/-- **The overlay is popped back to the entry's count** (what `ovl_pop_to` is given the frame's word `n0`
for): the pass and the tail only push onto the view's overlay (`pass_ovl_grows`, `t168_tail_ovl_grows`), and
the entry's count is below `2 ^ 64` because the view's image holds at most `COVL` overlay entries
(`EnvRep.n_le`), so `n0` is that count on the nose. -/
theorem fe5_popOvlTo (a : IArgs (tierE W K I hI hN) CbA) {x : KImg (tierE W K I hI hN).V}
    (hrep : KRep (tierE W K I hI hN).V a.fe x a.σ) {p : BlockShape} {isRec : Bool} {q : BlockPass}
    {Q : List ProjTableH} {fe5 : EnvV} {s2 s3 s4 s5 : RState}
    (hp : @checkBlockPassOnceF2 RState I a.a.mode a.fe p isRec s2 = .ok (q, s3))
    (hl : @checkBlockTailF2 RState I a.a.mode a.a.block q Q s4 = .ok (fe5, s5)) :
    fe5.popOvlTo (n0 W K I hI hN a).toNat = a.fe := by
  obtain ⟨o1, h1⟩ := ConLecheX86.F2.Model.Ind.pass_ovl_grows a.a.mode a.fe p isRec q s2 s3 hp
  obtain ⟨o2, h2⟩ := ConLecheX86.F2.Model.Ind.t168_tail_ovl_grows a.a.mode a.a.block q Q fe5 s4 s5 hl
  have h3 := EnvV.ovl_grows_trans h1 h2
  have hlen : (n0 W K I hI hN a).toNat = a.fe.ovl.length := by
    have he := hrep.2.2.1
    have hle : a.fe.ovl.length ≤ ConLecheX86.Prove.Env.COVL := by
      rw [he.rep.ovl_len]; exact he.rep.n_le
    have hc : ConLecheX86.Prove.Env.COVL = 1048576 := rfl
    rw [hc] at hle
    simp only [n0, BitVec.toNat_ofNat]
    omega
  rw [hlen, h3]
  exact EnvV.popOvlTo_append2 a.fe o1 o2

end Done

end ConLecheX86.F2.Prove.F11.Drv.CheckBlock
