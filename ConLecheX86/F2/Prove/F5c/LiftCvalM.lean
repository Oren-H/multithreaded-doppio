import ConLecheX86.F2.Prove.F5c.LiftCval
import ConLecheX86.Prove.F5c.LiftCval
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.LinkF8.Ct
import ConLecheX86.F2.Compose.Outer
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.OvlPopTo
import ConLecheX86.F2.Prove.Env.PopLemmas
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F0.LayoutCapM
import ConLecheX86.F2.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F0.LayoutJoinM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F0.StateBlock
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F1.PvTele
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.HoistSpec
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5c.CalleesC
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F5c.CtAtC
import ConLecheX86.F2.Prove.F5c.LiftCty
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F5c.LiftFacts
import ConLecheX86.F2.Prove.F5c.LiftGap
import ConLecheX86.F2.Prove.F5c.LiftNV
import ConLecheX86.F2.Prove.F7.DefeqArms
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.G7eCode
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.GuardSig
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.IotaBCallees
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallF
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.LitOk
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.PropPwLsubSpec
import ConLecheX86.F2.Prove.F7.ReduceNatC
import ConLecheX86.F2.Prove.F7.ReduceProjC
import ConLecheX86.F2.Prove.F7.UnfoldDefC
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfCoreBase
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Prove.F7.WhnfCoreModel
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.CtGet
import ConLecheX86.F2.Prove.Kept.CtPut
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Kept.RulePutC
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.Lvl.EquivN
import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Lvl.Zww
import ConLecheX86.F2.Prove.Nat.Mul
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Prove.Nat.Sub
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.Store.BinLemmas
import ConLecheX86.F2.Prove.Store.BinRet
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenLemmas
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.Insert
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkLamCode
import ConLecheX86.F2.Prove.Store.MkPiCode
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Prove.Store.TabsZero
import ConLecheX86.F2.Prove.View.Laws.FreshEnvCells
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.StoreTables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.Hand.Prove.F1.PiKey
import ConLecheX86.Prove.F11.StreamRulesShape
import ConLecheX86.Prove.F9.PinCvOk
import ConLecheX86.Prove.Kept.LeqvPut
import ConLecheX86.Prove.Nat.And
import ConLecheX86.Prove.Nat.Cmp
import ConLecheX86.Prove.Nat.DivmodCuts
import ConLecheX86.Prove.Nat.DivmodSub
import ConLecheX86.Prove.Nat.DivmodStrip
import ConLecheX86.Prove.Nat.GcdLimbs
import ConLecheX86.Prove.Nat.Mul1Add
import ConLecheX86.Prove.Nat.Or
import ConLecheX86.Prove.Nat.PowLimbs
import ConLecheX86.Prove.Nat.Shl
import ConLecheX86.Prove.Nat.Shr
import ConLecheX86.Prove.Nat.Xor
import ConLecheX86.F2.Prove.Store.MkPiBehind
import ConLecheX86.F2.Prove.Store.MkPiTags
import ConLecheX86.F2.Prove.Store.MkPiNew
import ConLecheX86.F2.Prove.Store.MkPiTable

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F5c.CtAt
open ConLecheX86.F2.Prove.Kept.Fresh (NameOK)
open ConLecheX86.F2.Prove.View (WholeLaws wholeKView wT)
open ConLecheX86.F2.Prove.F5c.Lift.Facts
open ConLecheX86.F2.Prove.Kept (cvalRead)
open ConLecheX86.F2.Prove.F5c.Lift.Cty (keptW')
open ConLecheX86.Prove.F5c.Lift.Cval (defnVal_some)
open ConLecheX86.F2.Prove.F5c.Lift.Cval (keptOKW_putV)
open ConLecheX86.Prove.F5c.CtAt (defnVal)
open ConLecheX86.F2.Prove.F5c.Lift.Facts (keptMore_step)
open ConLecheX86.Prove.F5c.Lift.Facts (sigmaC sigmaC_meets namesDec_of_mem ext_res freshFor_shape cvPutS_live
  levels_decode viewE_of_decodeE constValAtFH_hit BvarOK.res XRel.congr PairRel.congr SideRel.congr)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)

namespace ConLecheX86.F2.Prove.F5c.Lift.CvalM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5c ConLecheX86.Prove.F5c.Lift

variable [XHost]

def withLitM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {α : Type}
    (c : Contract (KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) α)) :
    Contract (KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) α) :=
  { c with
    args := fun a t => c.args a t ∧ a.x.kept.lr.getLsbD 0 = a.σ.store.natRes ∧
      (a.x.kept.lr.getLsbD 1, a.x.kept.lr.getLsbD 2) = a.σ.store.strRes }

/-! ## The kept part's other invariants after a step, at the map -/

omit [XHost] in
theorem keptMore_stepM (M : LMap) {fe : EnvV} {kp kp' : ConLecheX86.F2.Prove.View.KeptW} {σ σ' : RState}
    (hk : ConLecheX86.F2.Prove.View.WholeM.KeptMore M fe kp σ) (hm : ∀ e, σ'.memos e = σ.memos e) (hx : σ.store.Ext σ'.store)
    (hwb : kp'.wb = kp.wb) (hlimb : kp'.lsp = kp.lsp ∧ kp'.bt = kp.bt ∧ kp'.bf = kp.bf)
    (hls : σ'.lsimp = σ.lsimp) (hrb : σ'.ruleBody = σ.ruleBody) (hmx : σ'.maxNatSize = σ.maxNatSize)
    (h89 : ∀ h v, ((σ'.constTy.get? h = some v ∧ v ≠ 1) ∨ σ'.constVal.get? h = some v) →
      ((σ.constTy.get? h = some v ∧ v ≠ 1) ∨ σ.constVal.get? h = some v) ∨ ConLecheX86.Prove.F7.LiveE σ'.store v)
    (hlr : kp'.lr = kp.lr)
    (hfl : σ'.store.decl = σ.store.decl ∧ σ'.store.natRes = σ.store.natRes ∧
      σ'.store.strRes = σ.store.strRes)
    (hR : ConLecheX86.Prove.View.RBase σ'.store fe) (hwf : σ.store.WF)
    (hmm : kp'.mem = kp.mem := by first | rfl | assumption)
    (hloc : σ'.loc = σ.loc := by first | rfl | assumption) (hhm : σ'.hm = σ.hm := by first | rfl | assumption)
    (hcx : ConLecheX86.F2.Prove.Kept.MemoTable.CtxSame σ σ' := by first | exact ⟨rfl, rfl, rfl⟩ | assumption) :
    ConLecheX86.F2.Prove.View.WholeM.KeptMore M fe kp' σ' :=
  ConLecheX86.F2.Prove.View.WholeM.keptMore_ofOld (ConLecheX86.F2.Model.Layout.C_LIMB / 8)
    (keptMore_step (kp := ConLecheX86.F2.Prove.View.WholeM.withLsp kp (ConLecheX86.F2.Model.Layout.C_LIMB / 8))
      (kp' := ConLecheX86.F2.Prove.View.WholeM.withLsp kp' (ConLecheX86.F2.Model.Layout.C_LIMB / 8))
      (ConLecheX86.F2.Prove.View.WholeM.keptMore_toOld hk) hm hx hwb ⟨rfl, hlimb.2.1, hlimb.2.2⟩ hls hrb hmx h89 hlr hfl hR hwf (hmm := hmm) hloc hhm hcx)
    (by rw [hlimb.1]; exact hk.limbLen)

/-! ## The memory at the map -/

/-- The frame: the knot's cells the native contract does not name. -/
def frameM (M : LMap) (S : BitVec 64) (hs : List (BitVec 32)) (kp : ConLecheX86.F2.Prove.View.KeptW) (e : Bool) : SepProp :=
  ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) hs ∗ Kept.XCells S kp.x ∗ Kept.PairCells S kp.p ∗ Kept.LGCells S kp.l ∗
    Kept.DCells S View.oRuleB View.oRuleM View.oRuleS kp.rule ∗
    Kept.DCells S View.oLeqvB View.oLeqvM View.oLeqvS kp.leqv ∗ TowerCell S e ∗
    ((S + 448#64) ↦₆₄ kp.irTop) ∗ ((S + 456#64) ↦₆₄ kp.irK) ∗ ((S + 464#64) ↦₃₂ kp.irOne) ∗
    ((S + 472#64) ↦₆₄ kp.ilTop) ∗ ((S + 480#64) ↦₆₄ kp.ilK) ∗
      ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) kp.lsp ∗ ConLecheX86.Prove.Nat.Node.BoolCells S kp.bt kp.bf ∗ kp.lbvI.cells S ∗
      T1MCells S kp.t1m ∗ T2MCells S kp.t2m ∗ ConLecheX86.F2.Prove.View.irTailW S kp

/-- **The knot's memory is the native's and the frame** (`S_LIT_RES`: the kept tables' `LitCell S x.kept.lr`). -/
theorem mem_eqM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (P : Store → StoreImg2 → StoreTImg → Prop) (S B r lim lo : BitVec 64) (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (φ : Nat)
    (e : Bool) (st : Store) (fe : EnvV) (k n us : Handle) :
    (KCells (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) S B x ∗ KnotWords S lim φ e ∗ emp ∗ memRegion lo (r.toNat - lo.toNat)) =
      (CtMem (⟨st, x.img, x.tv, fe, x.env, φ, x.kept.lr, x.kept.walk, x.kept.wb, x.kept.gen, lim, lo, k, n, us⟩ :
          CtArgs (ConLecheX86.F2.Prove.F5c.Lift.NV.tv P)) B S r x.img x.tv φ x.kept.gen x.kept.walk ∗
        frameM M S x.hs x.kept e) := by
  simp only [ConLecheX86.F2.Prove.F7.KCells, KnotWords, CtMem, StackCells, WalkCells, frameM, emp_sepConj]
  show ((StoreCells2 B S x.img ∗ wT.cells S x.tv ∗ Env.EnvCells S x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
        (Kept.XCells S x.kept.x ∗ Kept.PairCells S x.kept.p ∗ Kept.LGCells S x.kept.l ∗ ((S + 704#64) ↦₆₄ x.kept.lr) ∗
          Kept.DCells S View.oRuleB View.oRuleM View.oRuleS x.kept.rule ∗
          Kept.DCells S View.oLeqvB View.oLeqvM View.oLeqvS x.kept.leqv ∗
          ((S + 928#64) ↦₆₄ x.kept.wb) ∗ ((S + 532#64) ↦₃₂ x.kept.gen) ∗ (x.kept.wb ↦₆₄* x.kept.walk) ∗
          ((S + 448#64) ↦₆₄ x.kept.irTop) ∗ ((S + 456#64) ↦₆₄ x.kept.irK) ∗ ((S + 464#64) ↦₃₂ x.kept.irOne) ∗
          ((S + 472#64) ↦₆₄ x.kept.ilTop) ∗ ((S + 480#64) ↦₆₄ x.kept.ilK) ∗
      ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) x.kept.lsp ∗ ConLecheX86.Prove.Nat.Node.BoolCells S x.kept.bt x.kept.bf ∗ x.kept.lbvI.cells S ∗
      T1MCells S x.kept.t1m ∗ T2MCells S x.kept.t2m ∗ ConLecheX86.F2.Prove.View.irTailW S x.kept)) ∗
      (LimitCell S lim ∗ ((S + 64#64) ↦₆₄ BitVec.ofNat 64 φ) ∗ TowerCell S e) ∗
        memRegion lo (r.toNat - lo.toNat)) =
    (StoreCells2 B S x.img ∗ wT.cells S x.tv ∗ Env.EnvCells S x.env ∗ ((S + 64#64) ↦₆₄ BitVec.ofNat 64 φ) ∗
        ((S + 704#64) ↦₆₄ x.kept.lr) ∗ LimitCell S lim ∗
        (((S + 532#64) ↦₃₂ x.kept.gen) ∗ ((S + 928#64) ↦₆₄ x.kept.wb) ∗ (x.kept.wb ↦₆₄* x.kept.walk)) ∗
        memRegion lo (r.toNat - lo.toNat)) ∗
      (ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ Kept.XCells S x.kept.x ∗ Kept.PairCells S x.kept.p ∗ Kept.LGCells S x.kept.l ∗
        Kept.DCells S View.oRuleB View.oRuleM View.oRuleS x.kept.rule ∗
        Kept.DCells S View.oLeqvB View.oLeqvM View.oLeqvS x.kept.leqv ∗ TowerCell S e ∗
        ((S + 448#64) ↦₆₄ x.kept.irTop) ∗ ((S + 456#64) ↦₆₄ x.kept.irK) ∗ ((S + 464#64) ↦₃₂ x.kept.irOne) ∗
          ((S + 472#64) ↦₆₄ x.kept.ilTop) ∗ ((S + 480#64) ↦₆₄ x.kept.ilK) ∗
      ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) x.kept.lsp ∗ ConLecheX86.Prove.Nat.Node.BoolCells S x.kept.bt x.kept.bf ∗ x.kept.lbvI.cells S ∗
      T1MCells S x.kept.t1m ∗ T2MCells S x.kept.t2m ∗ ConLecheX86.F2.Prove.View.irTailW S x.kept)
  ac_rfl

/-- The knot image after a call. -/
def ximgM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (img' : StoreImg2) (vi' : StoreTImg) (gen' : BitVec 32)
    (ws' : List (BitVec 64)) : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) :=
  ⟨img', vi', x.env, keptW' x.kept gen' ws', x.hs⟩

theorem meets_of_withLitM {M : LMap} {L2 : Lim2} {L : WholeLaws L2} {α : Type}
    {c : Contract (KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) α)} {d : Nat} {entry : Int64}
    (hlit : ∀ (a : KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) α) (m : MachineData), c.args a m →
      a.x.kept.lr.getLsbD 0 = a.σ.store.natRes ∧ (a.x.kept.lr.getLsbD 1, a.x.kept.lr.getLsbD 2) = a.σ.store.strRes)
    (h : (withLitM M L c).Meets d entry) : c.Meets d entry :=
  fun x R ra t hcall hargs hacc hstk =>
    h x R ra t hcall ⟨hargs, (hlit x t.noMem hargs).1, (hlit x t.noMem hargs).2⟩ hacc hstk

end ConLecheX86.F2.Prove.F5c.Lift.CvalM
