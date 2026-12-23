import ConLecheX86.F2.Prove.F11.Drv.PassMonoPL
import ConLecheX86.Prove.F11.ExtKeep.NestLiveC
import ConLecheX86.Prove.F11.ExtKeep.PosWalk
import ConLecheX86.Prove.F11.NestN.NctxForms
import ConLecheX86.Prove.F11.ExtKeep.NestAnchRead
import ConLecheX86.F2.Prove.F11.ExtKeep.NestLiveClosed
import ConLecheX86.F2.Prove.F11.ExtKeep.NestLivePos
import ConLecheX86.F2.Prove.F11.ExtKeep.NestAnch
import ConLecheX86.F2.Pilot.NatAdd
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.IndInstPremises
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.PassSpecE
import ConLecheX86.F2.Prove.F11.Drv.PushersSpec
import ConLecheX86.F2.Prove.F11.EnvKeepRead
import ConLecheX86.F2.Prove.F11.ExtKeep.Base
import ConLecheX86.F2.Prove.F11.ExtKeep.EnvDecOK
import ConLecheX86.F2.Prove.F11.ExtKeep.Tier
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.Keeps158
import ConLecheX86.F2.Prove.F11.NestN.NctxForms
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.TierXW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.LpsEq
import ConLecheX86.F2.Prove.F9.LpsHas
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.PutView
import ConLecheX86.F2.Prove.Kept.XGet
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Copy2

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv

open ConLecheX86.Prove.F11.ExtKeep ConLecheX86.Prove.F11.ExtKeep.NestAnch
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep

variable [X86WP.XHost]

/-- **The environment's decodes** at a knot representation, under the law `EnvDecOK`. -/
theorem pass_envDec {T : TierI} (hL : PassLaws T) {fe : EnvV} {x : KImg T.V} {σ : RState}
    (h : KRep T.V fe x σ) : OvlDec σ.store fe ∧ EnvDec σ.store fe :=
  hL.2 fe σ.store x.img x.env h.2.2.1

/-- **`posTail` leaves its table live** at a well-formed exit, under the tier's laws: from the entry's knot
representation (the decodes, `StOK`), the NCTX's level list and the SHAPE's constructors' names. -/
theorem pass_posTail_live (T : TierI) (hL : PassLaws T) {mode : ConLeche.CheckMode} {fe : EnvV}
    {ctx : NestCtx} {holes : List Handle} {p : BlockShape} {σ σ' : RState}
    {v : List (List (List NestFieldKind × Handle)) × NestState} {x : KImg T.V}
    (hm : @ConLecheX86.F2.Prove.F11.NestN.Nctx.posTail RState T.I mode fe ctx holes p σ = .ok (v, σ'))
    (hK : KRep T.V fe x σ) (hwf' : σ'.store.WF) (hls : Leaf.LiveLs σ.store ctx.lvls)
    (hcs : ∀ cs ∈ p.memberCtors, ∀ c ∈ cs, Leaf.LiveNm σ.store c.1.name) :
    ∀ e ∈ v.2.ctorNfs.toList, Dgen.NfLive σ'.store e :=
  TblAnch.nfLive hwf' (ConLecheX86.F2.Prove.F11.ExtKeep.NestLiveC.ht_posTail T (ConLecheX86.F2.Prove.F11.ExtKeep.NestLiveC.rfLive T) (ConLecheX86.F2.Prove.F11.ExtKeep.NestLiveC.gcLive T) hL.1 mode fe ctx holes p
    σ v σ' hm (StOK.of_WF hK.1.wf)
    ⟨(pass_envDec hL hK).1, (pass_envDec hL hK).2, AnchLs.of_decodeLs hls, hcs⟩)

/-- **`nestSeeds` keeps its table live** at a well-formed exit, under the tier's laws: from the entry's knot
representation, the seeds' keys live (`KeyLive`: their level lists' lengths) and the entry table live. -/
theorem pass_nestSeeds_live (T : TierI) (hL : PassLaws T) {mode : ConLeche.CheckMode} {fe : EnvV}
    {ctx : NestCtx} {seeds : List (NestKey × Nat)} {ns ns' : NestState} {σ σ' : RState} {x : KImg T.V}
    (hm : @nestSeedsF2 RState T.I mode fe ctx seeds ns σ = .ok (ns', σ'))
    (hK : KRep T.V fe x σ) (hwf' : σ'.store.WF) (hkl : ∀ sd ∈ seeds, NestN.KeyLive σ.store sd.1)
    (hns : ∀ e ∈ ns.ctorNfs.toList, Dgen.NfLive σ.store e) :
    ∀ e ∈ ns'.ctorNfs.toList, Dgen.NfLive σ'.store e :=
  TblAnch.nfLive hwf' (ConLecheX86.F2.Prove.F11.ExtKeep.NestAnch.ht_nestSeeds T (ConLecheX86.F2.Prove.F11.ExtKeep.NestLiveC.rfLive T) hL.1 mode fe ctx (ConLecheX86.F2.Prove.F11.ExtKeep.NestLiveC.gcLive T) seeds ns σ ns'
    σ' hm (StOK.of_WF hK.1.wf)
    ⟨(pass_envDec hL hK).1, (pass_envDec hL hK).2, fun sd hsd => AnchLs.of_lsLen (hkl sd hsd).2.1,
      TblAnch.of_nfLive hns⟩)

end ConLecheX86.F2.Prove.F11.Drv
