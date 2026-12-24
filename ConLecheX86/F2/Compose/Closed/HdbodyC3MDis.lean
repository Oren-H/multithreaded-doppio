import ConLecheX86.F2.Prove.F7.DefeqStated
import ConLecheX86.F2.Compose.Bridge.KnotArmsM
import ConLecheX86.Compose.Placed3.Base
import ConLecheX86.F2.Prove.View.HView
import ConLecheX86.F2.Compose.FieldsF7
import ConLecheX86.F2.Compose.Bridge.LitKnotM
import ConLecheX86.F2.Compose.Bridge.PinLaws
import ConLecheX86.F2.Compose.Bridge.LvlEquivK
import ConLecheX86.F2.Compose.BridgeF7
import ConLecheX86.F2.Prove.F7.Spine
import ConLecheX86.F2.Prove.F7.StepHead2E
import ConLecheX86.F2.Prove.F7.StepHead2D
import ConLecheX86.F2.Prove.F7.StepHead2F
import ConLecheX86.Hand.Prove.F7.LazyInHead
import ConLecheX86.Hand.Prove.F7.LazyInHeadB
import ConLecheX86.Hand.Prove.F7.LazyFindA
import ConLecheX86.Hand.Prove.F7.LazyFindB
import ConLecheX86.Hand.Prove.F7.LazyInDisp
import ConLecheX86.Hand.Prove.F7.LazyInUnf
import ConLecheX86.Hand.Prove.F7.LazyInQuick
import ConLecheX86.Hand.Prove.F7.LazyLim
import ConLecheX86.Hand.Prove.F7.LazySame
import ConLecheX86.Hand.Prove.F7.LazyFold
import ConLecheX86.Hand.Prove.F7.LazyCalls
import ConLecheX86.F2.Prove.F7.RnViewM
import ConLecheX86.F2.Prove.F7.ProjPairMeets2
import ConLecheX86.F2.Prove.F7.PairMeets2
import ConLecheX86.F2.Prove.F7.UnfoldDefBase
import ConLecheX86.F2.Prove.F5.MkAppNKUnfold
import ConLecheX86.F2.Prove.F7.ReduceNat
import ConLecheX86.F2.Prove.F7.ReduceNatALit55
import ConLecheX86.F2.Prove.F7.ReduceNatBLit
import ConLecheX86.F2.Prove.F7.G7aEtaSpec
import ConLecheX86.F2.Prove.Lvl.LeqFn
import ConLecheX86.F2.Prove.Lvl.LeqTop
import ConLecheX86.F2.Prove.Lvl.LeqRest1A
import ConLecheX86.F2.Prove.Lvl.LeqRest1B
import ConLecheX86.F2.Prove.Lvl.LeqRest2
import ConLecheX86.F2.Prove.Lvl.LeqImax2
import ConLecheX86.F2.Prove.Lvl.LeqImax3
import ConLecheX86.F2.Prove.Lvl.Split
import ConLecheX86.F2.Prove.Lvl.FlatMeets
import ConLecheX86.F2.Prove.Lvl.Nf.Top
import ConLecheX86.Check.Final
import ConLecheX86.Prove.F11.OutAll
import ConLecheX86.Prove.F11.RappsCode
import ConLecheX86.Prove.F11.RecK
import ConLecheX86.Prove.F11.RuleBinds
import ConLecheX86.Prove.F11.StreamKCheckCode
import ConLecheX86.Prove.F11.StreamRecsCheckCode
import ConLecheX86.Prove.F11.StreamRulesCheckCode
import ConLecheX86.Prove.F11.StreamRulesShapeCode
import ConLecheX86.Prove.F11.Tbl.Code
import Kraken.X64.Parser
import X86WP.Core
import AsmRead
import ConLecheX86.Prove.F5.InstList
import ConLecheX86.Prove.F5.MkAppNC
import ConLecheX86.Prove.F7.Binders
import ConLecheX86.F2.Prove.F11.RappsCode
import ConLecheX86.F2.Prove.F11.RfvCode
import ConLecheX86.F2.Prove.F11.StreamClosedCode
import ConLecheX86.F2.Prove.F11.StreamRecTyCode
import ConLecheX86.F2.Prove.F5.HasLooseBVarCode2
import ConLecheX86.F2.Prove.F5.InstLiftCode
import ConLecheX86.F2.Prove.F5.Wscoped2Code
import ConLecheX86.F2.Prove.F5c.CtyCode
import ConLecheX86.F2.Prove.F5c.CvalCode
import ConLecheX86.F2.Prove.F5c.ILPCode
import ConLecheX86.F2.Prove.F7.G7aCode
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Prove.F9.PinsC.QRepStep
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkLListC2

open Kraken.X64

open X86WP X86WP.Mech X86WP.Heap SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Closed.HdbodyC3MDis

/-- **The map's knot view holds `Nat`'s name in slot 3**, with no hypothesis. -/
theorem natNameSlot_KV [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ConLecheX86.F2.Prove.F7.DefeqC.NatNameSlot (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) :=
  fun _fe _st _hs (h : ConLecheX86.Prove.View.HOKW _fe _st _hs) => ⟨h.bi.1, (h.wk .natName).2⟩

end ConLecheX86.F2.Compose.Closed.HdbodyC3MDis
