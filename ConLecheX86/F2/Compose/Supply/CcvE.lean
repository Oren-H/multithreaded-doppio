import ConLecheX86.F2.Prove.F11.CcvBridgeE
import ConLecheX86.F2.Prove.F11.StreamRecsEC
import ConLecheX86.F2.Compose.Supply.PartCcvFacts
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.F2.Compose.TierNoRO
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.M4a.IfaceWholeFacts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersCode
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.EFormWeaken
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.F9.ArmsCode2
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.ArmsRead
import ConLecheX86.F2.Prove.F9.CcvTier
import ConLecheX86.F2.Prove.F9.CheckConstantVal
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.PutView
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Prove.Store.TabsZero
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.Hand.F2.Compose.TierF11R
import ConLecheX86.Hand.F2.Prove.F9.CcvTierR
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
import ConLecheX86.Compose.Placed3.Base

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F9.Arms (CcvI ccvNeed)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.CcvE
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Supply

variable [XHost]

/-- The walk the `CcvFacts` producer fixes. -/
abbrev theHlb : Store → Handle → Bool :=
  fun st h => (looseBVarInS st (2 ^ 32 - 1) h 0).getD true

end ConLecheX86.F2.Compose.Supply.CcvE
