import ConLecheX86.Prove.F11.NestCycleN
import ConLecheX86.Prove.F11.NestC
import ConLecheX86.Prove.F11.LeafForm
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F11.Nest.PosFileCode
import ConLecheX86.Prove.F11.TierKeepW
import ConLecheX86.Prove.F11.Nest.FrameForms
import ConLecheX86.Prove.F11.Nest.NestLemmas
import ConLecheX86.Prove.F11.Leaf.FieldSorts
import ConLecheX86.Prove.F11.Leaf.CloseTele
import ConLecheX86.Prove.F11.WalkArena
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.Prove.F11.InstPisWithModel
import ConLecheX86.Prove.F11.RfvPolicy
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.Prove.F0.Exits
import X86WP.Loop.Tactic
import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F11.NestState.CtorNfC
import ConLecheX86.Prove.F11.FamForm
import ConLecheX86.Prove.F11.KCallees
import ConLecheX86.Prove.F11.G2.Forms
import ConLecheX86.Prove.F5.SpineC
import ConLecheX86.Prove.F11.G4T.CtorAt
import X86WP.Heap.LendContract
import ConLecheX86.Prove.F11.Nest.CtorsMin
import ConLecheX86.Prove.F11.Nest.CtorsResLemmas
import ConLecheX86.Compose.Bridge.KeptLbv
import ConLecheX86.Prove.F11.Nest.CtorsResModel
import ConLecheX86.Prove.F11.Nest.GetAppArgsOk
import ConLecheX86.Prove.F11.KCallO
import ConLecheX86.Prove.F7.KArm
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Heap.Words
import X86WP.Heap.Extra
import ConLecheX86.Prove.F11.RoomRegainRO
import X86WP.Rules.AddrArith
import ConLecheX86.Prove.F11.Nest.ContKey
import ConLecheX86.Prove.F11.Nest.PosCuts
import ConLecheX86.Prove.F11.Nest.PosHocc80
import ConLecheX86.Prove.F11.Nest.PosHlen
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.F11.MentionsGo
import ConLecheX86.Prove.F7.ProjLit
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.Prove.F11.G4.P1Lists
import ConLecheX86.Prove.F11.DreadRead
import ConLecheX86.Prove.F11.Nest.SpineLink146
import ConLecheX86.Prove.Lib.ConstLsLen
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F11.Leaf.CtorResidModel
import AsmRead
import X86WP.Heap.Narrow
import ConLecheX86.Prove.Walk.LiftModel
import ConLecheX86.Prove.F11.Nest.PosEntry80
import ConLecheX86.Prove.F11.Nest.ContNewDefs
import ConLecheX86.Prove.F11.NestState.Freeze
import ConLecheX86.Prove.F11.RoomTile
import ConLecheX86.Prove.F11.NestN.NctxRoom
import X86WP.Heap.Store
import ConLecheX86.Prove.F11.Nest.ContNewFrameR
import ConLecheX86.Prove.F11.Nest.GrowGroupLemmas
import ConLecheX86.Prove.F11.Nest.ContNewRet
import ConLecheX86.Prove.F11.Nest.Contracts2
import ConLecheX86.Prove.F11.TierLend
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.Nest.Freeze
import ConLecheX86.Prove.F11.NestN.RootFlat
import ConLecheX86.Prove.F11.Nest.ROForms
import ConLecheX86.Prove.F11.NestN.Root
import ConLecheX86.Prove.F11.Nest.FrameFrl80
import ConLecheX86.Prove.F11.Nest.Contracts
import ConLecheX86.Prove.F11.G4T.MajorOfModel
import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F11.NestN.Forms
import ConLecheX86.Prove.F10.B3Canon
import ConLecheX86.Prove.Env.Lit
import ConLecheX86.Prove.F11.NestOccGo
import ConLecheX86.Prove.F11.Cells233
import ConLecheX86.Prove.F11.G4Callees
import X86WP.Heap.Window
import ConLecheX86.Prove.F11.Nest.LendDrop
import ConLecheX86.Prove.Store.GenMk
import ConLecheX86.Prove.F7.Whnf
import ConLecheX86.M4b.Proof.Facts.ExprOps
import ConLecheX86.Prove.F11.StreamClosed
import ConLecheX86.Prove.F5.HasLooseBVarModel
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.Prove.F11.Nest.LendImg
import ConLecheX86.Prove.F11.NestState.RoomOut
import ConLecheX86.Prove.F11.Nest.GroupCtors

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Nest.CycleAll

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest
open ConLecheX86.Compose.Bridge.Kept (KeptKRel KeptLbv)

variable [XHost] (T : TierI)

/-- The seven entries: reservation 0, each function's own label. -/
def nestAt : CycleAt where
  dP := 0
  dC := 0
  dK := 0
  dN := 0
  dF := 0
  dS := 0
  dD := 0
  eP := Kraken.Labels.label! "ib_nest_pos"
  eC := Kraken.Labels.label! "ib_nest_cont"
  eK := Kraken.Labels.label! "ib_nest_cont_key"
  eN := Kraken.Labels.label! "ib_nest_cont_new"
  eF := Kraken.Labels.label! "ib_nest_frame"
  eS := Kraken.Labels.label! "ib_nest_ctors"
  eD := Kraken.Labels.label! "ib_nest_fields"

/-- The needs: pos, fields, ctors and cont at `nd`; frame at `nF`; cont_new at `nN`; cont_key at `nK`. -/
def nestNd (nd nF nN nK : Nat) : CycleNd := ⟨nd, nd, nd, nF, nN, nK, nd⟩

section FrameRegions

open Kraken.X64.Parser
open X86WP.Loop
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store

end FrameRegions

end ConLecheX86.Prove.F11.Nest.CycleAll
