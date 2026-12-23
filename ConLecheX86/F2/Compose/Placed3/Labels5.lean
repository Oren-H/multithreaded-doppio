import ConLecheX86Text.Version14
import ConLecheX86.Check.Final
import ConLecheX86Text.Checker5
import ConLecheX86Text.F11G4_1
import ConLecheX86.Prove.F11.Leaf.CloseTeleCode
import AsmRead
import ConLecheX86.Prove.F11.Leaf.FieldSortsCode
import ConLecheX86.Prove.F11.Leaf.StructDomsCode
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.Prove.F11.Nest.Code.IbNestFrameSorts
import ConLecheX86.Prove.F11.Nest.Code.IbNestGroup
import ConLecheX86.Prove.F11.Nest.Code.IbNestHoles
import ConLecheX86Text.F11Nest2
import ConLecheX86.Prove.F11.Nest.ROForms
import ConLecheX86.Prove.F11.Nest.PosFileCode
import ConLecheX86.Prove.F11.Nest.Contracts
import ConLecheX86.Prove.F11.Nest.Contracts2
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F11.KCallees
import ConLecheX86.Prove.F11.G4T.MajorOfModel
import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KArm
import X86WP.Loop.Tactic
import ConLecheX86.Prove.F11.Nest.ContKey
import ConLecheX86.Prove.F11.Nest.ContNewDefs
import ConLecheX86.Prove.F11.Nest.FrameSorts
import ConLecheX86.Prove.F11.NestN.PosCode
import ConLecheX86.Prove.F11.NestN.UniformCode
import ConLecheX86.Prove.F11.NestState.AcceptBase
import ConLecheX86.Prove.F11.NestState.Code
import ConLecheX86.Prove.F11.NestState.CtorNfC
import ConLecheX86.Prove.F11.G4T.K53Erase
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.F11.Leaf.FamKeyCode2

open Kraken.X64

namespace ConLecheX86.F2.Compose.Placed3
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Placed3

set_option maxRecDepth 1000000 in
/-- `ConLecheX86.Prove.F11.Nest.Code.IbNestFrameSorts.code` = `ib_nest_frame_sorts.s` elements 0..42. -/
theorem inf3l_F11_Nest_Code_IbNestFrameSorts_code : ConLecheX86.Prove.F11.Nest.Code.IbNestFrameSorts.code <:+: ConLecheX86.Text.Version14.code :=
  List.IsInfix.trans (⟨(ConLecheX86.Text.F2.fn.ib_nest_frame_sorts).take 0, (ConLecheX86.Text.F2.fn.ib_nest_frame_sorts).drop 43, rfl⟩ : ConLecheX86.Prove.F11.Nest.Code.IbNestFrameSorts.code <:+: ConLecheX86.Text.F2.fn.ib_nest_frame_sorts) inf3_ib_nest_frame_sorts

set_option maxRecDepth 1000000 in
/-- `ConLecheX86.Prove.F11.Nest.Code.IbNestGroup.code` = `ib_nest_group.s` elements 0..182. -/
theorem inf3l_F11_Nest_Code_IbNestGroup_code : ConLecheX86.Prove.F11.Nest.Code.IbNestGroup.code <:+: ConLecheX86.Text.Version14.code :=
  List.IsInfix.trans (⟨(ConLecheX86.Text.F2.fn.ib_nest_group).take 0, (ConLecheX86.Text.F2.fn.ib_nest_group).drop 183, rfl⟩ : ConLecheX86.Prove.F11.Nest.Code.IbNestGroup.code <:+: ConLecheX86.Text.F2.fn.ib_nest_group) inf3_ib_nest_group

end ConLecheX86.F2.Compose.Placed3
