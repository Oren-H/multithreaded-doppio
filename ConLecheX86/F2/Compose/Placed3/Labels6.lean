import ConLecheX86Text.Version29
import ConLecheX86.Check.Final
import ConLecheX86Text.Checker5
import ConLecheX86.Prove.F11.OutAll
import ConLecheX86.Prove.F11.G4T.ACallees
import ConLecheX86.Prove.F11.RappsCode
import ConLecheX86.Prove.F11.RecK
import AsmRead
import ConLecheX86.Prove.F11.RuleBinds
import ConLecheX86.Prove.F11.StreamKCheckCode
import ConLecheX86.Prove.F11.StreamRecs
import ConLecheX86.Prove.F11.StreamRecsCheckCode
import ConLecheX86.Prove.F11.StreamRulesCheckCode
import ConLecheX86.Prove.F11.StreamRulesShapeCode
import ConLecheX86.Prove.F11.Tbl.Code
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.Prove.F5.InstList
import ConLecheX86.Prove.F5.MkAppNC
import ConLecheX86.Prove.F5.Spine
import ConLecheX86.Prove.F7.Binders
import ConLecheX86.Prove.F7.G7aCode
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.DefeqArms
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.F11.RappsCode
import ConLecheX86.F2.Prove.F11.RfvCode
import ConLecheX86.F2.Prove.F11.StreamClosedCode
import ConLecheX86.F2.Prove.F11.StreamRecTyCode
import ConLecheX86.F2.Prove.F5.HasLooseBVarCode2
import ConLecheX86.F2.Prove.F5.InstLiftCode
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F5.Wscoped2Code
import ConLecheX86.F2.Prove.F5c.CtyCode
import ConLecheX86.F2.Prove.F5c.CvalCode
import ConLecheX86.F2.Prove.F5c.ILPCode
import ConLecheX86.F2.Prove.F7.G7aCode

open Kraken.X64

namespace ConLecheX86.F2.Compose.Placed3
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Placed3

set_option maxRecDepth 1000000 in
theorem inf3l_F5_Spine_code_fill : ConLecheX86.F2.Prove.F5.Spine.code_fill <:+: ConLecheX86.Text.Version29.code :=
  List.IsInfix.trans (⟨(ConLecheX86.Text.F2.fn.spine).take 18, (ConLecheX86.Text.F2.fn.spine).drop 29, rfl⟩ : ConLecheX86.F2.Prove.F5.Spine.code_fill <:+: ConLecheX86.Text.F2.fn.spine) inf3_spine

set_option maxRecDepth 1000000 in
theorem inf3l_F5_Spine_code_len : ConLecheX86.F2.Prove.F5.Spine.code_len <:+: ConLecheX86.Text.Version29.code :=
  List.IsInfix.trans (⟨(ConLecheX86.Text.F2.fn.spine).take 0, (ConLecheX86.Text.F2.fn.spine).drop 18, rfl⟩ : ConLecheX86.F2.Prove.F5.Spine.code_len <:+: ConLecheX86.Text.F2.fn.spine) inf3_spine

end ConLecheX86.F2.Compose.Placed3
