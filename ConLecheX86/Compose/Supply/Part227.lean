import ConLecheX86.Prove.F11.NestState.Contracts
import ConLecheX86.Prove.F11.NestState.CtorNfC
import ConLecheX86.Prove.F11.NestN.Forms
import ConLecheX86.Prove.F11.NestN.NctxForms
import ConLecheX86.Prove.F11.Iota.FlagsAtForms
import ConLecheX86.Prove.F11.NestN.UniformK
import ConLecheX86.Prove.F11.Nest.Keeps158
import ConLecheX86Text.F11Nest1
import ConLecheX86.Prove.Store.MkBVar
import ConLecheX86.Prove.View.RBitsIntern
import ConLecheX86.Prove.F11.StreamRulesShape
import ConLecheX86.Prove.F11.StreamKCheckC
import ConLecheX86.Prove.F9.ArmsIface
import ConLecheX86.Prove.F11.G0.Contracts2
import ConLecheX86.Prove.F11.Drv.PushersSpec
import ConLecheX86.Prove.F11.Blk.ReadBlockC
import ConLecheX86.Prove.F11.Iota.ParamsOkIForm
import ConLecheX86.Prove.F11.Drv.CheckBlockSpec
import AsmRead
import ConLecheX86.Prove.F11.MentionsC
import ConLecheX86.Prove.F11.NestOccForms
import ConLecheX86.Prove.F11.RfvC
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.Prove.Walk.Wrap
import X86WP.Loop.Tactic
import X86WP.Mech.Conseq
import ConLecheX86.Prove.F11.RfvGoCuts
import ConLecheX86.Prove.Walk.LiftModel
import ConLecheX86.Prove.F11.RfvGoArm
import ConLecheX86.Prove.F11.RfvGoArm2
import ConLecheX86.Prove.F11.HoleM
import ConLecheX86.Prove.F11.RappC
import ConLecheX86.Prove.F11.RappsCode
import ConLecheX86.Prove.F11.RappGoREntry
import ConLecheX86.Prove.F11.PhCsM
import ConLecheX86.Prove.F11.DepthC
import ConLecheX86Text.F11G2_1
import ConLecheX86.Prove.F11.G4.P3SpecSF
import ConLecheX86.Prove.F11.G4.P4BlockSpec
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR10
import ConLecheX86.Compose.Bridge.RfvK
import ConLecheX86.Prove.Env.EnvFind
import ConLecheX86.Prove.Env.TableLemmas
import ConLecheX86.Prove.Env.InstallCv
import ConLecheX86.Prove.Env.InstallW
import ConLecheX86.Prove.Env.FactsOk
import ConLecheX86.Prove.F9.Exh
import ConLecheX86.Compose.Bridge.B11Gen
import ConLecheX86.Prove.Store.MakersVC
import ConLecheX86.Compose.Bridge.KeptDefs
import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Prove.F7.Whnf
import ConLecheX86.Prove.F7.Infer.Entry
import ConLecheX86.Prove.F7.G7eCode
import ConLecheX86.Prove.F7.ProofIrrel
import ConLecheX86.Prove.View.Whole
import ConLecheX86.M4a.Real
import ConLecheX86.Prove.F7.Infer.GuardSig
import ConLecheX86.Prove.F5.Spine
import ConLecheX86.Prove.Lvl.EquivC
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KOut
import ConLecheX86.M3c.Defeq
import ConLecheX86.Prove.F7.G7aEtaSpec
import ConLecheX86.Prove.F7.PropPwLsubSpec
import ConLecheX86.Prove.F11.InstPisWith
import ConLecheX86.Prove.F11.NestState.AcceptCuts
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Heap.Field
import ConLecheX86.Prove.F11.NestState.AcceptLemmas
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F11.FamForm
import ConLecheX86.Prove.F7.KEnv
import ConLecheX86.Prove.F11.Drv.PassCtorClassBound
import ConLecheX86.Prove.F11.Nest.GroupCtors
import ConLecheX86.Prove.F11.Nest.FrameMates
import ConLecheX86.Compose.TierF11
import ConLecheX86.Prove.F11.G0.Strip
import ConLecheX86.Prove.F11.G0.Alloc

open Kraken.X64

namespace ConLecheX86.Compose.Supply.Part227

open X86WP X86WP.Mech
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Nest (frameMatesC nestContainerC groupCtorsC TierTypes)
open ConLecheX86.Prove.F11.NestSt (acceptC keyInC)
open ConLecheX86.Prove.F11.InstPis (ipwC)
open ConLecheX86.Prove.F7 (cStackSlack)
open ConLecheX86.Compose (Views)

def PlacedH [XHost] (p : Program) : Prop := ∃ k : Nat, XInfixAt p k

variable {code ro : Program} {V : Views}

end ConLecheX86.Compose.Supply.Part227
