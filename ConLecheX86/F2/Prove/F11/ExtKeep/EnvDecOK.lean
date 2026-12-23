import ConLecheX86.Prove.F11.ExtKeep.EnvDecOK
import ConLecheX86.Prove.F11.ExtKeep.Tier
import ConLecheX86.F2.Prove.F11.ExtKeep.Tier
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.View.Whole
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
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.MakersVC

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open X86WP (XHost)

namespace ConLecheX86.F2.Prove.F11.ExtKeep.TierLaw
open_if_ns ConLecheX86.Prove.F11.ExtKeep.TierLaw
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.ExtKeep ConLecheX86.Prove.F11.ExtKeep.TierLaw

/-- **The tier's view decodes its environment**: whatever `T.V.envOK` holds of, the overlay and the table decode. -/
def EnvDecOK (T : TierI) : Prop :=
  ∀ fe st img en, T.V.envOK fe st img en → OvlDec st fe ∧ EnvDec st fe

end ConLecheX86.F2.Prove.F11.ExtKeep.TierLaw
