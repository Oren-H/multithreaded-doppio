import ConLecheX86.F2.Prove.F11.G2.ConsAfterDesc
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.ConsEnvKeep
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G2.OvlPushKeep
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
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
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G2.ConsAfterDesc
import ConLecheX86Text.F11G2_1

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.G2.ConsAfterDescCheck
open_if_ns ConLecheX86.Prove.F11.G2.ConsAfterDescCheck
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G2

open_if_ns ConLecheX86.F2.Prove.F11.G2

variable [XHost] (T : TierI)

theorem ib_cons_ctors_meets_keep {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_cons_ctors k)
    (nd : Nat) (L : F2.Prove.F11.Leaf.EnvLink T.V) (CR : T.V.Env → BitVec 64 → CInfoH → Prop)
    (hal : (allocIC T nd).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hcm : (crecMakeECK T L CR nd).Meets 0 (Kraken.Labels.label! "ib_crec_make"))
    (hpu : (ovlPushECK T L CR nd).Meets 0 (Kraken.Labels.label! "ovl_push")) :
    (consEC T L nd).Meets 0 (Kraken.Labels.label! "ib_cons_ctors") := by
  rw [← ConsCtors.code_eq_text] at hk
  exact ConsCtors.cons_meets_of T hk L nd hal (ConsAfterDesc.after_desc T hk nd CR L hcm hpu)

end ConLecheX86.F2.Prove.F11.G2.ConsAfterDescCheck
