import ConLecheX86.Prove.F11.NestState.CtorNfC
import ConLecheX86.Prove.F11.ReplaceK
import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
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
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.ReplaceK
import ConLecheX86.F2.Prove.F11.NestState.CtorNfC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Compose.Bridge.RfvCtorNf
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost] (T : F2.Prove.F11.TierI)

/-- The ghost of `CtorNf.rfvK` as the ghost of `ReplaceK.replaceFVarsK`. -/
def toRK (a : ConLecheX86.Prove.F11.NestSt.CtorNf.RFA) : ConLecheX86.Prove.F11.ReplaceK.RFA := ⟨a.p, a.F, a.e⟩

theorem rfvK_of_replaceFVarsK {nd d : Nat} {entry : Int64}
    (h : (ConLecheX86.F2.Prove.F11.ReplaceK.replaceFVarsK T nd).Meets d entry) :
    (ConLecheX86.F2.Prove.F11.NestSt.CtorNf.rfvK T nd).Meets d entry := by
  refine h.refine ?_
  intro y t _ _ hargs hacc _
  refine ⟨{ y with a := toRK y.a }, emp, ?_, hargs, hacc, ?_, fun _ h => h, fun _ _ h => h⟩
  · rw [sepConj_emp]; exact entails_refl _
  · intro s; rw [sepConj_emp]; exact entails_refl _

end ConLecheX86.F2.Compose.Bridge.RfvCtorNf
