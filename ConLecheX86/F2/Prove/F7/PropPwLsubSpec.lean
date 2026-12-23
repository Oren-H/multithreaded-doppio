import ConLecheX86.F2.Prove.F7.KCallF
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.Prove.F7.G7aSpec
import ConLecheX86.Prove.F7.G7aCode
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.PropPwLsubSpec
import ConLecheX86.F2.Prove.F7.G7aCode

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.PropPw
open_if_ns ConLecheX86.Prove.F7.PropPw
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.PropPw

open_if_ns ConLecheX86.F2.Prove.F7

section Contract

variable [XHost] (W : KView)

/-- **`prop_pw_lsub`** (off the knot cycle, at `fuelTop`; stack need `ndS + 32`, `ndS` = `lvl_subst`'s):
`Red.substLH ci.cv.lps vs u`, a level handle (`resLv`). -/
def lsubC (ndS : Nat) : Contract (KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) ConLecheX86.Prove.F7.PropPw.LsubA) :=
  rmCF (ConLecheX86.F2.Prove.F7.KView.withEnv W) { regs := ConLecheX86.Prove.F7.PropPw.LsubA.regs, res := resLv, need := ndS + 32 } (fun _ _ => True) ConLecheX86.Prove.F7.PropPw.LsubA.xf
    (fun x _ _ => Red.substLHF2 x.ci.cv.lps x.vs x.u) fuelTop

def PropPwLsubMeets (ndS : Nat) : Prop :=
  ∀ {k : Nat}, XInfixAt ConLecheX86.F2.Prove.F7.PropPwLsub.code k →
    ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find") →
    (ConLecheX86.F2.Prove.F7.lvlSubstK W ndS).Meets 0 (Kraken.Labels.label! "lvl_subst") →
    (lsubC W ndS).Meets 0 (Kraken.Labels.label! "prop_pw_lsub")

end Contract

end ConLecheX86.F2.Prove.F7.PropPw
