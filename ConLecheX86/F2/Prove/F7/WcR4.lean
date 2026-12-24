import ConLecheX86.F2.Prove.F7.WcR4Go
import ConLecheX86.F2.Prove.F7.WcR4Kw

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

open ConLecheX86.Hand.Model.ProjLazy
open ConLecheX86.Link.Head (whnfCoreLoopWF2 whnfCoreStepWF2 wmProjHF2 wmPm WmFns)

namespace ConLecheX86.F2.Prove.F7.WhnfCore
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore

open_if_ns ConLecheX86.F2.Prove.F7

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)

/-- **The not-stuck spine**: the lookup, buffer A, the fill loop, the head (a λ inline, else `whnf_core`), then
the head itself back (`whnf_core__same_h`, by `same_h`), the peel or the non-λ spine. -/
theorem r_ns {k : Nat} (hk : XInfixAt code k) {N : Needs} (H : Hyp W K L N) (n : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K n) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ m : Nat) (P : List Handle) (cur : Handle) (k h : Nat)
    (hd : y.a.d < 2 ^ 64) :
    Reg W K L n y R ra t (.ns σ x φ m P cur k h) :=
  r_ns_of W K L (@ns_go _ W K L)
    hk H n hbelow y R ra t σ x φ m P cur k h hd

end ConLecheX86.F2.Prove.F7.WhnfCore
