import ConLecheX86.F2.Prove.F7.WcProjGo
import ConLecheX86.F2.Prove.F7.WcProjKw

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.WhnfCore
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore

open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)

/-- The projection arm: the lookup, the scrutinee (`whnf` / `whnf_core` cheap), `reduce_proj`. -/
theorem r_proj {k : Nat} (hk : XInfixAt code k) {N : Needs} (H : Hyp W K L N) (n : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K n) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ mf : Nat) (P : List Handle) (cur : Handle) (hd : y.a.d < 2 ^ 64) :
    Reg W K L n y R ra t (.proj σ x φ mf P cur) :=
  r_proj_of W K L (@proj_go _ W K L)
    hk H n hbelow y R ra t σ x φ mf P cur hd

end ConLecheX86.F2.Prove.F7.WhnfCore
