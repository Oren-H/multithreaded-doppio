import ConLecheX86.F2.Prove.F7.WcR3Head
import ConLecheX86.F2.Prove.F7.WcR3Ef

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLeche

open ConLecheX86.Hand.Model.ProjLazy
open ConLecheX86.Link.Head (whnfCoreLoopWF2 whnfCoreStepWF2 wmProjHF2 wmPm WmFns)

namespace ConLecheX86.F2.Prove.F7.WhnfCore

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore
open ConLecheX86.Prove.F7.WhnfCore.R3Aux
open ConLecheX86.F2.Prove.F7.WhnfCore.R3Aux

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)

/-- **From `whnf_core__app_k`**: the frame built, the spine's length `kk` in `rax` and its head `hh` in `rdx` (what
`spine_len` returns); the head's tests; a stuck head: `env_find`, the tests, buffer A, the fill loop, `iota_rec`,
`mk_app_n`; else `whnf_core__ns`. Every cut it reaches has a measure below `n0`. -/
theorem app_k {k : Nat} (hk : XInfixAt code k) {N : Needs} (H : Hyp W K L N) (f : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K (f + 1)) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ mf : Nat) (P : List Handle) (cur : Handle)
    (hd : y.a.d < 2 ^ 64) (n0 : Nat) (hn0 : φ * 2 ^ 66 + 2 ^ 65 < n0) (l : Loc) (s : MachineData)
    (hcom : Com W K (f + 1) f y t σ x φ P (pk t P) (ML W K L f y (mf + 1) P cur) s)
    (hbx : s.regs.rbx.toBitVec.toNat = cur) (hφm : φ ≤ mf) (a0 b0 : Handle)
    (hvc : σ.store.viewE? cur = some (.app a0 b0)) (kk hh : Nat) (hnk : Red.numArgsS σ.store cur 0 = some kk)
    (hfn : Red.appFnS σ.store cur = some hh) (hrax : s.regs.rax.toBitVec.toNat = kk)
    (hrdx : s.regs.rdx.toBitVec.toNat = hh) :
    ExitS (fun a s' => Runs a s' ((cuts W K L (f + 1) y R ra t).Tgt
        ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t) n0))
      (Kraken.Labels.label! "whnf_core__app_k") s
      (SepProp.Satisfies (KAt (KView.withEnv W) y x φ emp (pk t P) (Fr L.r ra t y.a.d y.a.f l P ∗ R))) :=
  app_k_of W K L hk H f hbelow y R ra t σ x φ mf P cur hd n0 hn0 l s hcom hbx hφm a0 b0 hvc kk hh hnk hfn hrax hrdx
    fun cn us hhv => app_ef W K L hk H f hbelow y R ra t σ x φ mf P cur hd n0 hn0 l s hcom hbx hφm a0 b0 hvc kk hh hnk hfn
      cn us hhv

end ConLecheX86.F2.Prove.F7.WhnfCore
