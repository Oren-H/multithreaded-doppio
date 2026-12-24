import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.F7.LeafGuardEntry
import ConLecheX86.F2.Prove.F7.LeafGuard
import ConLecheX86.F2.Prove.F7.LeafGuardPut
import ConLecheX86.F2.Prove.F7.LeafGuardNew
import ConLecheX86.F2.Prove.F7.LeafGuardLook
import ConLecheX86.F2.Prove.F7.LeafMarkMeets
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Prove.F7.LeafGuardText
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfCoreBase
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Prove.F7.WhnfCoreModel
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.IotaB.Leaf.Guard
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB ConLecheX86.Prove.F7.IotaB.Leaf

open_if_ns ConLecheX86.F2.Prove.F7.IotaB.Leaf

variable [XHost]

/-- **`leaf_guard` meets `leafGuardNC`** wherever the reader's blocks sit (`code`), with `leaf_go`,
`leaf_mark` and `walk_wrap` taken through their contracts. -/
theorem leaf_guard_meets_code {k : Nat} (hk : XInfixAt code k)
    (hgo : ∀ N, (leafGoC N).Meets 0 (Kraken.Labels.label! "leaf_go"))
    (hmk : ∀ N, (leafMarkC N).Meets 0 (Kraken.Labels.label! "leaf_mark"))
    (hw : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    leafGuardNC.Meets 0 (Kraken.Labels.label! "leaf_guard") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, -⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun
      | .entry => r_entry hk hw x R ra t
      | .run1 gen ws F => r_run1 hk x R ra t gen ws F
      | .put gen ws F e q i n => r_put hk x R ra t gen ws F e q i n
      | .new gen ws F e q i n => r_new hk x R ra t gen ws F e q i n
      | .second gen ws F q i n => r_second hk x R ra t gen ws F q i n
      | .look gen ws F i n => r_look hk x R ra t gen ws F i n
      | .more gen ws F h T i n => r_more hk x R ra t gen ws F h T i n
      | .fvar gen ws F h c q i n => r_fvar hk x R ra t gen ws F h c q i n
      | .walk1 gen ws F => r_walk1 hk hgo hw x R ra t gen ws F
      | .run2 gen ws b => r_run2 hk hmk x R ra t gen ws b
      | .out gen ws F v => r_out hk x R ra t gen ws F v)
    .entry rfl
    ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

/-- **`leaf_guard`, the pinned text**, placed anywhere. -/
theorem leaf_guard_meets_native {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.leaf_guard k)
    (hgo : ∀ N, (leafGoC N).Meets 0 (Kraken.Labels.label! "leaf_go"))
    (hw : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    leafGuardNC.Meets 0 (Kraken.Labels.label! "leaf_guard") :=
  leaf_guard_meets_code (code_eq_text ▸ hk) hgo
    (ConLecheX86.F2.Prove.F7.IotaB.LeafMarkProof.leafMark_meets_code (code_eq_text ▸ hk)) hw

end ConLecheX86.F2.Prove.F7.IotaB.Leaf.Guard
