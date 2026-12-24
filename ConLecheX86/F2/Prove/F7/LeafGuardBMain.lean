import ConLecheX86.F2.Prove.F7.LeafGuardBEntry
import ConLecheX86.F2.Prove.F7.LeafGuardB
import ConLecheX86.F2.Prove.F7.LeafGuardBPut
import ConLecheX86.F2.Prove.F7.LeafGuardBNew
import ConLecheX86.F2.Prove.F7.LeafGuardBLook
import ConLecheX86.F2.Prove.F7.LeafMarkBMeets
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
import ConLecheX86.F2.Prove.F7.LeafGuardBC
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfCoreBase
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Prove.F7.WhnfCoreModel
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.LeafGoBMeets

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.IotaB.LeafB.Guard
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB ConLecheX86.Prove.F7.IotaB.Leaf

open_if_ns ConLecheX86.F2.Prove.F7.IotaB.LeafB

variable [XHost]

theorem leaf_guard_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.LeafGuardBCode.code k)
    (hgo : ∀ N, (leafGoC N).Meets 0 (Kraken.Labels.label! "leaf_go_b"))
    (hmk : ∀ N, (leafMarkC N).Meets 0 (Kraken.Labels.label! "leaf_mark_b"))
    (hw : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    leafGuardNC.Meets 0 (Kraken.Labels.label! "leaf_guard_b") := by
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

theorem leaf_guard_b_meets {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.LeafGuardBCode.code k)
    (hw : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    leafGuardNC.Meets 0 (Kraken.Labels.label! "leaf_guard_b") :=
  leaf_guard_meets_code hk (ConLecheX86.F2.Prove.F7.IotaB.LeafGoProofB.leafGo_meets_code hk) (ConLecheX86.F2.Prove.F7.IotaB.LeafMarkProofB.leafMark_meets_code hk) hw

end ConLecheX86.F2.Prove.F7.IotaB.LeafB.Guard
