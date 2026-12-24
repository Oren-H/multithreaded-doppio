import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F7.LeafGuardEntry
import ConLecheX86.F2.Prove.F7.LeafGuard
import ConLecheX86.F2.Prove.F7.LeafGuardPut
import ConLecheX86.F2.Prove.F7.LeafGuardNew
import ConLecheX86.F2.Prove.F7.LeafGuardLook
import ConLecheX86.F2.Prove.F7.LeafGoMeets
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

theorem leaf_guard_meets_code {k : Nat} (hk : XInfixAt code k)
    {kl : Nat} (hleaf : XInfixAt ConLecheX86.F2.Prove.Walk.Whole.leafCode kl)
    (hgo : ∀ N, GoMet N)
    (hmk : ∀ N, ConLecheX86.F2.Prove.F7.IotaB.LeafMarkProof.MarkMet N)
    (hbw : ConLecheX86.F2.Prove.Walk.Wn.Key.bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear"))
    (older : ConLecheX86.F2.Prove.F7.IotaB.LeafB.leafGuardNC.Meets 0 (Kraken.Labels.label! "leaf_guard_b")) :
    leafGuardNC.Meets 0 (Kraken.Labels.label! "leaf_guard__door") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, -⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun
      | .entry => r_entry hk hbw x R ra t
      | .run1 c ws F => r_run1 hk x R ra t c ws F
      | .put c ws F e q i n => r_put hk x R ra t c ws F e q i n
      | .scan c ws F e q i n j => r_scan hk x R ra t c ws F e q i n j
      | .new c ws F e q i n => r_new hk x R ra t c ws F e q i n
      | .second c ws F q i n => r_second hk x R ra t c ws F q i n
      | .look c ws F i n => r_look hk x R ra t c ws F i n
      | .more c ws F h T i n => r_more hk x R ra t c ws F h T i n
      | .fvar c ws F h d q i n => r_fvar hk x R ra t c ws F h d q i n
      | .walk1 c ws F => r_walk1 hk hleaf hgo hbw x R ra t c ws F
      | .run2 c ws b => r_run2 hk hleaf hmk x R ra t c ws b
      | .out c ws F v => r_out hk x R ra t c ws F v
      | .full c ws F => r_full hk older x R ra t c ws F)
    .entry rfl
    ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

/-- **`leaf_guard`, the pinned text**, placed anywhere. -/
theorem leaf_guard_meets_native {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.leaf_guard k)
    (hlk : ConLecheX86.F2.Prove.Walk.Wn.Key.KLookRuns)
    (hbw : ConLecheX86.F2.Prove.Walk.Wn.Key.bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear"))
    (older : ConLecheX86.F2.Prove.F7.IotaB.LeafB.leafGuardNC.Meets 0 (Kraken.Labels.label! "leaf_guard_b")) :
    leafGuardNC.Meets 0 (Kraken.Labels.label! "leaf_guard__door") :=
  let ⟨_, hleaf⟩ := hlk.2
  leaf_guard_meets_code (code_eq_text ▸ hk) hleaf (ConLecheX86.F2.Prove.F7.IotaB.LeafGoProof.leafGo_met_code (code_eq_text ▸ hk) hlk)
    (ConLecheX86.F2.Prove.F7.IotaB.LeafMarkProof.leafMark_met_code (code_eq_text ▸ hk) hlk) hbw older

end ConLecheX86.F2.Prove.F7.IotaB.Leaf.Guard
