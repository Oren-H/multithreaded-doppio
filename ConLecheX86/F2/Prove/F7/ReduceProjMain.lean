import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.F7.ReduceProjText
import ConLecheX86.F2.Prove.F7.ReduceProjEntry
import ConLecheX86.F2.Prove.F7.ReduceProjWalk
import ConLecheX86.F2.Prove.F7.ReduceProjHead
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.ReduceProjStep
import ConLecheX86.F2.Prove.F7.ProjLit

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.ReduceProj
open_if_ns ConLecheX86.Prove

section Final

variable (W : KView) [XHost] (K : EnvV → Nat → Bool → KnotH)

/-- **`reduce_proj` meets `rpC`** at rank `n` on the view `KView.withEnv W`, on the hand-written blocks. -/
theorem reduce_proj_meets_code {k : Nat} (hk : XInfixAt code k) (n : Nat)
    {nd : Nat} (hnd : nd ≤ cStackSlack)
    (hlp : (litProjK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "lit_proj"))
    (hf : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")) :
    (ConLecheX86.F2.Prove.F7.rpC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "reduce_proj") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts W K n x R ra t).runs_label
    (fun
      | .entry => r_entry W K hk n hnd hlp x R ra t
      | .join x1 σ1 φ1 e' => r_join W K hk n x R ra t x1 σ1 φ1 e'
      | .walk x1 σ1 φ1 e' cur acc => r_walk W K hk n x R ra t x1 σ1 φ1 e' cur acc
      | .head x1 σ1 φ1 e' cur acc => r_head W K hk n x R ra t x1 σ1 φ1 e' cur acc
      | .hit g cur acc => r_hit W K hk n x R ra t g cur acc
      | .step g h kk us nus args cur s0 => r_step W K hk hf n x R ra t g h kk us nus args cur s0
      | .take g h kk us nus args cur => r_take W K hk hf n x R ra t g h kk us nus args cur
      | .efk g h kk us nus args a φ2 => r_efk W K hk n x R ra t g h kk us nus args a φ2
      | .peel g h kk us nus args a cvF2 np nf ind φ2 cur r =>
          r_peel W K hk n x R ra t g h kk us nus args a cvF2 np nf ind φ2 cur r)
    .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- **`reduce_proj` meets `rpC`.** The code the reader reads from the pinned text of `reduce_proj`, placed
anywhere in any host program, meets `rpC (KView.withEnv W) K n` whenever `lit_proj` meets `litProjK` and `env_find` its
native contract (the code reads the projection table in place). -/
theorem reduce_proj_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.reduce_proj k) (n : Nat)
    {nd : Nat} (hnd : nd ≤ cStackSlack)
    (hlp : (litProjK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "lit_proj"))
    (hf : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")) :
    (ConLecheX86.F2.Prove.F7.rpC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "reduce_proj") :=
  reduce_proj_meets_code W K (by rw [← code_eq_text] at hk; exact hk.append_left) n hnd hlp hf

end Final

end ConLecheX86.F2.Prove.F7.ReduceProj
