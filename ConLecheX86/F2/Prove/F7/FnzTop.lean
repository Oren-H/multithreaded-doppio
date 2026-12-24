import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.F7.FnzWalk
import ConLecheX86.F2.Prove.F7.FnzArms
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aCode
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.G7aText
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.KZero
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.FormerNeverZero
open_if_ns ConLecheX86.Prove
open_if_ns ConLecheX86.Prove.F7.FormerNeverZero

section Top

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **`former_never_zero` meets its contract** on every host that holds its code block, at every placement `k`
and every rank `n`, given the two arm regions. -/
theorem former_never_zero_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.FormerNeverZero.code k) (n nd : Nat)
    (hnd : nd ≤ 65536) (hK : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (hfsl : (formerSortLoopC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "former_sort_loop"))
    (hilp : (instLPK W nd).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hls : (lvlSubstK W nd).Meets 0 (Kraken.Labels.label! "lvl_subst"))
    (hz : F2.Prove.Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness"))
    :
    (formerNeverZeroC W K n).Meets 0 (Kraken.Labels.label! "former_never_zero") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  have hew : 0 < x.x.env.ews.length := by
    have h1 := hargs.1.2.2.2.1.2.2.1.1.et_pos
    have h2 := hargs.1.2.2.2.1.2.2.1.1.et_le
    omega
  have heb : 0 < x.x.env.rws.length → x.x.env.rb ≠ x.x.env.eb := fun hrw =>
    rb_ne_eb (S := x.S) hmem (by
      simp only [formerNeverZeroC, rmCX, rmC, KCells]
      rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl]
      xent) hew hrw
  obtain ⟨hal, hdf, -⟩ := hcall
  exact (cuts W K n x R ra t).runs_label
    (fun
      | .entry => r_entry W K hk n x R ra t
      | .res cur => r_res W K hk n x R ra t cur
      | .resend r v => FnzArms.r_resend W K hk n nd hnd hK hfsl hilp hls hz x R ra t r v heb
      | .walk r v => FnzWalk.r_walk W K hk n nd hnd hK hfsl hilp hz x R ra t r v)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- **`former_never_zero` meets its contract.** The code the reader reads from `former_never_zero.s`, placed anywhere in
any host program, meets `formerNeverZeroC W K n` (the knot form `rmCX` at `KView.withEnv W`, rank `n`, over any view `W`
and any knot `K`). -/
theorem former_never_zero_meets {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version26.fn.former_never_zero k) (n nd : Nat)
    (hnd : nd ≤ 65536) (hK : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (hfsl : (formerSortLoopC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "former_sort_loop"))
    (hilp : (instLPK W nd).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hls : (lvlSubstK W nd).Meets 0 (Kraken.Labels.label! "lvl_subst"))
    (hz : F2.Prove.Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness"))
    :
    (formerNeverZeroC W K n).Meets 0 (Kraken.Labels.label! "former_never_zero") :=
  former_never_zero_meets_code W K
    (ConLecheX86.F2.Prove.F7.FormerNeverZero.code_eq_text ▸ hk) n nd
    hnd hK hfsl hilp hls hz

end Top

end ConLecheX86.F2.Prove.F7.FormerNeverZero
