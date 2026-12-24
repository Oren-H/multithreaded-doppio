import ConLecheX86.F2.Prove.F7.DsTail
import ConLecheX86.F2.Prove.F7.DsEntry
import ConLecheX86.F2.Prove.F7.DsSimple
import ConLecheX86.F2.Prove.F7.DsConst
import ConLecheX86.F2.Prove.F7.DsAppApp
import ConLecheX86.F2.Prove.F7.DefeqStuckTop
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.DefeqArms
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aEtaSpec
import ConLecheX86.F2.Prove.F7.G7eCode
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.DefeqStuck
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.DefeqStuck

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **The nine regions of `defeq_stuck`**: `meets_of_regions`' `hreg`, from one theorem per region. -/
theorem regions_all {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.code k) (n : Nat)
    (hK : KnotMeets V K n)
    (hlast : (DqLast.lastC V K n).Meets 0 (Kraken.Labels.label! "dq_last"))
    (hsi : (armC V K M3c.stuckIrrelHF2 n).Meets 0 (Kraken.Labels.label! "stuck_irrel"))
    (hec : (etaCertC V K n).Meets 0 (Kraken.Labels.label! "eta_cert"))
    (hrefl : ∀ fe f e d a σ, (K fe (f + 1) e).defeq d a a σ = .ok (true, σ))
    (hle : (F2.Prove.Lvl.Equiv.equivListK V n).Meets 0 (Kraken.Labels.label! "lvl_equiv_list"))
    (hsl : F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len")) :
    ∀ (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (i : Cut V),
      (cuts V K n x R ra t).Region ((armC V K M3c.defeqStuckHF2 n).Outcome 0 x R ra t) i := by
  intro x R ra t i
  cases i with
  | entry => exact r_entry V K hk n x R ra t
  | appApp va vb => exact r_app_app V K hk n hK hlast hrefl hsl x R ra t va vb
  | fvar va vb => exact r_fvar V K hk n x R ra t va vb
  | lamA va vb => exact r_lam_a V K hk n hec x R ra t va vb
  | lamB va vb => exact r_lam_b V K hk n hec x R ra t va vb
  | const va vb => exact r_const V K hk n hle x R ra t va vb
  | irrel σ xi φ => exact r_irrel V K hk n hsi x R ra t σ xi φ
  | tr σ xi φ => exact r_tr V K hk n x R ra t σ xi φ
  | ret v σ xi φ => exact r_ret V K hk n x R ra t v σ xi φ

/-- **`defeq_stuck` meets `armC V K M3c.defeqStuckHF2 n` from its nine regions**. -/
theorem meets_of_all {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.code k) (n : Nat)
    (hK : KnotMeets V K n)
    (hlast : (DqLast.lastC V K n).Meets 0 (Kraken.Labels.label! "dq_last"))
    (hsi : (armC V K M3c.stuckIrrelHF2 n).Meets 0 (Kraken.Labels.label! "stuck_irrel"))
    (hec : (etaCertC V K n).Meets 0 (Kraken.Labels.label! "eta_cert"))
    (hrefl : ∀ fe f e d a σ, (K fe (f + 1) e).defeq d a a σ = .ok (true, σ))
    (hle : (F2.Prove.Lvl.Equiv.equivListK V n).Meets 0 (Kraken.Labels.label! "lvl_equiv_list"))
    (hsl : F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len")) :
    (armC V K M3c.defeqStuckHF2 n).Meets 0 (Kraken.Labels.label! "defeq_stuck") :=
  meets_of_regions V K hk n
    (regions_all V K hk n hK hlast hsi hec hrefl hle hsl)

end ConLecheX86.F2.Prove.F7.DefeqStuck
