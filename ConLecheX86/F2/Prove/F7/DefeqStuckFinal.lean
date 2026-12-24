import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F7.DsAll
import ConLecheX86.F2.Prove.F7.DefeqStuckText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.DefeqStuck
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.DefeqStuck

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **`defeq_stuck`, as read out of the pinned text, meets `armC V K M3c.defeqStuckHF2 n`**, relative to
the contracts of its callees. -/
theorem defeq_stuck_meets_final {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.defeq_stuck k) (n : Nat)
    (hK : KnotMeets V K n)
    (hlast : (DqLast.lastC V K n).Meets 0 (Kraken.Labels.label! "dq_last"))
    (hsi : (armC V K M3c.stuckIrrelHF2 n).Meets 0 (Kraken.Labels.label! "stuck_irrel"))
    (hec : (etaCertC V K n).Meets 0 (Kraken.Labels.label! "eta_cert"))
    (hrefl : ∀ fe f e d a σ, (K fe (f + 1) e).defeq d a a σ = .ok (true, σ))
    (hle : (F2.Prove.Lvl.Equiv.equivListK V n).Meets 0 (Kraken.Labels.label! "lvl_equiv_list"))
    (hsl : F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len")) :
    (armC V K M3c.defeqStuckHF2 n).Meets 0 (Kraken.Labels.label! "defeq_stuck") :=
  meets_of_all V K (ConLecheX86.F2.Prove.F7.DefeqStuck.code_eq_text ▸ hk) n hK hlast hsi hec hrefl hle hsl

end ConLecheX86.F2.Prove.F7.DefeqStuck
