import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F7.DqLast

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Hand.Prove.F7.DefeqPair (PairKView PairPutI)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.F2.Prove.F7.DefeqC
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.Kept.PairFar ConLecheX86.F2.Prove.Kept.PairHome

namespace ConLecheX86.F2.Prove.F7.DqLast
open_if_ns ConLecheX86.Prove

set_option maxRecDepth 100000 in
theorem dq_last_text : ConLecheX86.Text.Version37.fn.dq_last = code := by rfl

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

theorem dq_last_meets {k : Nat} {bodyF : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool} (hk : XInfixAt ConLecheX86.Text.Version37.fn.dq_last k)
    (hKd : ∀ fe f e d a b, (K fe (f + 1) e).defeq d a b = memoB fe e (fun d a b => movedHF2 fe e d a b (bodyF e (K fe f e) fe d a b)) d a b)
    (P : PairKView V) (PW : PairPutI V P) (sv : SwView V)
    (hfa : farC.Meets 32 (Kraken.Labels.label! "pm_far")) (hov : overC.Meets 64 (Kraken.Labels.label! "pm_over")) (n : Nat)
    (hbody : ∀ f, n = f + 1 → 1 ≤ f → (ConLecheX86.F2.Prove.F7.V13.armNeC V K bodyF f).Meets 0 (Kraken.Labels.label! "defeq_body"))
    (hdq : (defeqC V K n).Meets 0 (Kraken.Labels.label! "defeq")) (hsi : (armC V K M3c.stuckIrrelHF2 n).Meets 0 (Kraken.Labels.label! "stuck_irrel")) :
    (lastC V K n).Meets 0 (Kraken.Labels.label! "dq_last") :=
  dq_last_meets_code V K (dq_last_text ▸ hk) hKd P PW sv hfa hov n hbody hdq hsi

end ConLecheX86.F2.Prove.F7.DqLast
