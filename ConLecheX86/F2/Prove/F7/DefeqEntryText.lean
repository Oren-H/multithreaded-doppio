import ConLecheX86.F2.Prove.F7.DefeqEntry
import ConLecheX86.F2.Prove.F7.DefeqTie

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Hand.Prove.F7.DefeqPair (PairKView PairPutI)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.F2.Prove.F7.DefeqC
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Defeq

open_if_ns ConLecheX86.Prove
variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

theorem defeq_meets {k : Nat} {bodyF : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool} (hk : XInfixAt ConLecheX86.Text.Version26.fn.defeq k)
    (hKd : ∀ fe f e d a b, (K fe (f + 1) e).defeq d a b =
      memoB fe e (fun d a b => movedHF2 fe e d a b (bodyF e (K fe f e) fe d a b)) d a b)
    (P : PairKView V) (PW : PairPutI V P) (sv : SwView V)
    {np : Nat} (hnp : np + 512 ≤ cStackSlack) (hpp : (pmPutK V np).Meets 0 (Kraken.Labels.label! "pm_put"))
    {ng : Nat} (hng : ng + 512 ≤ cStackSlack) (hpg : (pmGetK V ng).Meets 0 (Kraken.Labels.label! "pm_get"))
    {nl : Nat} (hnl : nl + 512 ≤ cStackSlack) (hpl : (pmGetLK V nl).Meets 0 (Kraken.Labels.label! "pm_get_l"))
    {nm : Nat} (hnm : nm + 512 ≤ cStackSlack) (hmv : (ConLecheX86.F2.Prove.F7.Moved.moveC V nm).Meets 0 (Kraken.Labels.label! "mq_move"))
    (hfa : ConLecheX86.F2.Prove.Kept.PairFar.farC.Meets 32 (Kraken.Labels.label! "pm_far"))
    (hov : ConLecheX86.F2.Prove.Kept.PairFar.overC.Meets 64 (Kraken.Labels.label! "pm_over"))
    (hbody : ∀ f, 1 ≤ f → KnotBelow V K (f + 1) →
      (ConLecheX86.F2.Prove.F7.V13.armNeC V K bodyF f).Meets 0 (Kraken.Labels.label! "defeq_body"))
    (n : Nat) (hbelow : KnotBelow V K n) :
    (defeqC V K n).Meets 0 (Kraken.Labels.label! "defeq") :=
  defeq_meets_code V K (ConLecheX86.F2.Prove.F7.DefeqTie.at_defeq hk) hKd P PW sv hnp hpp hng hpg hnl hpl hnm hmv hfa hov hbody n hbelow

end ConLecheX86.F2.Prove.F7.Defeq
