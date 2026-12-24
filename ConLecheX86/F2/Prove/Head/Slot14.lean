import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.F2.Prove.Head.RawF
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.WhnfModel

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Link.Head ConLeche
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

variable (L : Lim2) (C : EnvV → Bool → KnotH → WmFns) (dq : EnvV → Bool → KnotH → Nat → Handle → Handle → RM Bool)

/-- **The knot that runs the head machine**, for any routines `C` of it and any body `dq` of the comparison. -/
noncomputable abbrev headKnot : EnvV → Nat → Bool → KnotH := theKnot L (fun fe => headBodiesF2 L C fe rawF (dq fe))

theorem head_whnf_slot (fe : EnvV) (f : Nat) (e : Bool) (d : Nat) (i : Handle) :
    (headKnot L C dq fe (f + 1) e).whnf d i =
      ConLecheX86.Prove.F7.Whnf.slotH (probeU fe e .whnf) (putUMF2 L fe e .whnf) (fun i => whnfBodyWF2 L C fe e (headKnot L C dq fe f e) d i) i := by
  cases e <;> rfl

theorem head_wc_slot (fe : EnvV) (f : Nat) (e c : Bool) (d : Nat) (i : Handle) :
    (headKnot L C dq fe (f + 1) e).whnfCore c d i = (Red.view i >>= fun v => whnfCoreLoopWF2 L C fe e (headKnot L C dq fe f e) d c whnfCoreLoopFuel (coreTurns v) [] i) := by
  cases e <;> rfl

end ConLecheX86.F2.Prove.Head
