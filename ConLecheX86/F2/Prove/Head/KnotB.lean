import ConLecheX86.F2.Prove.Head.Slot14
import ConLecheX86.F2.Prove.Head.Fns
import ConLecheX86.F2.Prove.F7.InstLrC
import ConLecheX86.F2.Prove.F7.LoopC
import ConLecheX86.F2.Models.Head.Counts
import ConLecheX86.Hand.F2.Model2.CopyR

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Link.Head

namespace ConLecheX86.F2.Prove.Head

/-- **The routines of the head machine**, with the walk of `inst_lr` and the question of the counts' table. -/
noncomputable abbrev wmF : EnvV → Bool → KnotH → WmFns := wmC ConLecheX86.F2.Prove.F7.InstLr.lrH askRawM

/-- **The unfolding with a limit**, as `lazy_delta` and `lazy_delta_step` take it. -/
noncomputable def UWm (L2 : Lim2) : ConLecheX86.F2.Prove.F7.Loop.UnfoldM :=
  fun e k fe d lim i => unfoldLimHF2 L2 wmF fe e k (ConLecheX86.F2.Prove.F7.InstLr.lrH fe) d lim i

/-- **The comparison's body.** -/
noncomputable abbrev dqF (L2 : Lim2) : EnvV → Bool → KnotH → Nat → Handle → Handle → RM Bool := defeqBodyWF2 L2 wmF ConLecheX86.F2.Prove.F7.InstLr.lrH

end ConLecheX86.F2.Prove.Head

namespace ConLecheX86.Model

/-- **The bodies of the checker's knot.** -/
noncomputable abbrev knotBodiesF2 (L2 : Lim2) : EnvV → Bodies :=
  fun fe => headBodiesF2 L2 ConLecheX86.F2.Prove.Head.wmF fe (ConLecheX86.F2.Prove.Head.dqF L2 fe)

end ConLecheX86.Model

namespace ConLecheX86.F2.Prove.Head

theorem bodies_infer (L2 : Lim2) (fe : EnvV) : (knotBodiesF2 L2 fe).infer = inferSWBF2 L2 fe ∧ (knotBodiesF2 L2 fe).inferIO = inferIOBF2 fe := ⟨rfl, rfl⟩

/-- `defeq`'s slot: the memo around the comparison's body. -/
theorem bodies_defeq_slot (L2 : Lim2) (fe : EnvV) (f : Nat) (e : Bool) (d : Nat) (a b : Handle) :
    (headKnot L2 wmF (dqF L2) fe (f + 1) e).defeq d a b = memoB fe e (fun d a b => dqF L2 fe e (headKnot L2 wmF (dqF L2) fe f e) d a b) d a b := by
  cases e <;> rfl

end ConLecheX86.F2.Prove.Head
