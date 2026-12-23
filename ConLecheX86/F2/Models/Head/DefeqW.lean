module

public import ConLecheX86.F2.Models.Head.UnfoldLim
public import ConLecheX86.F2.Models.Head.StepU
public import ConLecheX86.F2.Models.PropIrrel

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c

/-- **The comparison's body.** -/
def defeqBodyW (C : EnvV → Bool → KnotH → WmFns) (lr : EnvV → Handle → Handle → Array Handle → RM Handle) (fe : EnvV) : Bool → KnotH → Nat → Handle → Handle → RM Bool :=
  defeqBodyLB (fun _ k => propIrrelSH k fe) (fun eager k => lazyDeltaStepUH eager k fe (unfoldLimH C fe eager k (lr fe))) (fun eager k => lazyLoopW C fe eager k lr) fe

end ConLecheX86.Link.Head
