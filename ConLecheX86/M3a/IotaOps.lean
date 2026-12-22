module

public import ConLecheX86.M3a.IotaRead
public import ConLecheX86.M3a.RM
public import ConLecheX86.M3a.LevelInst
public import ConLecheX86.M3a.Spine

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

namespace Red

/-- con-leche `instLevelParamsM ks us e` (`ks` name handles, `us` level handles): the walk
`instLPW`. -/
def instLPH (ks us : List Handle) (e : Handle) : RM Handle :=
  runW (fun st => instLPW memoAlways st ks us e)

/-- con-leche `substLevelTreesM ks us ls` = `ls.map (Level.subst ks us)`: the walk `substLsW`. -/
def substLsH (ks us ls : List Handle) : RM (List Handle) :=
  runW (fun st => substLsW ks us st ls)

/-- con-leche `instSpineM args t e` = `Expr.instSpineC args t e`: the walk `instSpineW`. -/
def instSpineH (args : List Handle) (t : Nat) (e : Handle) : RM Handle :=
  runW (fun st => instSpineW memoAlways st args t e)

/-- con-leche `piResidualM e args` = `Expr.piResidual e args`: the walk `piResidualW`. -/
def piResidualH (e : Handle) (args : List Handle) : RM (Option Handle) :=
  runW (fun st => piResidualW memoAlways st e args)

end Red

end ConLecheX86.Model
