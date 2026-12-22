module

public import ConLecheX86.M3a.RM
public import ConLecheX86.M3a.LevelInst

@[expose] public section

namespace ConLecheX86.Model

/-- `e.instantiateLevelParams ks us` on handles: `ks` the
parameter-name handles, `us` a level-list node; the walk `instLPW` with the memo at every node past the
cutoff (any policy gives the same value, `instLPW_spec`). -/
def instLevelParamsH (ks : List Handle) (us e : Handle) : RM Handle := do
  let usL ← Red.lsView us
  Red.runW (fun st => instLPW memoAlways st ks usL e)

end ConLecheX86.Model
