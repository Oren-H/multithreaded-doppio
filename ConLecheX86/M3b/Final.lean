module

public import ConLecheX86.M3b.InferLink
public import ConLecheX86.M3a.RMLink
public import ConLecheX86.M3a.FormerLink
public import ConLecheX86.M3b.ProjGuardLink

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model Std.WP

variable {P env : Env} {fe : EnvV}

/-- Every field of `IfaceOK`, from M3a's RM-level theorems. -/
theorem ifaceOK_holds : IfaceOK P env fe where
  instListRevH := instListRevH_runs
  abstractRangeH := abstractRangeH_runs
  abstract1H := abstract1H_runs
  inst1H := inst1H_runs
  instLevelParamsH := instLevelParamsH_runs
  getAppFnH := getAppFnH_runs
  getAppArgsH := getAppArgsH_runs

/-- Every field of `ProjIfaceOK`: M3a's former-sort runs and M3b's own
guard rows. -/
theorem projIfaceOK_holds : ProjIfaceOK P env fe where
  formerResSortH := formerResSortH_runs
  formerSortLoopH := formerSortLoopH_runs
  projGuardRowsH := projGuardRowsH_runs

/-- **L-RED, the full-grade inference arm** (`BodiesOK.infer` for M3b's body): no hypothesis beyond
con-leche's `EnvWF env`. -/
theorem inferB_link (henv : EnvWF env) :
    ∀ eager k, KnotSpec P env fe eager k →
    BodySpec P env fe (inferB fe eager k) (inferTypeCore .verified eager env) :=
  inferB_ok henv ifaceOK_holds projIfaceOK_holds

/-- **L-RED, the io-grade inference arm** (`BodiesOK.inferIO` for M3b's io body). -/
theorem inferIOB_link (henv : EnvWF env) :
    ∀ eager k, KnotSpec P env fe eager k →
    BodySpec P env fe (inferIOB fe eager k) (inferTypeIO .verified eager env) :=
  inferIOB_ok henv ifaceOK_holds projIfaceOK_holds

end ConLecheX86.Link
