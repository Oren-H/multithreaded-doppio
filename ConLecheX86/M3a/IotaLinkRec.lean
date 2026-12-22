module

public import ConLecheX86.M3a.IotaLinkMajor
public import ConLecheX86.M3a.IotaLinkShared
public import ConLecheX86.M3a.IotaRecLink

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

variable {P env : Env} {fe : EnvV} {eager : Bool} {k : KnotH}

/-! ## The ι step -/

theorem iotaRecH_sim (henv : EnvWF env) (hk : KnotSpec P env fe eager k) {d : Nat}
    {c us : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool} {rules : List RecRuleH}
    {args : Array Handle} {cN : Name} {usL : List Level} {argsE : List Expr} {s₀ : RState}
    (hs : KOKL P env fe s₀) (hfc : fe.findV s₀.store c = some (.recInfo cv mI rP isK rules))
    (hc : s₀.store.decodeN c = some cN) (hus : s₀.store.decodeLs us = some usL)
    (hlvl : usL.length = cv.lps.length) (hn : mI + 1 ≤ args.size)
    (hargs : DecL s₀.store args.toList argsE) (hw : AllWSc d argsE) :
    RunsA P env fe s₀ (iotaRecH fe eager k d c us cv mI rP isK rules args)
      (fun st o => ∃ oE, SimOE d st o oE ∧
        iotaRec .verified (pureFns .verified eager env) env d
          (Expr.mkAppN (.const cN usL) (argsE.take (mI + 1))) = .ok oE) :=
  IotaRec.runsA_iff.mpr (IotaRec.iotaRecH_runs henv hk hs hfc hc hus hlvl hn hargs hw)

theorem iotaRecAtH_sim (henv : EnvWF env) (hk : KnotSpec P env fe eager k) {d : Nat} {e : Handle}
    {eE : Expr} {s₀ : RState} (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some eE)
    (hw : Expr.WScoped d eE) :
    RunsA P env fe s₀ (iotaRecAtH fe eager k d e)
      (fun st o => ∃ oE, SimOE d st o oE ∧
        match eE.getAppFn with
        | .const c us =>
          match env.find? c with
          | some (.recInfo cv mI _ _ _) =>
            if eE.getAppArgs.length = mI + 1 ∧ us.length = cv.levelParams.length then
              iotaRec .verified (pureFns .verified eager env) env d eE = .ok oE
            else oE = none
          | _ => oE = none
        | _ => oE = none) :=
  IotaRec.runsA_iff.mpr (IotaRec.iotaRecAtH_runs henv hk hs he hw)

end ConLecheX86.Link
