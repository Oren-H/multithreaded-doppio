module

public import ConLecheX86.F2.Models.Head.DefeqW
public import ConLecheX86.F2.Models.Head.StepULink
public import ConLecheX86.F2.Models.PropIrrelLink

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Link.M3c

variable {P env : Env} {fe : EnvV} {C : EnvV → Bool → KnotH → WmFns} {lr : EnvV → Handle → Handle → Array Handle → RM Handle}

theorem defeqBodyW_spec (henv : EnvWF env) (hpt : ConLecheX86.Link.M3c.FieldOK P env fe) (hC : ∀ eager k, KnotSpec P env fe eager k → CoreOK P env fe eager k C) (hlr : LrRuns P env fe (lr fe))
    (hask : ∀ eager k, KnotSpec P env fe eager k → AskOK P env fe (C fe eager k).askRaw)
    (hlink : ∀ {σ : RState} {n : Handle} {c : CInfoH}, KOKL P env fe σ → fe.base.findH σ.store n = some c → fe.findV σ.store n = some c) :
    ∀ eager k, KnotSpec P env fe eager k → BodySpecV P env fe (defeqBodyW C lr fe eager k) (isDefEqCore .verified eager env) :=
  defeqBodyLB_spec (fun _ _ hk => fun hs ha hb hwa hwb => propIrrelSH_spec hk hs ha hb hwa hwb)
    (fun eager k hk henv => lazyDeltaStepUH_ok (unfoldLimH_ok hk henv (hC eager k hk) hlr (hask eager k hk) hlink) hk henv)
    (fun eager k hk henv => lazyLoopW_ok hk henv hpt (hC eager k hk) hlr (hask eager k hk) hlink) henv

end ConLecheX86.Link.Head
