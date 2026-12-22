module

public import ConLecheX86.M3a.IotaOpsLinkA
public import ConLecheX86.M3a.RMLink

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

variable {P env : Env} {fe : EnvV}

theorem Red.instLPH_runs {s₀ : RState} {ks us : List Handle} {e : Handle} {KS : List Name}
    {US : List Level} {E : Expr} (hs : KOKL P env fe s₀) (hks : s₀.store.decNs ks = some KS)
    (hus : s₀.store.decLs us = some US) (he : s₀.store.decodeE e = some E) :
    Runs P env fe s₀ (Red.instLPH ks us e)
      (fun st h => st.decodeE h = some (E.instantiateLevelParams KS US)) :=
  Red.instLPH_runsA hs hks hus he

theorem Red.substLsH_runs {s₀ : RState} {ks us ls : List Handle} {KS : List Name}
    {US LS : List Level} (hs : KOKL P env fe s₀) (hks : s₀.store.decNs ks = some KS)
    (hus : s₀.store.decLs us = some US) (hls : s₀.store.decLs ls = some LS) :
    Runs P env fe s₀ (Red.substLsH ks us ls)
      (fun st hs => st.decLs hs = some (LS.map (Level.subst KS US))) :=
  Red.substLsH_runsA hs hks hus hls

theorem Red.instSpineH_runs {s₀ : RState} {args : List Handle} {t : Nat} {e : Handle}
    {argsE : List Expr} {E : Expr} (hs : KOKL P env fe s₀)
    (ha : s₀.store.decEs args = some argsE) (he : s₀.store.decodeE e = some E) :
    Runs P env fe s₀ (Red.instSpineH args t e)
      (fun st h => st.decodeE h = some (Expr.instSpineC argsE t E)) :=
  Red.instSpineH_runsA hs ha he

theorem Red.piResidualH_runs {s₀ : RState} {e : Handle} {args : List Handle} {E : Expr}
    {argsE : List Expr} (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E)
    (ha : s₀.store.decEs args = some argsE) :
    Runs P env fe s₀ (Red.piResidualH e args)
      (fun st o => OptRel (fun r R => st.decodeE r = some R) o (Expr.piResidual E argsE)) :=
  Red.piResidualH_runsA hs he ha

theorem instListH_runs_decEs {s₀ : RState} {e : Handle} {vs : List Handle} {d : Nat} {E : Expr}
    {vsE : List Expr} (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E)
    (hv : s₀.store.decEs vs = some vsE) :
    Runs P env fe s₀ (instListH e vs d)
      (fun st h => st.decodeE h = some (E.instantiateList vsE d)) := by
  have h := instListH_runs' (d := d) hs he hv
  rwa [Expr.instantiateListC_spec] at h

end ConLecheX86.Link
