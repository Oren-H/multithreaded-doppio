module

public import ConLecheX86.M3a.SubstL
public import ConLecheX86.M3a.IotaOpsLinkA
public import ConLecheX86.M3a.LevelInstLink

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

variable {P env : Env} {fe : EnvV}

theorem Red.substLH_runsA {s₀ : RState} {ks us : List Handle} {u : Handle} {KS : List Name}
    {US : List Level} {U : Level} (hs : KOKL P env fe s₀) (hks : s₀.store.decNs ks = some KS)
    (hus : s₀.store.decLs us = some US) (hu : s₀.store.decodeL u = some U) :
    RunsA P env fe s₀ (Red.substLH ks us u)
      (fun st h => st.decodeL h = some (U.subst KS US)) :=
  iops_runW_runs hs (fun h' st' hrun =>
    substLW_spec U u s₀.store h' st' hs.wf (namesDec_of_mapM hks)
      (by rw [iops_decodeLList_eq_decLs]; exact hus) hu hrun)

end ConLecheX86.Link
