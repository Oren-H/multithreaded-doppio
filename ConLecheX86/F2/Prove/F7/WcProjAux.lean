import ConLecheX86.F2.Prove.F7.WcR2
import ConLecheX86.Prove.F7.WcProjAux

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLeche

set_option linter.unusedSimpArgs false

namespace ConLecheX86.F2.Prove.F7.WhnfCore.ProjAux

open_if_ns ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore
open ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.WhnfCore
open ConLecheX86.Hand.Model.ProjLazy
open ConLecheX86.Link.Head (whnfCoreLoopWF2 whnfCoreStepWF2 wmProjHF2 wmPm WmFns)

section ModelProj
variable {L : WcL} {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {c : Bool} {mf : Nat} {P : List Handle}
  {cur : Handle} {σ : RState}

theorem proj_hit {sn i pe : Nat} (hv : σ.store.viewE? cur = some (.proj sn i pe)) (hc : c = false)
    {σ0 : RState} {r : Handle} (hp : probeU fe e .whnfCore cur σ = .ok (some r, σ0)) :
    whnfCoreLoopWF2 L.lim L.C fe e k d c (mf + 1) P cur σ = finH L fe e c P r σ0 := by
  subst hc
  rw [loop_proj hv]
  simp [hp, bind, StateT.bind, Pure.pure, StateT.pure, Except.pure, Except.bind]

/-- Full mode, a miss, the one-delta lazy projection answers a field: the loop goes on at the field. -/
theorem proj_lazy_some {sn i pe : Nat} (hv : σ.store.viewE? cur = some (.proj sn i pe)) (hc : c = false)
    {σ0 σ1 : RState} {f : Handle} (hp : probeU fe e .whnfCore cur σ = .ok (none, σ0))
    (hl : wmProjHF2 L.lim (wmPm L.C fe e k d) pe sn i σ0 = .ok (some f, σ1)) :
    whnfCoreLoopWF2 L.lim L.C fe e k d c (mf + 1) P cur σ =
      whnfCoreLoopWF2 L.lim L.C fe e k d c mf (pushKey (!c) cur P) f σ1 := by
  subst hc
  rw [loop_proj hv]
  simp [hp, hl, contK, bind, StateT.bind, Pure.pure, StateT.pure, Except.pure, Except.bind]

theorem proj_full_some {sn i pe : Nat} (hv : σ.store.viewE? cur = some (.proj sn i pe)) (hc : c = false)
    {σ0 σ0' σ1 σ2 : RState} {cc m' : Handle} (hp : probeU fe e .whnfCore cur σ = .ok (none, σ0))
    (hl : wmProjHF2 L.lim (wmPm L.C fe e k d) pe sn i σ0 = .ok (none, σ0'))
    (hw : k.whnf d pe σ0' = .ok (cc, σ1)) (hr : reduceProjCoreHF2 fe sn i cc σ1 = .ok (some m', σ2)) :
    whnfCoreLoopWF2 L.lim L.C fe e k d c (mf + 1) P cur σ =
      whnfCoreLoopWF2 L.lim L.C fe e k d c mf (pushKey (!c) cur P) m' σ2 := by
  subst hc
  rw [loop_proj hv]
  simp [hp, hl, hw, hr, contK, bind, StateT.bind, Pure.pure, StateT.pure, Except.pure, Except.bind]

theorem proj_full_none {sn i pe : Nat} (hv : σ.store.viewE? cur = some (.proj sn i pe)) (hc : c = false)
    {σ0 σ0' σ1 σ2 : RState} {cc : Handle} (hp : probeU fe e .whnfCore cur σ = .ok (none, σ0))
    (hl : wmProjHF2 L.lim (wmPm L.C fe e k d) pe sn i σ0 = .ok (none, σ0'))
    (hw : k.whnf d pe σ0' = .ok (cc, σ1)) (hr : reduceProjCoreHF2 fe sn i cc σ1 = .ok (none, σ2)) :
    whnfCoreLoopWF2 L.lim L.C fe e k d c (mf + 1) P cur σ = finH L fe e c (cur :: P) cur σ2 := by
  subst hc
  rw [loop_proj hv]
  simp [hp, hl, hw, hr, contK, finH, pushKey, bind, StateT.bind, Pure.pure, StateT.pure, Except.pure, Except.bind]

theorem proj_cheap_some {sn i pe : Nat} (hv : σ.store.viewE? cur = some (.proj sn i pe)) (hc : c = true)
    {σ1 σ2 : RState} {cc m' : Handle} (hw : k.whnfCore true d pe σ = .ok (cc, σ1))
    (hr : reduceProjCoreHF2 fe sn i cc σ1 = .ok (some m', σ2)) :
    whnfCoreLoopWF2 L.lim L.C fe e k d c (mf + 1) P cur σ =
      whnfCoreLoopWF2 L.lim L.C fe e k d c mf (pushKey (!c) cur P) m' σ2 := by
  subst hc
  rw [loop_proj hv]
  simp [hw, hr, contK, bind, StateT.bind, Pure.pure, StateT.pure, Except.pure, Except.bind]

theorem proj_cheap_none {sn i pe : Nat} (hv : σ.store.viewE? cur = some (.proj sn i pe)) (hc : c = true)
    {σ1 σ2 : RState} {cc : Handle} (hw : k.whnfCore true d pe σ = .ok (cc, σ1))
    (hr : reduceProjCoreHF2 fe sn i cc σ1 = .ok (none, σ2)) :
    whnfCoreLoopWF2 L.lim L.C fe e k d c (mf + 1) P cur σ = finH L fe e c P cur σ2 := by
  subst hc
  rw [loop_proj hv]
  simp [hw, hr, contK, finH, pushKey, bind, StateT.bind, Pure.pure, StateT.pure, Except.pure, Except.bind]

end ModelProj

end ConLecheX86.F2.Prove.F7.WhnfCore.ProjAux
