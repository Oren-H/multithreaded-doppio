import ConLecheX86.F2.Prove.F7.Infer.Frame
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.Infer.ProjModel

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.Infer.Body.Proj
open_if_ns ConLecheX86.Prove.F7.Infer.Body.Proj
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

/-! ## Monad steps -/

/-! ## The guard on the io view -/

set_option smartUnfolding false in
/-- The guard reads only the io slot and `whnf` (`checkGuardRowsH`, `formerSortLoopH`): the same on the io view. -/
theorem guard_io (k : KnotH) (fe : EnvV) (D : Nat) (en : ProjEntryH) (us : Handle) :
    checkProjGuardHF2 k.ioView fe D en us = checkProjGuardHF2 k fe D en us := rfl

/-! ## The clause -/

/-- **The successful run of the `.proj` clause**, cut at the text's calls. -/
theorem inferProjH_ok {k : KnotH} {fe : EnvV} {d : Nat} {sn : Handle} {i : Nat} {pe : Handle}
    {σ0 σ1 σ2 σ3 σ4 σ5 : RState} {tpe te hh T us b v : Handle} {en : ProjEntryH} {targs : List Handle}
    (h1 : k.infer d pe σ0 = .ok (tpe, σ1)) (h2 : k.whnf d tpe σ1 = .ok (te, σ2))
    (h3 : Red.appFnS σ2.store te = some hh) (h4 : σ2.store.viewE? hh = some (.const T us))
    (h5 : fe.findProjV σ2.store T i = some en) (h6 : Red.appArgsAccS σ2.store te [] = some targs)
    (h7 : T = sn) (h8 : targs.length = en.numParams) (h9 : σ2.store.lsLen? us = some en.levelParams.length)
    (hg : checkProjGuardHF2 k fe d en us σ2 = .ok ((), σ3))
    (hb : instLevelParamsHF2 en.levelParams us en.body σ3 = .ok (b, σ4))
    (hr : (instListRevHF2 b (targs.toArray.push pe) : RM Handle) σ4 = .ok (v, σ5)) :
    inferProjHF2 k fe d sn i pe σ0 = .ok (v, σ5) := by
  refine (F7.RM.bind_ok h1).trans ?_
  refine (F7.RM.bind_ok h2).trans ?_
  refine (F7.RM.bind_ok (ConLecheX86.Prove.F7.Infer.Body.Proj.readS_ok' (f := (Red.appFnS · te)) h3)).trans ?_
  refine (F7.RM.bind_ok (ConLecheX86.Prove.F7.Infer.Body.Proj.viewE_ok' h4)).trans ?_
  refine (F7.RM.bind_ok (ConLecheX86.Prove.F7.Infer.Body.Proj.findProjC_ok' fe T i σ2)).trans ?_
  rw [h5]
  refine (F7.RM.bind_ok (ConLecheX86.Prove.F7.Infer.Body.Proj.readS_ok' (f := (Red.appArgsAccS · te [])) h6)).trans ?_
  subst h7
  simp only [beq_self_eq_true, h8, eq_self_iff_true, ↓reduceIte]
  refine (F7.RM.bind_ok (ConLecheX86.Prove.F7.Infer.Body.Proj.lsLen_ok' h9)).trans ?_
  rw [if_pos rfl]
  refine (F7.RM.bind_ok hg).trans ?_
  exact (F7.RM.bind_ok hb).trans hr

theorem bodyM_proj (L : Lim2) (K : EnvV → Nat → Bool → KnotH) (n : Nat) (x : HFD) (fe : EnvV) (e : Bool) (σ : RState)
    {sn : Handle} {i : Nat} {pe : Handle} (hv : σ.store.viewE? x.i = some (.proj sn i pe)) :
    bodyM L K n x fe e σ = inferProjHF2 (if x.f then (K fe n e).ioView else K fe n e) fe x.d sn i pe σ := by
  rw [bodyM_other hv (by simp [tagOf])]
  obtain ⟨xi, xf, xd⟩ := x
  cases xf
  · show inferBodySHF2 (probeU fe e .infer) (K fe n e) fe xd xi σ = _
    exact (F7.RM.bind_ok (ConLecheX86.Prove.F7.Infer.Body.Proj.viewE_ok' hv)).trans rfl
  · show inferBodyIOHF2 (K fe n e) fe xd xi σ = _
    refine (F7.RM.bind_ok (ConLecheX86.Prove.F7.Infer.Body.Proj.viewE_ok' hv)).trans ?_
    exact (F7.RM.bind_ok (ConLecheX86.Prove.F7.Infer.Body.Proj.viewE_ok' hv)).trans rfl

/-! ## The spine readers -/

/-! ## Live nodes from a well-formed store -/

end ConLecheX86.F2.Prove.F7.Infer.Body.Proj
