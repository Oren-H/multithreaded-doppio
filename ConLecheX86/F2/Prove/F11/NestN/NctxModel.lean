-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.F2.Prove.F11.NestN.NctxForms
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestN.NctxCode
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.NestN.Nctx
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.NestN ConLecheX86.Prove.F11.NestN.Nctx

/-- The walk's context `p.nestCtx fvs` builds with the level list `lvls`. -/
def ctxOf (p : BlockShape) (fvs : List Handle) (lvls : Handle) : NestCtx :=
  { names := p.memberNames, lps := p.lps, nP := p.nP, nIdxs := p.nIdxs, params := fvs, sort := p.resSort,
    formers := p.formers, lvls := lvls, bound := p.boundedProp }

variable {σ : Type} [IndCtx σ]

/-- **The run of `blockNestCtx p`** from the runs of its three store steps. -/
theorem blockNestCtx_ok {p : BlockShape} {cv : CValH} {rest : List CValH} (hf : p.formers = cv :: rest)
    {s0 s1 s2 s3 : σ} {fvs : List Handle} {r lvls : Handle} {hs : List Handle}
    (h1 : (openPisAtFvarsFF2 p.nP cv.type 0 : AM σ _) s0 = .ok (some (fvs, r), s1))
    (h2 : (paramLevelsMkF2 p.lps : AM σ Handle) s1 = .ok (lvls, s2))
    (h3 : (nestHolesF2 (ctxOf p fvs lvls) : AM σ _) s2 = .ok (some hs, s3)) :
    (blockNestCtxMkF2 p : AM σ _) s0 = .ok ((ctxOf p fvs lvls, hs), s3) := by
  unfold blockNestCtxMkF2
  rw [hf]
  simp only [bind, StateT.bind, h1, unwrapOr, pure, StateT.pure, Except.bind, BlockShape.nestCtxMkF2]
  simp only [Except.pure]
  rw [h2]
  dsimp only [Except.pure]
  unfold ctxOf at h3
  rw [h3]
  rfl

end ConLecheX86.F2.Prove.F11.NestN.Nctx
