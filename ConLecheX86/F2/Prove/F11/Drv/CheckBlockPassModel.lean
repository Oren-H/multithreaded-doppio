-- Follows con-agua (https://github.com/leanprover/con-agua, commit 1dece27ea7fc; Apache License 2.0: LICENSES/con-agua-LICENSE) in part.
import ConLecheX86.F2.Prove.F11.Drv.PassCallees
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.Prove.F11.Drv.CheckBlockPassModel

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.Drv.PassModel
open_if_ns ConLecheX86.Prove.F11.Drv.PassModel
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv

variable {σ : Type} [IndCtx σ]

theorem positivity_eq (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (ctx : NestCtx)
    (holes : List Handle) :
    (checkBlockPositivityAtF2 mode fe ctx holes p : AM σ _) =
      ConLecheX86.F2.Prove.F11.Drv.posAt mode fe p ctx holes := by
  unfold checkBlockPositivityAtF2 ConLecheX86.F2.Prove.F11.Drv.posAt
  rfl

theorem pass_run (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (isRec : Bool)
    {s0 s1 s2 s3 s4 s5 s6 s7 : σ} {fe1 : EnvV} {p1 : BlockShape} {ctx : NestCtx} {holes : List Handle}
    {rd : ClassRead} {ms : List TargetMajor} {outs : List (List (List NestFieldKind × Handle))} {ns ns' : NestState}
    {seeds : List (NestKey × Nat)}
    (h1 : checkBlockIndsF2 mode fe p isRec s0 = .ok ((fe1, p1), s1))
    (h2 : checkBlockCtorsF2 mode fe1 fe1 p1 p1.members s1 = .ok ((), s2))
    (h3 : blockNestCtxMkF2 p1 s2 = .ok ((ctx, holes), s3))
    (h4 : checkBlockClassesF2 mode fe1 p1 ctx.params s3 = .ok ((rd, ms), s4))
    (h5 : ConLecheX86.F2.Prove.F11.Drv.posAt mode fe1 p1 ctx holes s4 = .ok ((outs, ns), s5))
    (h6 : classSeedsF2 ctx holes ms s5 = .ok (seeds, s6))
    (h7 : nestSeedsF2 mode fe1 ctx seeds ns s6 = .ok (ns', s7)) :
    checkBlockPassOnceF2 mode fe p isRec s0 =
      .ok ({ env1 := fe1, p := p1, kinds := nestOutKinds outs, params := ctx.params, rd := rd, cls := ms,
             tbl := ns'.ctorNfs.toList }, s7) := by
  have hpos : (checkBlockPositivityAtF2 mode fe1 ctx holes p1 : AM σ _) s4 = .ok ((outs, ns), s5) := by
    rw [positivity_eq]
    exact h5
  unfold checkBlockPassOnceF2
  simp only [bind, StateT.bind, Except.bind, h1, h2, h3, h4, hpos, h6, h7, flushCaches, pure, StateT.pure,
    Except.pure]

/-- **`checkBlockInds` changes only the result sort and `isProp`.** -/
theorem inds_shape {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {isRec : Bool} {s0 s1 : σ}
    {fe1 : EnvV} {p1 : BlockShape} (h : checkBlockIndsF2 mode fe p isRec s0 = .ok ((fe1, p1), s1)) :
    ∃ (s : Handle) (b : Bool), p1 = { p with resSort := s, isProp := b } := by
  unfold checkBlockIndsF2 at h
  cases hm : p.members with
  | nil => simp only [hm] at h; exact nomatch h
  | cons ms₀ rest =>
    simp only [hm] at h
    obtain ⟨⟨cvTa, s₀⟩, _, -, h⟩ := ConLecheX86.Prove.F11.Drv.PassModel.bind_ok h
    obtain ⟨_, _, -, h⟩ := ConLecheX86.Prove.F11.Drv.PassModel.bind_ok h
    obtain ⟨_, _, -, h⟩ := ConLecheX86.Prove.F11.Drv.PassModel.bind_ok h
    obtain ⟨p₁, _, hw, h⟩ := ConLecheX86.Prove.F11.Drv.PassModel.bind_ok h
    obtain ⟨_, _, -, h⟩ := ConLecheX86.Prove.F11.Drv.PassModel.bind_ok h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨-, hp⟩, -⟩ := h
    subst hp
    unfold BlockShape.withSortF2 at hw
    obtain ⟨_, _, -, hw⟩ := ConLecheX86.Prove.F11.Drv.PassModel.bind_ok hw
    obtain ⟨eq, _, -, hw⟩ := ConLecheX86.Prove.F11.Drv.PassModel.bind_ok hw
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
    obtain ⟨hw1, -⟩ := hw
    refine ⟨s₀, p₁.isProp, ?_⟩
    rw [← hw1]
    simp only [hm]

end ConLecheX86.F2.Prove.F11.Drv.PassModel
