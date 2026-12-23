import ConLecheX86.Prove.F11.G4.P5Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.G4.P5
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P5

section
variable {σ : Type} [IndCtx σ]

/-- `mkAppNF2` over a list with one more argument at the end: the application to the shorter list, then one
`app` node. -/
theorem mkAppN_snoc (f t : Handle) (xs : List Handle) :
    (mkAppNF2 f (xs ++ [t]) : AM σ Handle) = (do let a ← mkAppNF2 f xs; internEF2 (.app a t)) := by
  induction xs generalizing f with
  | nil => simp only [List.nil_append, mkAppNF2, pure_bind, bind_pure]
  | cons x xs ih => simp only [List.cons_append, mkAppNF2, ih, bind_assoc]

/-- The generator's binder is `classBinder`. -/
theorem binder_eq (g : ClassGen) : (g.binder : Handle → AM σ Handle) = classBinder := rfl

end

/-- **The model's run, some branch**: from the steps' answers in the text's order. -/
theorem grt_run_some {σ : Type} [IndCtx σ] (g : ClassGen) (c : Nat) {s0 s1 s2 s3 s4 s5 s6 s7 : σ}
    {ci : TargetMajor} {ifs ibs : List Handle} {maj t mv a1 body r : Handle}
    (h0 : (targetMajorAtF2 g.cls c : AM σ _) s0 = .ok (ci, s1))
    (h1 : (ConLecheX86.F2.Prove.F11.G4.P2.majorAfter g ci c g.pre.length : AM σ _) s1 = .ok (some (ifs, maj), s2))
    (h2 : (internEF2 (.fvar (g.pre.length + ifs.length) maj) : AM σ _) s2 = .ok (t, s3))
    (h3 : (ifs.mapM classBinder : AM σ _) s3 = .ok (ibs, s3))
    (h4 : (g.motVarF2 c : AM σ _) s3 = .ok (mv, s4))
    (h5 : (mkAppNF2 mv ifs : AM σ _) s4 = .ok (a1, s5))
    (h6 : (internEF2 (.app a1 t) : AM σ _) s5 = .ok (body, s6))
    (h7 : (closeTelescopeF2 (g.pre ++ ibs ++ [maj]) 0 body : AM σ _) s6 = .ok (r, s7)) :
    (classGenRecTyF2 g c : AM σ _) s0 = .ok (some r, s7) := by
  simp only [classGenRecTyF2, ConLecheX86.F2.Prove.F11.G4.P2.major_eq, binder_eq, mkAppN_snoc]
  simp only [bind, StateT.bind, h0, h1, h2, h3, h4, h5, h6, h7, pure, StateT.pure, Except.bind, Except.pure]

/-- **The model's run, none branch**: the major is none. -/
theorem grt_run_none {σ : Type} [IndCtx σ] (g : ClassGen) (c : Nat) {s0 s1 s2 : σ} {ci : TargetMajor}
    (h0 : (targetMajorAtF2 g.cls c : AM σ _) s0 = .ok (ci, s1))
    (h1 : (ConLecheX86.F2.Prove.F11.G4.P2.majorAfter g ci c g.pre.length : AM σ _) s1 = .ok (none, s2)) :
    (classGenRecTyF2 g c : AM σ _) s0 = .ok (none, s2) := by
  simp only [classGenRecTyF2, ConLecheX86.F2.Prove.F11.G4.P2.major_eq]
  simp only [bind, StateT.bind, h0, h1, pure, StateT.pure, Except.bind, Except.pure]

end ConLecheX86.F2.Prove.F11.G4.P5
