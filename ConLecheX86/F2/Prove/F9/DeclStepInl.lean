import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.M4a.Real
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy3
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.DeclStepInl

open Kraken.X64

namespace ConLecheX86.F2.Prove.Cap16.Inl
open_if_ns ConLecheX86.Prove.Cap16.Inl
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms

variable {C : CoreI} {K : ColdI C}

theorem propM_inl {cvF2 : CValH} {σ σ' : DS C} (h : propMF2 C cvF2 σ = .ok ((), σ')) : σ'.inl = σ.inl := by
  unfold propMF2 at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; rfl)

end ConLecheX86.F2.Prove.Cap16.Inl
