import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Prove.F11.DgenMajors
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.DgenMajors

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Link.Ind.Facts

namespace ConLecheX86.F2.Prove.F11.Dgen

variable {σ : Type} [IndCtx σ]

/-- **The pre-pass's run out of the classes' run**: an accepting `checkBlockClasses` ran `classRead` at the
block's own `nP` and recursor records and got the very `ClassRead` it hands out. -/
theorem classRead_run_of_classes {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape}
    {params : List Handle} {rd : ClassRead} {ms : List TargetMajor} {s s' : σ}
    (h : (checkBlockClassesF2 (σ := σ) mode fe p params) s = .ok ((rd, ms), s')) :
    ∃ s1, (classReadF2 (σ := σ) p fe p.nP p.recs) s = .ok (some rd, s1) := by
  simp only [checkBlockClassesF2] at h
  obtain ⟨o, s1, h1, h2⟩ := ExprOpsAux.bind_ok h
  cases o with
  | none => exact absurd h2 (fun hc => ExprOpsAux.fail_ok hc)
  | some rd' =>
    dsimp only at h2
    obtain ⟨keys, s2, -, h3⟩ := ExprOpsAux.bind_ok h2
    obtain ⟨ms', s3, -, h4⟩ := ExprOpsAux.bind_ok h3
    split at h4
    · obtain ⟨he, -⟩ := ExprOpsAux.pure_ok h4
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact ⟨s1, h1⟩
    · exact absurd h4 (fun hc => ExprOpsAux.fail_ok hc)

end ConLecheX86.F2.Prove.F11.Dgen
