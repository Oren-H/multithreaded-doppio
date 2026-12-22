module

public import ConLecheX86.F2.Model2.Copy1
public import ConLecheX86.F2.Models.AliasM3

@[expose] public section

namespace ConLecheX86.Link.M3c
open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link Std.WP
open scoped Lean.Order

variable {P env : Env} {fe : EnvV} {s₀ : RState}

namespace WhnfL

/-- `M3c.WhnfL.mkNatLitMk_runs` at the second form. -/
theorem mkNatLitMk_runsF2 (n : Nat) (hs : KOKL P env fe s₀) :
    Runs P env fe s₀ (mkNatLitHMkF2 n) (fun st h => st.decodeE h = some (.lit (.natVal n))) := by
  intro r s' hr
  unfold mkNatLitHMkF2 mkEMkF2 at hr
  obtain ⟨st', hi, rfl⟩ := liftW_ok.mp hr
  obtain ⟨-, hX, hd⟩ := mkNatLitC2_spec hs.wf hi
  exact ⟨hs.grow (internC2_spec (v := .e (.natLit n)) hs.wf trivial hi).1
    (Kept.intern_growsC2 (v := .e (.natLit n)) hs.wf trivial hi), hX, hd⟩

end WhnfL

end ConLecheX86.Link.M3c
