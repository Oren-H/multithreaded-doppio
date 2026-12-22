module

public import ConLecheX86.M3c.Link.Base
public import ConLecheX86.M3a.IotaLinkRec

@[expose] public section

namespace ConLecheX86.Link.M3c

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link Std.WP
open scoped Lean.Order

variable {P env : Env} {fe : EnvV}

/-- M3a's `iotaRecAtH` is con-leche's `iotaRec` at the verified
mode: from M3a's `iotaRecAtH_sim` (under the guard) and `iotaRec_ok_none` (outside it). -/
theorem iotaRecAtH_spec {eager : Bool} {k : KnotH} (hk : KnotSpec P env fe eager k) {s₀ : RState}
    {d : Nat} {e : H} {E : Expr} (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E)
    (hw : Expr.WScoped d E) (henv : EnvWF env := by assumption) :
    Step P env fe s₀ (iotaRecAtH fe eager k d e) (fun o st =>
      ∃ o', iotaRec .verified (R eager env) env d E = .ok o' ∧ OptSim d st o o') := by
  refine step_iff_run.mpr fun r s' hr => ?_
  obtain ⟨hk', hx, oE, hsim, hq⟩ := iotaRecAtH_sim henv hk hs he hw r s' hr
  refine ⟨hk', hx, oE, ?_, ?_⟩
  · revert hq
    split
    · rename_i c us hfn
      split
      · rename_i cv mI rP isK rules hfc
        split
        · exact id
        · rename_i hng
          intro hq; subst hq
          exact iotaRec_ok_none fun c' us' hfn' cv' mI' rP' isK' rules' hfc' hg => by
            rw [hfn] at hfn'; cases hfn'
            rw [hfc] at hfc'; cases hfc'
            exact hng hg
      · rename_i hnr
        intro hq; subst hq
        exact iotaRec_ok_none fun c' us' hfn' cv' mI' rP' isK' rules' hfc' _ => by
          rw [hfn] at hfn'; cases hfn'
          exact hnr cv' mI' rP' isK' rules' hfc'
    · rename_i hnc
      intro hq; subst hq
      exact iotaRec_ok_none fun c' us' hfn' => absurd hfn' (hnc c' us')
  · match r, oE, hsim with
    | none, none, _ => rfl
    | some h, some v, ⟨hd, hwv⟩ => exact ⟨v, hd, rfl, hwv⟩

end ConLecheX86.Link.M3c
