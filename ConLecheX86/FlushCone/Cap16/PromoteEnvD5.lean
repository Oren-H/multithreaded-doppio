import ConLecheX86.M2.FlushEnv
import ConLecheX86.M1.CapPromoteStmt

namespace ConLecheX86.Prove.Cap16.EnvD5

open ConLecheX86.Model ConLecheX86.Model.Store

variable {st st' : Store} {ρ : Handle → Handle}

theorem d5Env : ∀ (E : EnvT) (st st' : Store) (Z P : Nat) (rho : Handle → Handle) (roots : Handle → Prop),
    (∀ c ∈ E.consts.toList, ∀ x ∈ c.hs, roots x) →
    (∀ t ∈ E.tables.toList, ∀ x ∈ t.hs, roots x) →
    ConLecheX86.Cap16.capPromote_denote st st' Z st'.top rho roots →
    ConLecheX86.Link.Kept.DecKept st st' (fun h => decide (h < P)) →
    (∀ r, roots r → r < Z → r < P) →
    ∀ env, E.decode st = some env → (E.mapH rho).decode st' = some env := by
  intro E st st' Z P rho roots hc ht hD hk hlow env hd
  have hren : ∀ x, roots x → ConLecheX86.Link.Kept.RenAt st st' rho x := by
    intro x hx
    by_cases hZ : Z ≤ x
    · have ag := ((hD x hx).1 hZ).2
      exact ⟨fun y hy => ag.1.trans hy, fun y hy => ag.2.2.2.1.trans hy, fun y hy => ag.2.1.trans hy⟩
    · have hxZ : x < Z := Nat.lt_of_not_le hZ
      exact ConLecheX86.Link.Kept.RenAt.of_kept hk (by simpa using hlow x hx hxZ) ((hD x hx).2 hxZ)
  exact ConLecheX86.Link.Kept.EnvT.decode_ren (fun c h x hx => hren x (hc c h x hx))
    (fun t h x hx => hren x (ht t h x hx)) hd

end ConLecheX86.Prove.Cap16.EnvD5
