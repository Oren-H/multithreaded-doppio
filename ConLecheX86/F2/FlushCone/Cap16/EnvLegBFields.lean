import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.FlushCone.Cap16.PromoteEnvD5

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.F2.Prove.Cap16.EnvFields

open ConLecheX86.Prove.F7 (OvlDec WkNames EnvDec IsNameN)

/-- **A name node at a handle whose entry is kept is a name node after.** -/
theorem isNameN_of_node {st st' : Store} {n : Handle} (hn : st'.node? n = st.node? n)
    (h : IsNameN st n) : IsNameN st' n := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v, hn.trans hv⟩

/-- **The well-known names survive a step that keeps the nodes below `P`**, given that every well-known
handle lies below `P`. -/
theorem wkNames_of_keep {st st' : Store} {wk : Wk} {P : Nat} (h : WkNames st wk)
    (hwk : ∀ k : ConLecheX86.Model.WkN, wk.get k < P)
    (hnode : ∀ n : Handle, n < P → st'.node? n = st.node? n) : WkNames st' wk :=
  fun k => isNameN_of_node (hnode _ (hwk k)) (h k)

/-- **The well-known table still decodes after a step that keeps the decodes on `K`**, given that every
well-known handle is in `K`. -/
theorem wkOK_of_decKept {st st' : Store} {wk : Wk} {K : Handle → Bool} (h : WkOK st wk)
    (hk : ConLecheX86.Link.Kept.DecKept st st' K)
    (hwk : ∀ k : ConLecheX86.Model.WkN, K (wk.get k) = true) : WkOK st' wk :=
  fun k => hk.n _ _ (hwk k) (h k)

theorem envDec_mapH {st st' : Store} {fe : EnvV} {Z P : Nat} {rho : Handle → Handle}
    {roots : Handle → Prop}
    (hc : ∀ c ∈ fe.base.consts.toList, ∀ x ∈ c.hs, roots x)
    (ht : ∀ t ∈ fe.base.tables.toList, ∀ x ∈ t.hs, roots x)
    (hD : ConLecheX86.Cap16.capPromote_denote st st' Z st'.top rho roots)
    (hk : ConLecheX86.Link.Kept.DecKept st st' (fun h => decide (h < P)))
    (hlow : ∀ r, roots r → r < Z → r < P)
    (h : EnvDec st fe) : EnvDec st' { fe with base := fe.base.mapH rho } := by
  obtain ⟨env, he⟩ := Option.isSome_iff_exists.mp h
  have hd : (fe.base.mapH rho).decode st' = some env :=
    ConLecheX86.Prove.Cap16.EnvD5.d5Env fe.base st st' Z P rho roots hc ht hD hk hlow env he
  show ((fe.base.mapH rho).decode st').isSome = true
  rw [hd]
  rfl

end ConLecheX86.F2.Prove.Cap16.EnvFields
