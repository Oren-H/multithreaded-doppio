import ConLecheX86.M3a.Iota
import ConLecheX86.M3a.Shared
import ConLecheX86.M3a.IotaRead
import ConLecheX86.M3b.Runs
import ConLecheX86.Prove.F7.KZero
import ConLecheX86.Prove.F7.FormerSortLoop

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.Prove.F7.FnzModel

/-! ## The pure walk `Red.piResultS` -/

/-- **One step of the ∀ walk**: at a `forallE` node the walk goes to the body. Under `Store.WF` the body is a
smaller handle, so the definition's `if b < h` never stops the walk. -/
theorem piResultS_pi {st : Store} (hwf : st.WF) {h dom b : Handle}
    (hv : st.viewE? h = some (.forallE dom b)) :
    Red.piResultS st h = Red.piResultS st b := by
  have hlt : b < h := (FormerSortLoop.forall_kids2 hwf hv).2.1
  rw [Red.piResultS]
  simp [hv, hlt]

/-- **The walk's exit**: a node that is there and is not a `forallE` is the walk's answer. -/
theorem piResultS_stop {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hne : ∀ a b, v ≠ .forallE a b) : Red.piResultS st h = some h := by
  rw [Red.piResultS]
  cases v with
  | forallE a b => exact absurd rfl (hne a b)
  | _ => simp only [hv]

/-! ## The reader `formerResSortH` -/

/-- **The walk ends at a sort**: `formerResSortH` answers its level handle and keeps the state. -/
theorem formerResSort_sort {σ : RState} {ty r s : Handle}
    (hp : Red.piResultS σ.store ty = some r) (hv : σ.store.viewE? r = some (.sort s)) :
    formerResSortH ty σ = .ok (some s, σ) := by
  unfold formerResSortH
  rm_simp [Red.readS, hp, Red.view, hv]

/-- **The walk ends at something else**: `formerResSortH` answers `none` and keeps the state. -/
theorem formerResSort_other {σ : RState} {ty r : Handle} {v : NodeE}
    (hp : Red.piResultS σ.store ty = some r) (hv : σ.store.viewE? r = some v)
    (hne : ∀ u, v ≠ .sort u) : formerResSortH ty σ = .ok (none, σ) := by
  unfold formerResSortH
  cases v with
  | sort u => exact absurd rfl (hne u)
  | _ => rm_simp [Red.readS, hp, Red.view, hv]

/-! ## `formerNeverZeroH`, one arm at a time -/

/-- **The stored-sort arm**: the stored type already ends in a sort, so the model substitutes the comparand
levels into it and answers its zero-ness. -/
theorem m_sort_arm {fe : EnvV} {eager : Bool} {k : KnotH} {cvT : CValH} {caps : IndCapsH}
    {us : List Handle} {σ σ1 : RState} {s s' : Handle} {l : Level}
    (h1 : formerResSortH cvT.type σ = .ok (some s, σ))
    (h2 : Red.substLH cvT.lps us s σ = .ok (s', σ1))
    (h3 : σ1.store.decodeL s' = some l) :
    formerNeverZeroH fe eager k cvT caps us σ = .ok ((Level.zeronessOf l).isNever, σ1) := by
  rw [formerNeverZeroH]
  rm_simp [h1, h2, zeronessNeverD_ok h3]

/-- **The walk arm, answered**: the stored type does not end in a sort, so the model instantiates its level
parameters and runs `formerSortLoopH` over the family's parameters and indices; a `some` is the level whose
zero-ness is the answer. -/
theorem m_walk_arm_some {fe : EnvV} {eager : Bool} {k : KnotH} {cvT : CValH} {caps : IndCapsH}
    {us : List Handle} {σ σ1 σ2 : RState} {ty s : Handle} {l : Level}
    (h1 : formerResSortH cvT.type σ = .ok (none, σ))
    (h2 : Red.instLPH cvT.lps us cvT.type σ = .ok (ty, σ1))
    (h3 : formerSortLoopH k 0 (caps.nparams + caps.nIdx) ty σ1 = .ok (some s, σ2))
    (h4 : σ2.store.decodeL s = some l) :
    formerNeverZeroH fe eager k cvT caps us σ = .ok ((Level.zeronessOf l).isNever, σ2) := by
  rw [formerNeverZeroH]
  rm_simp [h1, h2, h3, zeronessNeverD_ok h4]

/-- **The walk arm, unanswered**: `formerSortLoopH` gives up, and the model answers `false`. -/
theorem m_walk_arm_none {fe : EnvV} {eager : Bool} {k : KnotH} {cvT : CValH} {caps : IndCapsH}
    {us : List Handle} {σ σ1 σ2 : RState} {ty : Handle}
    (h1 : formerResSortH cvT.type σ = .ok (none, σ))
    (h2 : Red.instLPH cvT.lps us cvT.type σ = .ok (ty, σ1))
    (h3 : formerSortLoopH k 0 (caps.nparams + caps.nIdx) ty σ1 = .ok (none, σ2)) :
    formerNeverZeroH fe eager k cvT caps us σ = .ok (false, σ2) := by
  rw [formerNeverZeroH]
  rm_simp [h1, h2, h3]

/-! ## The walk ends somewhere, from `Store.WF` alone -/

/-- **The walk started at a live node ends at a live node.** By strong induction on the handle: the `forallE`
step goes to a strictly smaller, still live handle (`FormerSortLoop.forall_kids2`). -/
theorem piResultS_live {st : Store} (hwf : st.WF) (h : Handle) (hl : LiveE st h) :
    ∃ r, Red.piResultS st h = some r ∧ LiveE st r := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
    cases v with
    | forallE dom b =>
      obtain ⟨-, hlt, -, hlb⟩ := FormerSortLoop.forall_kids2 hwf hv
      obtain ⟨r, hr, hlr⟩ := ih b hlt hlb
      exact ⟨r, by rw [piResultS_pi hwf hv]; exact hr, hlr⟩
    | _ =>
      exact ⟨h, piResultS_stop hv (by intro a b; simp), hl⟩

/-- **The node the walk stops at decodes**: if the stored type decodes and the store is `WF`, the walk answers a
handle that decodes. No fact beyond `Store.WF` is needed, so the region proof carries no extra hypothesis. -/
theorem piResult_decodes {st : Store} (hwf : st.WF) {h : Handle} (hd : (st.decodeE h).isSome) :
    ∃ r, Red.piResultS st h = some r ∧ (st.decodeE r).isSome := by
  obtain ⟨r, hr, hlr⟩ := piResultS_live hwf h (FormerSortLoop.live_of_decode hd)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hlr
  exact ⟨r, hr, ConLecheX86.Link.decodeE_isSome_of_view hwf hv⟩

end ConLecheX86.Prove.F7.FnzModel

namespace ConLecheX86.Prove.F7

export FnzModel (piResultS_pi piResultS_stop formerResSort_sort formerResSort_other m_sort_arm
  m_walk_arm_some m_walk_arm_none piResultS_live piResult_decodes)

end ConLecheX86.Prove.F7
