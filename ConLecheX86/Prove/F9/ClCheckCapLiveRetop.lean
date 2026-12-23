import ConLecheX86.Prove.F9.ClCheckCapRetopGaps
import ConLecheX86.Prove.F9.FlushInstW

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store
open X86WP (XHost)
open ConLecheX86.Prove.F9.IfaceWhole (St Outer DG RecLiveW RecHandlesW LiveW LiveN LiveE)
open ConLecheX86.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.Prove.F9.ClCheckCap

/-! ## 1. A record that decodes has its handles below the top -/

section Below
variable {st : Store}

theorem lt_top_of_decodeE (hwf : st.WF) {h : Handle} {x : _} (hd : st.decodeE h = some x) : h < st.top := by
  apply Classical.byContradiction
  intro hh
  rw [ConLecheX86.Link.decodeE_none (nodes_none_of_ge hwf hh)] at hd
  cases hd

theorem lt_top_of_decodeL (hwf : st.WF) {h : Handle} {x : _} (hd : st.decodeL h = some x) : h < st.top := by
  apply Classical.byContradiction
  intro hh
  rw [ConLecheX86.Link.decodeL_none (nodes_none_of_ge hwf hh)] at hd
  cases hd

theorem lt_top_of_mapM {γ : Type} {f : Handle → Option γ} (hf : ∀ h y, f h = some y → h < st.top)
    {l : List Handle} {ys : List γ} (hm : l.mapM f = some ys) : ∀ x ∈ l, x < st.top := fun x hx => by
  obtain ⟨y, hy⟩ := ConLecheX86.Link.Kept.mapM_some_mem hm x hx
  exact hf x y hy

theorem cv_below (hwf : st.WF) {cv : CValH} {v : _} (hd : st.decCV cv = some v) : ∀ x ∈ cv.hs, x < st.top := by
  simp only [Store.decCV, Store.decNs, Option.bind_eq_bind, Option.bind_eq_some_iff] at hd
  obtain ⟨n, hn, l, hl, t, ht, _⟩ := hd
  intro x hx
  simp only [CValH.hs, List.mem_cons] at hx
  rcases hx with rfl | rfl | hx
  · exact decodeN_lt_top hwf hn
  · exact lt_top_of_decodeE hwf ht
  · exact lt_top_of_mapM (fun _ _ hy => decodeN_lt_top hwf hy) hl x hx

theorem fire_below (hwf : st.WF) : ∀ {f : RecRuleFireH} {v : _}, st.decFire f = some v → ∀ x ∈ f.hs, x < st.top
  | .plain, _, _ => by simp [RecRuleFireH.hs]
  | .nested lv ps, _, hd => by
    simp only [Store.decFire, Store.decLs, Store.decEs, Option.bind_eq_bind, Option.bind_eq_some_iff] at hd
    obtain ⟨l, hl, e, he, _⟩ := hd
    intro x hx
    simp only [RecRuleFireH.hs, List.mem_append] at hx
    rcases hx with hx | hx
    · exact lt_top_of_mapM (fun _ _ hy => lt_top_of_decodeL hwf hy) hl x hx
    · exact lt_top_of_mapM (fun _ _ hy => lt_top_of_decodeE hwf hy) he x hx
  | .levels lv, _, hd => by
    simp only [Store.decFire, Store.decLs, Option.bind_eq_bind, Option.bind_eq_some_iff] at hd
    obtain ⟨l, hl, _⟩ := hd
    intro x hx
    simp only [RecRuleFireH.hs] at hx
    exact lt_top_of_mapM (fun _ _ hy => lt_top_of_decodeL hwf hy) hl x hx

theorem rule_below (hwf : st.WF) {r : RecRuleH} {v : _} (hd : st.decRule r = some v) :
    ∀ x ∈ r.hs, x < st.top := by
  simp only [Store.decRule, Option.bind_eq_bind, Option.bind_eq_some_iff] at hd
  obtain ⟨n, hn, f, hf, e, he, _⟩ := hd
  intro x hx
  simp only [RecRuleH.hs, List.mem_cons] at hx
  rcases hx with rfl | rfl | hx
  · exact decodeN_lt_top hwf hn
  · exact lt_top_of_decodeE hwf he
  · exact fire_below hwf hf x hx

theorem caps_below (hwf : st.WF) {c : IndCapsH} {v : _} (hd : st.decCaps c = some v) :
    ∀ x ∈ c.hs, x < st.top := by
  simp only [Store.decCaps, Store.decNs, Option.bind_eq_bind, Option.bind_eq_some_iff] at hd
  obtain ⟨a, ha, b, hb, _⟩ := hd
  intro x hx
  simp only [IndCapsH.hs, List.mem_append] at hx
  rcases hx with hx | hx
  · exact lt_top_of_mapM (fun _ _ hy => decodeN_lt_top hwf hy) ha x hx
  · exact lt_top_of_mapM (fun _ _ hy => decodeN_lt_top hwf hy) hb x hx

theorem ci_below (hwf : st.WF) : ∀ {c : CInfoH} {v : _}, st.decCI c = some v → ∀ x ∈ c.hs, x < st.top
  | .axiomInfo cv, _, hd => by
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff] at hd
    obtain ⟨a, ha, _⟩ := hd
    intro x hx
    simp only [CInfoH.hs] at hx
    exact cv_below hwf ha x hx
  | .defnInfo cv e _, _, hd => by
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff] at hd
    obtain ⟨a, ha, b, hb, _⟩ := hd
    intro x hx
    simp only [CInfoH.hs, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact lt_top_of_decodeE hwf hb
    · exact cv_below hwf ha x hx
  | .thmInfo cv, _, hd => by
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff] at hd
    obtain ⟨a, ha, _⟩ := hd
    intro x hx
    simp only [CInfoH.hs] at hx
    exact cv_below hwf ha x hx
  | .indInfo cv cs, _, hd => by
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff] at hd
    obtain ⟨a, ha, b, hb, _⟩ := hd
    intro x hx
    simp only [CInfoH.hs, List.mem_append] at hx
    rcases hx with hx | hx
    · exact cv_below hwf ha x hx
    · exact caps_below hwf hb x hx
  | .ctorInfo cv _ _ T, _, hd => by
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff] at hd
    obtain ⟨a, ha, b, hb, _⟩ := hd
    intro x hx
    simp only [CInfoH.hs, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact decodeN_lt_top hwf hb
    · exact cv_below hwf ha x hx
  | .recInfo cv _ _ _ rs, _, hd => by
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff] at hd
    obtain ⟨a, ha, b, hb, _⟩ := hd
    intro x hx
    simp only [CInfoH.hs, List.mem_append, List.mem_flatMap] at hx
    rcases hx with hx | ⟨rl, hrl, hx⟩
    · exact cv_below hwf ha x hx
    · obtain ⟨y, hy⟩ := ConLecheX86.Link.Kept.mapM_some_mem hb rl hrl
      exact rule_below hwf hy x hx

/-- **Every handle of a record that decodes lies below the store's top.** -/
theorem decl_below (hwf : st.WF) : ∀ {r : DeclH} {D : _}, st.decD r = some D → ∀ x ∈ r.hs, x < st.top
  | .axiomDecl cv, _, hd => by
    simp only [Store.decD, Option.bind_eq_bind, Option.bind_eq_some_iff] at hd
    obtain ⟨a, ha, _⟩ := hd
    intro x hx
    simp only [DeclH.hs] at hx
    exact cv_below hwf ha x hx
  | .defnDecl cv e _, _, hd => by
    simp only [Store.decD, Option.bind_eq_bind, Option.bind_eq_some_iff] at hd
    obtain ⟨a, ha, b, hb, _⟩ := hd
    intro x hx
    simp only [DeclH.hs, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact lt_top_of_decodeE hwf hb
    · exact cv_below hwf ha x hx
  | .thmDecl cv e, _, hd => by
    simp only [Store.decD, Option.bind_eq_bind, Option.bind_eq_some_iff] at hd
    obtain ⟨a, ha, b, hb, _⟩ := hd
    intro x hx
    simp only [DeclH.hs, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact lt_top_of_decodeE hwf hb
    · exact cv_below hwf ha x hx
  | .opaqueDecl cv e, _, hd => by
    simp only [Store.decD, Option.bind_eq_bind, Option.bind_eq_some_iff] at hd
    obtain ⟨a, ha, b, hb, _⟩ := hd
    intro x hx
    simp only [DeclH.hs, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact lt_top_of_decodeE hwf hb
    · exact cv_below hwf ha x hx
  | .quotDecl _ cv, _, hd => by
    simp only [Store.decD, Option.bind_eq_bind, Option.bind_eq_some_iff] at hd
    obtain ⟨a, ha, _⟩ := hd
    intro x hx
    simp only [DeclH.hs] at hx
    exact cv_below hwf ha x hx
  | .indDecl b _, _, hd => by
    simp only [Store.decD, Option.bind_eq_bind, Option.bind_eq_some_iff] at hd
    obtain ⟨cs, hcs, _⟩ := hd
    intro x hx
    simp only [DeclH.hs, List.mem_flatMap] at hx
    obtain ⟨c, hc, hx⟩ := hx
    obtain ⟨y, hy⟩ := ConLecheX86.Link.Kept.mapM_some_mem hcs c hc
    exact ci_below hwf hy x hx

end Below

/-! ## 2. Liveness at the retopped state -/

section Live
variable {σ : St}

end Live

/-! ## 3. The cap words' view at the tied outer part, and `LiveRetop` -/

section
variable [XHost]

end

end ConLecheX86.Prove.F9.ClCheckCap
