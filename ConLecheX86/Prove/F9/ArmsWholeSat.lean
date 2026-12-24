import ConLecheX86.M4a.WalksLink
import ConLecheX86.M3b.ProjGuard
import ConLecheX86.M1.LinkHdr

open ConLeche ConLecheX86.Model

namespace ConLecheX86.Prove.F9.Arms.WholeSat

/-! ## The exact walk returns at a node that decodes -/

theorem seqW_isSome {σ : Type} {r : Option (Bool × σ)} {k : σ → Option (Bool × σ)}
    (hr : r.isSome = true) (hk : ∀ s, (k s).isSome = true) : (seqW r k).isSome = true := by
  obtain ⟨⟨b, s⟩, rfl⟩ := Option.isSome_iff_exists.mp hr
  cases b
  · simp [seqW]
  · simpa [seqW] using hk s

/-- **`lbbGo` returns at a node that decodes** (for every depth and visited set). -/
theorem lbbGo_isSome {st : Store} :
    ∀ (h : Handle) (k : Nat) (vis : PSet) (e : Expr), st.decodeE h = some e →
      (lbbGo st k h vis).isSome = true := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro k vis e hd
  rw [lbbGo]
  by_cases hlt : st.lbr h < satLbr
  · simp [hlt]
  simp only [hlt, ite_false]
  by_cases hc : vis.contains (h, k) = true
  · simp [hc]
  simp only [hc, Bool.false_eq_true, ite_false]
  obtain ⟨v, hv⟩ := ConLecheX86.Link.dE_view hd
  rw [hv]
  cases v with
  | bvar i => rfl
  | fvar i ty => rfl
  | sort u => rfl
  | const n us => rfl
  | natLit n => rfl
  | strLit x => rfl
  | app f a =>
    obtain ⟨hf, ha, ef, ea, hdf, hda, -⟩ := ConLecheX86.Link.dE_app hv hd
    simp only [hf, ha, dite_true]
    exact seqW_isSome (ih f hf k vis ef hdf) fun s => seqW_isSome (ih a ha k s ea hda) fun _ => rfl
  | lam ty bd =>
    obtain ⟨hf, ha, ef, ea, hdf, hda, -⟩ := ConLecheX86.Link.dE_lam hv hd
    simp only [hf, ha, dite_true]
    exact seqW_isSome (ih ty hf k vis ef hdf) fun s => seqW_isSome (ih bd ha (k + 1) s ea hda) fun _ => rfl
  | forallE ty bd =>
    obtain ⟨hf, ha, ef, ea, hdf, hda, -⟩ := ConLecheX86.Link.dE_forallE hv hd
    simp only [hf, ha, dite_true]
    exact seqW_isSome (ih ty hf k vis ef hdf) fun s => seqW_isSome (ih bd ha (k + 1) s ea hda) fun _ => rfl
  | letE ty w bd =>
    obtain ⟨h1, h2, h3, et, ew, eb, hd1, hd2, hd3, -⟩ := ConLecheX86.Link.dE_letE hv hd
    simp only [h1, h2, h3, dite_true]
    exact seqW_isSome (ih ty h1 k vis et hd1) fun s => seqW_isSome (ih w h2 k s ew hd2) fun s =>
      seqW_isSome (ih bd h3 (k + 1) s eb hd3) fun _ => rfl
  | proj sn i x =>
    obtain ⟨hx, N, ex, -, hdx, -⟩ := ConLecheX86.Link.dE_proj hv hd
    simp only [hx, dite_true]
    exact seqW_isSome (ih x hx k vis ex hdx) fun _ => rfl

/-! ## The walk `looseBVarInS` on a wide window -/

/-- Every bvar node of a well-formed store has an index below `2^16` (`Node.fits`). -/
theorem bvar_fits {st : Store} (hwf : st.WF) {h : Handle} {j : Nat} (hv : st.viewE? h = some (.bvar j)) :
    j < 2 ^ 16 := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  unfold Store.node? at hn
  obtain ⟨ent, he, hev⟩ := Option.map_eq_some_iff.mp hn
  have := hwf.fits h ent he
  rw [hev] at this
  simpa [Node.fits] using this

theorem dec_eq_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : decide p = decide q := by
  simp [h]

/-- The header cutoff of `looseBVarInS` (`lbrCut`: an exact range at most `d`) answers what the bound answers. -/
theorem cut_false {st : Store} (hwf : st.WF) {h : Handle} {E : Expr} {d : Nat} (hd : st.decodeE h = some E)
    (hc : lbrCut st h d = true) : some false = some (decide (d < E.bvarBound)) := by
  have hl := ConLecheX86.Link.lbr_spec hwf hd
  simp only [lbrCut, Bool.and_eq_true, decide_eq_true_eq] at hc
  have e := hl.2 hc.1
  have : ¬ d < E.bvarBound := by omega
  simp [this]

/-- `looseBVarInS` on a window `w ≥ 2^16` asks whether the loose-bvar bound is above `d`. -/
theorem lbi_spec {st : Store} (hwf : st.WF) {w : Nat} (hw : 2 ^ 16 ≤ w) :
    ∀ {E : Expr} {h : Handle} {d : Nat}, st.decodeE h = some E →
      looseBVarInS st w h d = some (decide (d < E.bvarBound)) := by
  intro E
  induction E with
  | bvar j =>
    intro h d hd
    rw [looseBVarInS]
    split
    · next hc => exact cut_false hwf hd hc
    · have hv := ConLecheX86.Link.decodeE_bvar_inv hd
      have hj := bvar_fits hwf hv
      rw [hv]
      simp only [Expr.bvarBound, Option.some.injEq]
      by_cases h1 : d ≤ j
      · simp [h1, show j < d + w by omega, show d < j + 1 by omega]
      · simp [h1, show ¬ d < j + 1 by omega]
  | fvar idx T _ =>
    intro h d hd
    rw [looseBVarInS]
    split
    · simp [Expr.bvarBound]
    · obtain ⟨_, ty, -, hv, -, -⟩ := ConLecheX86.Link.decodeE_fvar_inv hd
      rw [hv]; simp [Expr.bvarBound]
  | sort u =>
    intro h d hd
    rw [looseBVarInS]
    split
    · simp [Expr.bvarBound]
    · obtain ⟨uh, hv, -, -⟩ := ConLecheX86.Link.decodeE_sort_inv hd
      rw [hv]; simp [Expr.bvarBound]
  | const n us =>
    intro h d hd
    rw [looseBVarInS]
    split
    · simp [Expr.bvarBound]
    · obtain ⟨nh, ush, hv, -⟩ := ConLecheX86.Link.decodeE_const_inv hd
      rw [hv]; simp [Expr.bvarBound]
  | lit l =>
    intro h d hd
    rw [looseBVarInS]
    split
    · simp [Expr.bvarBound]
    · cases l with
      | natVal v => rw [ConLecheX86.Link.decodeE_natLit_inv hd]; simp [Expr.bvarBound]
      | strVal x =>
        obtain ⟨sh, hv, -, -⟩ := ConLecheX86.Link.decodeE_strLit_inv hd
        rw [hv]; simp [Expr.bvarBound]
      | byteArrayVal x =>
        obtain ⟨sh, hv, -, -, -⟩ := ConLecheX86.Link.decodeE_byteLit_inv hd
        rw [hv]; simp [Expr.bvarBound]
  | app F A ihf iha =>
    intro h d hd
    rw [looseBVarInS]
    split
    · next hc => exact cut_false hwf hd hc
    · obtain ⟨f, a, hv, hf, ha, hdf, hda⟩ := ConLecheX86.Link.decodeE_app_inv hd
      simp only [hv, hf, ha, ↓reduceIte, ihf hdf, iha hda]
      have key : decide (d < (Expr.app F A).bvarBound) = (decide (d < F.bvarBound) || decide (d < A.bvarBound)) := by
        rw [← Bool.decide_or]; exact dec_eq_iff (by simp only [Expr.bvarBound]; omega)
      rw [key]; cases decide (d < F.bvarBound) <;> rfl
  | lam T B iht ihb =>
    intro h d hd
    rw [looseBVarInS]
    split
    · next hc => exact cut_false hwf hd hc
    · obtain ⟨ty, b, hv, hty, hb, hdt, hdb⟩ := ConLecheX86.Link.decodeE_lam_inv hd
      simp only [hv, hty, hb, ↓reduceIte, iht hdt, ihb hdb]
      have key : decide (d < (Expr.lam T B).bvarBound) =
          (decide (d < T.bvarBound) || decide (d + 1 < B.bvarBound)) := by
        rw [← Bool.decide_or]; exact dec_eq_iff (by simp only [Expr.bvarBound]; omega)
      rw [key]; cases decide (d < T.bvarBound) <;> rfl
  | forallE T B iht ihb =>
    intro h d hd
    rw [looseBVarInS]
    split
    · next hc => exact cut_false hwf hd hc
    · obtain ⟨ty, b, hv, hty, hb, hdt, hdb⟩ := ConLecheX86.Link.decodeE_forallE_inv hd
      simp only [hv, hty, hb, ↓reduceIte, iht hdt, ihb hdb]
      have key : decide (d < (Expr.forallE T B).bvarBound) =
          (decide (d < T.bvarBound) || decide (d + 1 < B.bvarBound)) := by
        rw [← Bool.decide_or]; exact dec_eq_iff (by simp only [Expr.bvarBound]; omega)
      rw [key]; cases decide (d < T.bvarBound) <;> rfl
  | letE T V B iht ihv ihb =>
    intro h d hd
    rw [looseBVarInS]
    split
    · next hc => exact cut_false hwf hd hc
    · obtain ⟨ty, v, b, hv, hty, hvl, hb, hdt, hdv, hdb⟩ := ConLecheX86.Link.decodeE_letE_inv hd
      simp only [hv, hty, hvl, hb, ↓reduceIte, iht hdt, ihv hdv, ihb hdb]
      have key : decide (d < (Expr.letE T V B).bvarBound) =
          (decide (d < T.bvarBound) || (decide (d < V.bvarBound) || decide (d + 1 < B.bvarBound))) := by
        rw [← Bool.decide_or, ← Bool.decide_or]; exact dec_eq_iff (by simp only [Expr.bvarBound]; omega)
      rw [key]; cases decide (d < T.bvarBound) <;> cases decide (d < V.bvarBound) <;> rfl
  | proj n ix S ih =>
    intro h d hd
    rw [looseBVarInS]
    split
    · next hc => exact cut_false hwf hd hc
    · obtain ⟨nh, eh, hv, -, he, -, hde⟩ := ConLecheX86.Link.decodeE_proj_inv hd
      simp only [hv, he, ↓reduceIte, ih hde]
      rfl

/-! ## The saturated case of `closedH` -/

/-- **At a saturated range, `closedH` is the negation of `has_loose_bvar_in(0, 2^32 - 1, h)`** (on a well-formed
store, at a node that decodes). -/
theorem closedH_sat {st : Store} (hwf : st.WF) {h : Handle} (hd : (st.decodeE h).isSome = true)
    (hs : satLbr ≤ st.lbr h) : closedH st h = some (!(looseBVarInS st (2 ^ 32 - 1) h 0).getD true) := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨⟨b, vis'⟩, hr⟩ := Option.isSome_iff_exists.mp (lbbGo_isSome (st := st) h 0 {} e he)
  have hc : closedH st h = some b := by
    have hn : ¬ st.lbr h < satLbr := Nat.not_lt.mpr hs
    unfold closedH
    simp only [hn, ↓reduceIte]
    rw [hr]
    rfl
  have hb := ConLecheX86.Link.closedH_eq hwf he hc
  rw [hc, lbi_spec (w := 2 ^ 32 - 1) hwf (by decide) he, hb, ← ConLecheX86.Link.decide_le_eq_lbb]
  cases e.bvarBound <;> simp

end ConLecheX86.Prove.F9.Arms.WholeSat
