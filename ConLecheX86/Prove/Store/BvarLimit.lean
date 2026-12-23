import ConLecheX86.Prove.Store.StoreTables

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.Prove.Store

/-- **Every bvar node of a store under the bvar table's view has index `< 65536`** (`BVAR_LIMIT`). -/
theorem BvarOK.idx_lt {st : Store} {b : BvarImg} (hwf : st.WF) (hb : BvarOK st b) {h : Handle} {i : Nat}
    (hn : st.node? h = some (.e (.bvar i))) : i < 65536 := by
  refine Nat.lt_of_not_le fun hge => ?_
  have hc := hb.complete h i hn
  have h0 : b.slot i = 0 := by
    unfold BvarImg.slot
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hb.len]; exact hge)]
    rfl
  have hpos : 1 ≤ h := by
    unfold Store.node? at hn
    cases he : st.nodes[h]? with
    | none => rw [he] at hn; exact absurd hn (by simp)
    | some ent => exact (hwf.span h ent he).1
  rw [h0] at hc
  rw [← hc] at hpos
  exact absurd hpos (by decide)

/-- The same from the expression view. -/
theorem BvarOK.view_idx_lt {st : Store} {b : BvarImg} (hwf : st.WF) (hb : BvarOK st b) {h : Handle} {i : Nat}
    (hv : st.viewE? h = some (.bvar i)) : i < 65536 :=
  hb.idx_lt hwf (ConLecheX86.Link.node?_of_viewE hv)

/-- **At the decoded level**: every expression a handle decodes to has `bvarBound ≤ 65536` (every `bvar i` inside it
is a node of the store, so `i < 65536`; a binder only lowers the bound). -/
theorem BvarOK.decode_bvarBound {st : Store} {b : BvarImg} (hwf : st.WF) (hb : BvarOK st b) :
    ∀ {E : ConLeche.Expr} {h : Handle}, st.decodeE h = some E → E.bvarBound ≤ 65536 := by
  intro E
  induction E with
  | bvar i =>
    intro h hd
    have := hb.view_idx_lt hwf (ConLecheX86.Link.decodeE_bvar_inv hd)
    simp only [ConLeche.Expr.bvarBound]; omega
  | fvar idx ty _ => intro _ _; simp [ConLeche.Expr.bvarBound]
  | sort u => intro _ _; simp [ConLeche.Expr.bvarBound]
  | const n us => intro _ _; simp [ConLeche.Expr.bvarBound]
  | lit l => intro _ _; simp [ConLeche.Expr.bvarBound]
  | app f x ihf ihx =>
    intro h hd
    obtain ⟨_, _, _, _, _, df, dx⟩ := ConLecheX86.Link.decodeE_app_inv hd
    have := ihf df; have := ihx dx
    simp only [ConLeche.Expr.bvarBound]; omega
  | lam ty body iht ihb =>
    intro h hd
    obtain ⟨_, _, _, _, _, dt, db⟩ := ConLecheX86.Link.decodeE_lam_inv hd
    have := iht dt; have := ihb db
    simp only [ConLeche.Expr.bvarBound]; omega
  | forallE ty body iht ihb =>
    intro h hd
    obtain ⟨_, _, _, _, _, dt, db⟩ := ConLecheX86.Link.decodeE_forallE_inv hd
    have := iht dt; have := ihb db
    simp only [ConLeche.Expr.bvarBound]; omega
  | letE ty val body iht ihv ihb =>
    intro h hd
    obtain ⟨_, _, _, _, _, _, _, dt, dv, db⟩ := ConLecheX86.Link.decodeE_letE_inv hd
    have := iht dt; have := ihv dv; have := ihb db
    simp only [ConLeche.Expr.bvarBound]; omega
  | proj sn i x ih =>
    intro h hd
    obtain ⟨_, _, _, _, _, _, dx⟩ := ConLecheX86.Link.decodeE_proj_inv hd
    simp only [ConLeche.Expr.bvarBound]; exact ih dx

end ConLecheX86.Prove.Store
