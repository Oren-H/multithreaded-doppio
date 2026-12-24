import ConLecheX86.F2.Prove.Head.HotHeadLaws
import ConLecheX86.F2.Prove.F11.OpenRun

open Kraken.X64

set_option autoImplicit false

namespace ConLecheX86.F2.Prove.Head

open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link.Head ConLecheX86.Link
open ConLecheX86.Prove.F11.EnvKeepRead ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.ExtKeep ConLecheX86.Prove.F11.ExtKeep.Knot
open ConLecheX86.F2.Prove.F11.ExtKeep

/-- The node is a lambda of the stored range 0. -/
def LamZ (st : Store) (r : Handle) : Prop := (∃ ty b, st.viewE? r = some (.lam ty b)) ∧ st.lbr r = 0

theorem LamZ.ext {st st' : Store} {r : Handle} (h : LamZ st r) (hx : st.Ext st') : LamZ st' r := by
  obtain ⟨⟨ty, b, h1⟩, h2⟩ := h
  refine ⟨⟨ty, b, hx.viewE? h1⟩, ?_⟩
  obtain ⟨ent, he⟩ : ∃ ent, st.nodes[r]? = some ent := by
    cases hn : st.nodes[r]? with
    | none => unfold Store.viewE? Store.node? at h1; rw [hn] at h1; cases h1
    | some ent => exact ⟨ent, rfl⟩
  have e : st'.hdrD r = st.hdrD r := by unfold Store.hdrD Store.hdr?; rw [he, hx.nodes r ent he]
  unfold Store.lbr at h2 ⊢; rw [e]; exact h2

/-- The node that an intern gives holds what was interned. -/
theorem mkLam_view {ty b h : Handle} {σ σ' : RState} (hok : StOK σ.store) (hr : mkLamHF2 ty b σ = .ok (h, σ')) : σ'.store.viewE? h = some (.lam ty b) := by
  unfold mkLamHF2 at hr
  obtain ⟨st, h1, rfl⟩ := liftW_ok.mp hr
  show st.viewE? h = _
  have hn : st.node? h = some (.e (.lam ty b)) := by
    rcases intern2_cases h1 with ⟨hidx, rfl⟩ | ⟨_, _, _, rfl, rfl⟩
    · exact hok.2.1 _ _ hidx
    · exact addNode2_node_place σ.store _
  unfold Store.viewE?; rw [hn]

variable {R : Handle} {σ σ' : RState} {q : Handle}

/-- **The lambdas over a term, or `R`.** -/
theorem headFormOf_lam {ts : List Handle} {c : Handle} (hts : ts ≠ []) (hok : StOK σ.store) (hR : LamZ σ.store R) (hr : headFormOfF2 R ts c σ = .ok (q, σ')) :
    StOK σ'.store ∧ LamZ σ'.store q := by
  cases ts with
  | nil => exact absurd rfl hts
  | cons ty ts =>
    unfold headFormOfF2 at hr
    obtain ⟨Q, σ₁, h1, h2⟩ := RM.bind_ok.mp hr
    have h1' := h1
    rw [headLams_eq] at h1'
    obtain ⟨b, σ₂, h3, h4⟩ := RM.bind_ok.mp h1'
    have k2 := kExtKeep_headLams ts c σ σ₂ b h3 hok
    have hv := mkLam_view k2.1 h4
    have k1 := kExtKeep_headLams (ty :: ts) c σ σ₁ Q h1 hok
    obtain ⟨σ₃, σ₄, h5, h6⟩ := RM.bind_ok.mp h2
    cases h5
    split at h6
    · rename_i h0
      cases h6
      exact ⟨k1.1, ⟨_, _, hv⟩, h0.1⟩
    · cases h6
      exact ⟨k1.1, hR.ext k1.2.toExt⟩

theorem headEnd_lam {d : Nat} {ts vs : List Handle} {o : Option Handle} (hts : ts ≠ []) (hok : StOK σ.store) (hR : LamZ σ.store R)
    (hr : headEndHF2 d R ts vs o σ = .ok (q, σ')) : StOK σ'.store ∧ LamZ σ'.store q := by
  cases o with
  | none => cases hr; exact ⟨hok, hR⟩
  | some E =>
    unfold headEndHF2 at hr
    obtain ⟨c, σ₁, h1, h2⟩ := RM.bind_ok.mp hr
    have k := ConLecheX86.F2.Prove.F11.ExtKeep.Knot.kExtKeep_closeHF2 _ _ _ _ σ σ₁ c h1 hok
    exact headFormOf_lam hts k.1 (hR.ext k.2.toExt) h2

section

variable {k : KnotH} (hK : KnotKeepsX k)

include hK in
theorem headBody_lam {fe : EnvV} {num : Handle → Nat} {d : Nat} {b : Handle} {ts vs : List Handle} (hts : ts ≠ []) (hok : StOK σ.store) (hR : LamZ σ.store R)
    (hr : headBodyHF2 fe num k d R b ts vs σ = .ok (q, σ')) : StOK σ'.store ∧ LamZ σ'.store q := by
  unfold headBodyHF2 at hr
  obtain ⟨E₀, σ₁, h1, h2⟩ := RM.bind_ok.mp hr
  obtain ⟨o, σ₂, h3, h4⟩ := RM.bind_ok.mp h2
  have k1 := ConLecheX86.F2.Prove.F11.ExtKeep.Infer.kExtKeep_instListRevH _ _ _ σ σ₁ E₀ h1 hok
  have k2 := kExtKeep_headLoop hK fe num _ 8 _ σ₁ σ₂ o h3 k1.1
  exact headEnd_lam hts k2.1 ((hR.ext k1.2.toExt).ext k2.2.toExt) h4

include hK in
/-- **The binders**: where none is open yet, one more is. -/
theorem headOpen_lam {fe : EnvV} {num : Handle → Nat} {d : Nat} : ∀ (n : Nat) {b : Handle} {ts vs : List Handle} {σ σ' : RState} {q : Handle},
    (ts = [] → 1 ≤ n ∧ ∃ ty body, σ.store.viewE? b = some (.lam ty body)) → StOK σ.store → LamZ σ.store R → headOpenHF2 fe num k d R n b ts vs σ = .ok (q, σ') →
    StOK σ'.store ∧ LamZ σ'.store q
  | 0, b, ts, vs, σ, σ', q, h0, hok, hR, hr => headBody_lam hK (fun e => absurd (h0 e).1 (by omega)) hok hR hr
  | n + 1, b, ts, vs, σ, σ', q, h0, hok, hR, hr => by
    rw [headOpen_succ] at hr
    have h2 := hr
    rw [runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl)] at h2
    clear hr
    have old : (∀ ty body, σ.store.viewE? b ≠ some (.lam ty body)) → headBodyHF2 fe num k d R b ts vs σ = .ok (q, σ') → StOK σ'.store ∧ LamZ σ'.store q := fun hv h => by
      refine headBody_lam hK (fun e => ?_) hok hR h
      obtain ⟨-, ty, body, h⟩ := h0 e
      exact hv _ _ h
    cases hv : σ.store.viewE? b with
    | none => simp only [hv] at h2; exact old (by rw [hv]; intro _ _ h; exact nomatch h) h2
    | some v =>
      cases v with
      | lam ty body =>
        simp only [hv] at h2
        obtain ⟨tyo, σ₁, h3, h4⟩ := RM.bind_ok.mp h2
        have k1 := ConLecheX86.F2.Prove.F11.ExtKeep.Infer.kExtKeep_instListRevH _ _ _ _ σ₁ tyo h3 hok
        obtain ⟨-, -, v, st, σ₂, hi, -, h5, rfl⟩ := ConLecheX86.F2.Prove.F11.OpenRun.withOpen_run h4
        have k2 := hi (fun a b => ExtTop a b) (fun _ => ExtTop.refl _) (fun _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h => intern_extTop h) k1.1
        have hR2 := (hR.ext k1.2.toExt).ext k2.2.toExt
        have key : ∀ {τ : RState}, (∃ c, τ.store = st.withCtx c) → StOK τ.store ∧ LamZ τ.store R := fun {τ} ⟨c, e⟩ => by rw [e]; exact ⟨k2.1.withCtx _, hR2.1, hR2.2⟩
        have hn := key (τ := ConLecheX86.Prove.F11.OpenRun.putNameS vs.isEmpty (d + vs.length) v { σ₁ with store := st }) ⟨_, rfl⟩
        have h6 := headOpen_lam n (ts := ts ++ [ty]) (fun e => absurd e (by simp)) hn.1 hn.2 h5
        exact ⟨h6.1.withCtx _, h6.2.1, h6.2.2⟩
      | _ => simp only [hv] at h2; exact old (by rw [hv]; intro _ _ h; exact nomatch h) h2

include hK in
/-- **THE HEAD FORM IS A LAMBDA OF THE RANGE 0.** -/
theorem wmHead_lam {fe : EnvV} {num : Handle → Nat} {p : Handle} {d nk : Nat} (hn : 1 ≤ nk) (hwf : σ.store.WF) (hr : wmHeadHF2 fe num k p d nk σ = .ok (some q, σ')) :
    (∃ ty b, σ'.store.viewE? q = some (.lam ty b)) ∧ σ'.store.lbr q = 0 := by
  unfold wmHeadHF2 at hr
  obtain ⟨_, σ₀, h0, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨r, σ₁, h1, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨_, σ₂, h2, hr⟩ := RM.bind_ok.mp hr
  cases h0; cases h2
  obtain ⟨hr1, rfl⟩ := RM.pure_ok.mp hr
  clear hr
  split at hr1
  · exact nomatch hr1
  rename_i hr0
  obtain rfl := Option.some.inj hr1
  have hok : StOK (headOnS 1 σ).store := StOK.of_WF hwf
  unfold headFormHF2 at h1
  obtain ⟨R, σ₃, h3, h4⟩ := RM.bind_ok.mp h1
  have k1 := hK.whnfCore _ _ _ _ σ₃ R h3 hok
  have h6 := h4
  rw [runBind (show (get : RM RState) σ₃ = .ok (σ₃, σ₃) from rfl)] at h6
  clear h4
  have no : (pure 0 : RM Handle) σ₃ = .ok (q, σ₁) → False := fun h => hr0 (by cases h; rfl)
  cases hv : σ₃.store.viewE? R with
  | none => simp only [hv] at h6; exact (no h6).elim
  | some v =>
    cases v with
    | lam ty b =>
      simp only [hv] at h6
      split at h6
      · rename_i hq
        have h7 := headOpen_lam hK (min nk 4) (fun _ => ⟨by omega, ty, b, hv⟩) k1.1 ⟨⟨ty, b, hv⟩, hq.1⟩ h6
        exact ⟨h7.2.1, h7.2.2⟩
      · exact (no h6).elim
    | _ => simp only [hv] at h6; exact (no h6).elim

end

end ConLecheX86.F2.Prove.Head
