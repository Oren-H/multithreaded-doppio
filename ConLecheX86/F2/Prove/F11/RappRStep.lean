import ConLecheX86.F2.Prove.F11.RappPolicy
import ConLecheX86.F2.Roots.Prove.View.RBitsIntern
import ConLecheX86.Prove.View.RBitsIntern
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ConLecheX86.F2.Prove.F11.Replace
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Replace

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Link
open ConLecheX86.Prove.Walk (view_of_isSome isSome_ext isSomeN_ext opt2_isSome_left)
open_if_ns ConLecheX86.F2.Prove.Walk
open ConLecheX86.Prove.View (RStep)

theorem rstep_intern2 {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hk : st.KidsOK v)
    (hi : st.intern2 v = some (h, st')) : RStep st st' := by
  refine ⟨?_, ?_, ?_, ConLecheX86.F2.Prove.View.storeStepR_intern hwf hk hi⟩ <;>
    rcases ConLecheX86.Link.intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, rfl, rfl⟩ <;> rfl

section DescR

/-- A walk whose runs from a node that decodes keep the store facts. -/
def RStepR (F : Run) (x : Handle) : Prop :=
  ∀ st r st1, st.WF → (st.decodeE x).isSome → F x st = some (r, st1) → RStep st st1

theorem desc1_rstep {F : Run} {K : Handle → NodeE} {x : Handle} {st : Store} {r : Handle} {st1 : Store}
    (hF : GrowsR F x) (hR : RStepR F x)
    (hK : ∀ st', Ext st st' → ∀ x2, (st'.decodeE x2).isSome → st'.KidsOK (.e (K x2)))
    (hwf : st.WF) (kx : (st.decodeE x).isSome) (hrun : desc1 F K x st = some (r, st1)) : RStep st st1 := by
  unfold desc1 at hrun
  cases h1 : F x st with
  | none => rw [h1] at hrun; cases hrun
  | some p1 =>
    obtain ⟨x2, st₁⟩ := p1
    rw [h1] at hrun; simp only at hrun
    obtain ⟨w1, e1, d1⟩ := hF st x2 st₁ hwf kx h1
    exact RStep.trans e1 (hR st x2 st₁ hwf kx h1) (rstep_intern2 w1 (hK st₁ e1 x2 d1) hrun)

theorem desc2_rstep {F : Run} {K : Handle → Handle → NodeE} {a x : Handle} {st : Store} {r : Handle}
    {st1 : Store} (hFa : GrowsR F a) (hFx : GrowsR F x) (hRa : RStepR F a) (hRx : RStepR F x)
    (hK : ∀ (st' : Store) a2 x2, (st'.decodeE a2).isSome → (st'.decodeE x2).isSome → st'.KidsOK (.e (K a2 x2)))
    (hwf : st.WF) (ka : (st.decodeE a).isSome) (kx : (st.decodeE x).isSome)
    (hrun : desc2 F K a x st = some (r, st1)) : RStep st st1 := by
  unfold desc2 at hrun
  cases h1 : F a st with
  | none => rw [h1] at hrun; cases hrun
  | some p1 =>
    obtain ⟨a2, st₁⟩ := p1
    rw [h1] at hrun; simp only at hrun
    obtain ⟨w1, e1, d1⟩ := hFa st a2 st₁ hwf ka h1
    cases h2 : F x st₁ with
    | none => rw [h2] at hrun; cases hrun
    | some p2 =>
      obtain ⟨x2, st₂⟩ := p2
      rw [h2] at hrun; simp only at hrun
      obtain ⟨w2, e2, d2⟩ := hFx st₁ x2 st₂ w1 (isSome_ext e1 kx) h2
      exact RStep.trans (e1.trans e2)
        (RStep.trans e1 (hRa st a2 st₁ hwf ka h1) (hRx st₁ x2 st₂ w1 (isSome_ext e1 kx) h2))
        (rstep_intern2 w2 (hK st₂ a2 x2 (isSome_ext e2 d1) d2) hrun)

theorem desc3_rstep {F : Run} {K : Handle → Handle → Handle → NodeE} {t v x : Handle} {st : Store}
    {r : Handle} {st1 : Store} (hFt : GrowsR F t) (hFv : GrowsR F v) (hFx : GrowsR F x)
    (hRt : RStepR F t) (hRv : RStepR F v) (hRx : RStepR F x)
    (hK : ∀ (st' : Store) t2 v2 x2, (st'.decodeE t2).isSome → (st'.decodeE v2).isSome →
      (st'.decodeE x2).isSome → st'.KidsOK (.e (K t2 v2 x2)))
    (hwf : st.WF) (kt : (st.decodeE t).isSome) (kv : (st.decodeE v).isSome) (kx : (st.decodeE x).isSome)
    (hrun : desc3 F K t v x st = some (r, st1)) : RStep st st1 := by
  unfold desc3 at hrun
  cases h1 : F t st with
  | none => rw [h1] at hrun; cases hrun
  | some p1 =>
    obtain ⟨t2, st₁⟩ := p1
    rw [h1] at hrun; simp only at hrun
    obtain ⟨w1, e1, d1⟩ := hFt st t2 st₁ hwf kt h1
    cases h2 : F v st₁ with
    | none => rw [h2] at hrun; cases hrun
    | some p2 =>
      obtain ⟨v2, st₂⟩ := p2
      rw [h2] at hrun; simp only at hrun
      obtain ⟨w2, e2, d2⟩ := hFv st₁ v2 st₂ w1 (isSome_ext e1 kv) h2
      cases h3 : F x st₂ with
      | none => rw [h3] at hrun; cases hrun
      | some p3 =>
        obtain ⟨x2, st₃⟩ := p3
        rw [h3] at hrun; simp only at hrun
        obtain ⟨w3, e3, d3⟩ := hFx st₂ x2 st₃ w2 (isSome_ext (e1.trans e2) kx) h3
        have r1 := hRt st t2 st₁ hwf kt h1
        have r2 := hRv st₁ v2 st₂ w1 (isSome_ext e1 kv) h2
        have r3 := hRx st₂ x2 st₃ w2 (isSome_ext (e1.trans e2) kx) h3
        exact RStep.trans ((e1.trans e2).trans e3)
          (RStep.trans (e1.trans e2) (RStep.trans e1 r1 r2) r3)
          (rstep_intern2 w3 (hK st₃ t2 v2 x2 (isSome_ext (e2.trans e3) d1) (isSome_ext e3 d2) d3) hrun)

end DescR

section GrowsR'

variable (names : List Handle) (us : Handle) (b n : Nat)

/-- `canonSubS` keeps the store facts: it leaves the store, or interns a zero level, its sort and an fvar. -/
theorem canonSubS_rstep {st st' : Store} {c v : Handle} {o : Option Handle} (hwf : st.WF)
    (hrun : canonSubS names us n c v st = some (o, st')) : RStep st st' := by
  rw [canonSubS_eq] at hrun
  split at hrun
  · cases hm : names.findIdx? (· == c) with
    | none => rw [hm] at hrun; cases hrun; exact RStep.refl _
    | some m =>
      rw [hm] at hrun
      simp only at hrun
      cases hz : st.mkLZero2 with
      | none => rw [hz] at hrun; cases hrun
      | some p1 =>
        obtain ⟨z, st₁⟩ := p1
        rw [hz] at hrun; simp only at hrun
        obtain ⟨w1, x1, d1⟩ := mkLZero2_spec hwf hz
        cases hs : st₁.mkSort2 z with
        | none => rw [hs] at hrun; cases hrun
        | some p2 =>
          obtain ⟨s, st₂⟩ := p2
          rw [hs] at hrun; simp only at hrun
          obtain ⟨w2, x2, d2⟩ := mkSort2_spec w1 d1 hs
          cases hf : st₂.mkFVar2 (n + m) s with
          | none => rw [hf] at hrun; cases hrun
          | some p3 =>
            obtain ⟨r, st₃⟩ := p3
            rw [hf] at hrun
            cases hrun
            exact RStep.trans (x1.trans x2)
              (RStep.trans x1 (rstep_intern2 (v := .l .zero) hwf trivial hz)
                (rstep_intern2 (v := .e (.sort z)) w1 (by simp only [KidsOK, d1, Option.isSome_some]) hs))
              (rstep_intern2 (v := .e (.fvar (n + m) s)) w2 (by simp only [KidsOK, d2, Option.isSome_some]) (mkFVar2_ok hf).2)
  · cases hrun; exact RStep.refl _

/-- `appHoleS` keeps the store facts. -/
theorem appHoleS_rstep {st st' : Store} {e : Handle} {o : Option Handle} (hwf : st.WF)
    (hrun : appHoleS names us b n e st = some (o, st')) : RStep st st' := by
  rw [appHoleS_eq] at hrun
  cases hp : phAppS b st e n with
  | none => rw [hp] at hrun; cases hrun
  | some q =>
    rw [hp] at hrun
    cases q with
    | none => cases hrun; exact RStep.refl _
    | some cv => obtain ⟨c, v⟩ := cv; exact canonSubS_rstep names us n hwf hrun

/-- **The store facts of `rapp`**: from a well-formed store at a node that decodes, a run keeps the name
words, the literal bits and the R clause. -/
theorem rapp_rstep : ∀ (h : Handle) (st : Store) (r : Handle) (st1 : Store),
    st.WF → (st.decodeE h).isSome → rapp names us b n h st = some (r, st1) → RStep st st1 := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro st r st1 hwf hd hrun
  obtain ⟨v, hv⟩ := view_of_isSome hd
  have gr : ∀ c, c < h → GrowsR (rapp names us b n) c := fun c _ => rapp_grows names us b n c
  have rr : ∀ c, c < h → RStepR (rapp names us b n) c := fun c hc => ih c hc
  cases v with
  | const c u =>
    rw [rapp_const names us b n hv] at hrun
    cases hA : appHoleS names us b n h st with
    | none => rw [hA] at hrun; cases hrun
    | some p =>
      obtain ⟨o, st'⟩ := p
      rcases appHoleS_cases names us b n hwf hA with ⟨rfl, rfl⟩ | ⟨r', rfl, g⟩
      · rw [hA] at hrun; cases hrun; exact RStep.refl _
      · rw [hA] at hrun; cases hrun; exact appHoleS_rstep names us b n hwf hA
  | app a x =>
    obtain ⟨ka, kx⟩ := kids_app hwf hv
    have la : a < h := kid_lt hwf hv (by simp [Node.kids])
    have lx : x < h := kid_lt hwf hv (by simp [Node.kids])
    rw [rapp_app_d names us b n hv] at hrun
    cases hA : appHoleS names us b n h st with
    | none => rw [hA] at hrun; cases hrun
    | some p =>
      obtain ⟨o, st'⟩ := p
      rcases appHoleS_cases names us b n hwf hA with ⟨rfl, rfl⟩ | ⟨r', rfl, g⟩
      · rw [hA] at hrun; simp only [ite_eq_left la, ite_eq_left lx] at hrun
        exact desc2_rstep (K := NodeE.app) (gr a la) (gr x lx) (rr a la) (rr x lx)
          (fun _ _ _ h1 h2 => ⟨h1, h2⟩) hwf ka kx hrun
      · rw [hA] at hrun; cases hrun; exact appHoleS_rstep names us b n hwf hA
  | lam t bd =>
    obtain ⟨kt, kb⟩ := kids_lam hwf hv
    have lt : t < h := kid_lt hwf hv (by simp [Node.kids])
    have lb : bd < h := kid_lt hwf hv (by simp [Node.kids])
    rw [rapp_lam_d names us b n hv, ite_eq_left lt, ite_eq_left lb] at hrun
    exact desc2_rstep (K := NodeE.lam) (gr t lt) (gr bd lb) (rr t lt) (rr bd lb)
      (fun _ _ _ h1 h2 => ⟨h1, h2⟩) hwf kt kb hrun
  | forallE t bd =>
    obtain ⟨kt, kb⟩ := kids_forallE hwf hv
    have lt : t < h := kid_lt hwf hv (by simp [Node.kids])
    have lb : bd < h := kid_lt hwf hv (by simp [Node.kids])
    rw [rapp_pi_d names us b n hv, ite_eq_left lt, ite_eq_left lb] at hrun
    exact desc2_rstep (K := NodeE.forallE) (gr t lt) (gr bd lb) (rr t lt) (rr bd lb)
      (fun _ _ _ h1 h2 => ⟨h1, h2⟩) hwf kt kb hrun
  | letE t w bd =>
    obtain ⟨kt, kw, kb⟩ := kids_letE hwf hv
    have lt : t < h := kid_lt hwf hv (by simp [Node.kids])
    have lw' : w < h := kid_lt hwf hv (by simp [Node.kids])
    have lb : bd < h := kid_lt hwf hv (by simp [Node.kids])
    rw [rapp_let_d names us b n hv, ite_eq_left lt, ite_eq_left lw', ite_eq_left lb] at hrun
    exact desc3_rstep (K := NodeE.letE) (gr t lt) (gr w lw') (gr bd lb) (rr t lt) (rr w lw') (rr bd lb)
      (fun _ _ _ _ h1 h2 h3 => ⟨h1, h2, h3⟩) hwf kt kw kb hrun
  | proj s i x =>
    obtain ⟨ks, kx⟩ := kids_proj hwf hv
    have lx : x < h := kid_lt hwf hv (by simp [Node.kids])
    rw [rapp_proj_d names us b n hv, ite_eq_left lx] at hrun
    exact desc1_rstep (K := NodeE.proj s i) (gr x lx) (rr x lx) (fun st' e x2 d => ⟨isSomeN_ext e ks, d⟩)
      hwf kx hrun
  | bvar _ => rw [rapp_leaf names us b n hv trivial] at hrun; cases hrun; exact RStep.refl _
  | fvar _ _ => rw [rapp_leaf names us b n hv trivial] at hrun; cases hrun; exact RStep.refl _
  | sort _ => rw [rapp_leaf names us b n hv trivial] at hrun; cases hrun; exact RStep.refl _
  | natLit _ => rw [rapp_leaf names us b n hv trivial] at hrun; cases hrun; exact RStep.refl _
  | strLit _ => rw [rapp_leaf names us b n hv trivial] at hrun; cases hrun; exact RStep.refl _

end GrowsR'

end ConLecheX86.F2.Prove.F11.Replace
