import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.M3k.Model
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Roots.Prove.F11.RappPolicy

open Kraken.X64

namespace ConLecheX86.F2.Prove.F11.Replace
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Replace

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Link
open ConLecheX86.Prove.Walk (view_of_isSome isSome_ext isSomeN_ext opt2_isSome_left)
open_if_ns ConLecheX86.F2.Prove.Walk

/-! ## 1. Unfolding facts -/

section Unfold

variable (names : List Handle) (us : Handle) (b n : Nat)

/-- The leaf kinds `rapp` returns unchanged: a bound or free variable, a sort, a literal. -/
def LeafR : NodeE → Prop
  | .bvar _ | .fvar _ _ | .sort _ | .natLit _ | .strLit _ => True
  | _ => False

theorem rapp_const {st : Store} {h c u : Handle} (hv : st.viewE? h = some (.const c u)) :
    rapp names us b n h st =
      match appHoleS names us b n h st with
      | none => none
      | some (some r, st') => some (r, st')
      | some (none, st') => some (h, st') := by
  rw [rapp, hv]; rfl

theorem rapp_app {st : Store} {h a x : Handle} (hv : st.viewE? h = some (.app a x)) :
    rapp names us b n h st =
      match appHoleS names us b n h st with
      | none => none
      | some (some r, st') => some (r, st')
      | some (none, st) =>
        if a < h then if x < h then
          match rapp names us b n a st with
          | none => none
          | some (a2, st) =>
          match rapp names us b n x st with
          | none => none
          | some (x2, st) => st.mkApp2 a2 x2
        else none else none := by
  rw [rapp, hv]; rfl

theorem rapp_lam {st : Store} {h t bd : Handle} (hv : st.viewE? h = some (.lam t bd)) :
    rapp names us b n h st =
      if t < h then if bd < h then
        match rapp names us b n t st with
        | none => none
        | some (t2, st) =>
        match rapp names us b n bd st with
        | none => none
        | some (b2, st) => st.mkLam2 t2 b2
      else none else none := by
  rw [rapp, hv]; rfl

theorem rapp_pi {st : Store} {h t bd : Handle} (hv : st.viewE? h = some (.forallE t bd)) :
    rapp names us b n h st =
      if t < h then if bd < h then
        match rapp names us b n t st with
        | none => none
        | some (t2, st) =>
        match rapp names us b n bd st with
        | none => none
        | some (b2, st) => st.mkForallE2 t2 b2
      else none else none := by
  rw [rapp, hv]; rfl

theorem rapp_let {st : Store} {h t v bd : Handle} (hv : st.viewE? h = some (.letE t v bd)) :
    rapp names us b n h st =
      if t < h then if v < h then if bd < h then
        match rapp names us b n t st with
        | none => none
        | some (t2, st) =>
        match rapp names us b n v st with
        | none => none
        | some (v2, st) =>
        match rapp names us b n bd st with
        | none => none
        | some (b2, st) => st.mkLetE2 t2 v2 b2
      else none else none else none := by
  rw [rapp, hv]; rfl

theorem rapp_proj {st : Store} {h s x : Handle} {i : Nat} (hv : st.viewE? h = some (.proj s i x)) :
    rapp names us b n h st =
      if x < h then
        match rapp names us b n x st with
        | none => none
        | some (x2, st) => st.mkProj2 s i x2
      else none := by
  rw [rapp, hv]; rfl

theorem rapp_leaf {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) (hl : LeafR v) :
    rapp names us b n h st = some (h, st) := by
  rw [rapp, hv]
  cases v <;> first | rfl | exact False.elim hl

/-- A dangling handle: `rapp` fails. -/
theorem rapp_none {st : Store} {h : Handle} (hv : st.viewE? h = none) : rapp names us b n h st = none := by
  rw [rapp, hv]

theorem phAppS_zero {st : Store} {e : Handle} {v : NodeE} (hv : st.viewE? e = some v) :
    phAppS b st e 0 =
      match (generalizing := false) v with
      | .const c u => some (some (c, u))
      | _ => some none := by
  rw [phAppS, hv]
  cases v <;> rfl

theorem phAppS_succ {st : Store} {e : Handle} {v : NodeE} (hv : st.viewE? e = some v) :
    phAppS b st e (n + 1) =
      match (generalizing := false) v with
      | .app f a =>
        match st.viewE? a with
        | none => none
        | some (.fvar j _) => if j = b + n then phAppS b st f n else some none
        | some _ => some none
      | _ => some none := by
  rw [phAppS, hv]
  cases v <;> rfl

theorem phAppS_none {st : Store} {e : Handle} (hv : st.viewE? e = none) (n : Nat) : phAppS b st e n = none := by
  cases n <;> rw [phAppS, hv]

theorem appHoleS_eq (e : Handle) (st : Store) :
    appHoleS names us b n e st =
      match phAppS b st e n with
      | none => none
      | some none => some (none, st)
      | some (some (c, v)) => canonSubS names us n c v st := by
  rfl

theorem canonSubS_eq (c v : Handle) (st : Store) :
    canonSubS names us n c v st =
      if v = us then
        match names.findIdx? (· == c) with
        | none => some (none, st)
        | some m =>
          match st.mkLZero2 with
          | none => none
          | some (z, st) =>
          match st.mkSort2 z with
          | none => none
          | some (s, st) =>
          match st.mkFVar2 (n + m) s with
          | none => none
          | some (r, st) => some (some r, st)
      else some (none, st) := by
  rfl

end Unfold

/-! ## 2. `phAppS` reads only -/

section Reads

variable (b : Nat)

/-- From a well-formed store, at a node that decodes, `phAppS` answers (`some`), and a hit is the fields of a
`const` node: a name and a level list that decode. -/
theorem phAppS_ok {st : Store} (hwf : st.WF) : ∀ (n : Nat) (e : Handle), (st.decodeE e).isSome →
    ∃ o, phAppS b st e n = some o ∧
      ∀ c v, o = some (c, v) → (st.decodeN c).isSome ∧ (st.decodeLs v).isSome := by
  intro n
  induction n with
  | zero =>
    intro e hd
    obtain ⟨w, hv⟩ := view_of_isSome hd
    rw [phAppS_zero b hv]
    cases w with
    | const c u =>
      refine ⟨_, rfl, ?_⟩
      intro c' v' he
      cases he
      have := decodeE_isSome_view hwf hv
      rw [decodeE_of_view hwf hv] at this
      exact opt2_isSome_left this
    | _ => exact ⟨_, rfl, fun c v he => nomatch he⟩
  | succ n ih =>
    intro e hd
    obtain ⟨w, hv⟩ := view_of_isSome hd
    rw [phAppS_succ b n hv]
    cases w with
    | app f a =>
      obtain ⟨kf, ka⟩ := kids_app hwf hv
      obtain ⟨wa, hva⟩ := view_of_isSome ka
      simp only
      rw [hva]
      cases wa with
      | fvar j t =>
        simp only
        split
        · exact ih f kf
        · exact ⟨_, rfl, fun c v he => nomatch he⟩
      | _ => exact ⟨_, rfl, fun c v he => nomatch he⟩
    | _ => exact ⟨_, rfl, fun c v he => nomatch he⟩

/-- `phAppS` gives the same answer on every larger store. -/
theorem phAppS_ext {st st2 : Store} (hwf : st.WF) (hx : Ext st st2) : ∀ (n : Nat) (e : Handle),
    (st.decodeE e).isSome → phAppS b st2 e n = phAppS b st e n := by
  intro n
  induction n with
  | zero =>
    intro e hd
    obtain ⟨w, hv⟩ := view_of_isSome hd
    rw [phAppS_zero b hv, phAppS_zero b (hx.viewE? hv)]
  | succ n ih =>
    intro e hd
    obtain ⟨w, hv⟩ := view_of_isSome hd
    rw [phAppS_succ b n hv, phAppS_succ b n (hx.viewE? hv)]
    cases w with
    | app f a =>
      obtain ⟨kf, ka⟩ := kids_app hwf hv
      obtain ⟨wa, hva⟩ := view_of_isSome ka
      simp only
      rw [hva, hx.viewE? hva]
      cases wa with
      | fvar j t =>
        simp only
        split
        · exact ih f kf
        · rfl
      | _ => rfl
    | _ => rfl

end Reads

/-! ## The descents of `rapp` in one form (one, two, three children, then the intern) -/

section Desc

/-- A walk on stores. -/
abbrev Run := Handle → Store → Option (Handle × Store)

/-- One child walked, then the node interned (`proj`). -/
def desc1 (F : Run) (K : Handle → NodeE) (x : Handle) (st : Store) : Option (Handle × Store) :=
  match F x st with
  | none => none
  | some (x2, st) => st.internE2 (K x2)

/-- Two children walked in order, then the node interned (`app`, `lam`, `forallE`). -/
def desc2 (F : Run) (K : Handle → Handle → NodeE) (a x : Handle) (st : Store) : Option (Handle × Store) :=
  match F a st with
  | none => none
  | some (a2, st) =>
  match F x st with
  | none => none
  | some (x2, st) => st.internE2 (K a2 x2)

/-- Three children walked in order, then the node interned (`letE`). -/
def desc3 (F : Run) (K : Handle → Handle → Handle → NodeE) (t v x : Handle) (st : Store) :
    Option (Handle × Store) :=
  match F t st with
  | none => none
  | some (t2, st) =>
  match F v st with
  | none => none
  | some (v2, st) =>
  match F x st with
  | none => none
  | some (x2, st) => st.internE2 (K t2 v2 x2)

/-- A walk that grows from a node that decodes. -/
def GrowsR (F : Run) (x : Handle) : Prop :=
  ∀ st r st1, st.WF → (st.decodeE x).isSome → F x st = some (r, st1) → GrowsTo st r st1

/-- A walk that rewalks: a run from `st` to `st1` answers the same from every well-formed `st2 ≥ st1`, keeping it. -/
def RewalkR (F : Run) (x : Handle) : Prop :=
  ∀ st r st1, st.WF → (st.decodeE x).isSome → F x st = some (r, st1) →
    ∀ st2, Ext st1 st2 → st2.WF → F x st2 = some (r, st2)

theorem desc1_grows {F : Run} {K : Handle → NodeE} {x : Handle} {st : Store} {r : Handle} {st1 : Store}
    (hF : GrowsR F x) (hK : ∀ st', Ext st st' → ∀ x2, (st'.decodeE x2).isSome → st'.KidsOK (.e (K x2)))
    (hwf : st.WF) (kx : (st.decodeE x).isSome) (hrun : desc1 F K x st = some (r, st1)) : GrowsTo st r st1 := by
  unfold desc1 at hrun
  cases h1 : F x st with
  | none => rw [h1] at hrun; cases hrun
  | some p1 =>
    obtain ⟨x2, st₁⟩ := p1
    rw [h1] at hrun; simp only at hrun
    obtain ⟨w1, e1, d1⟩ := hF st x2 st₁ hwf kx h1
    obtain ⟨w2, e2, d2⟩ := GrowsTo.intern w1 hrun (hK st₁ e1 x2 d1)
    exact ⟨w2, e1.trans e2, d2⟩

theorem desc2_grows {F : Run} {K : Handle → Handle → NodeE} {a x : Handle} {st : Store} {r : Handle}
    {st1 : Store} (hFa : GrowsR F a) (hFx : GrowsR F x)
    (hK : ∀ (st' : Store) a2 x2, (st'.decodeE a2).isSome → (st'.decodeE x2).isSome → st'.KidsOK (.e (K a2 x2)))
    (hwf : st.WF) (ka : (st.decodeE a).isSome) (kx : (st.decodeE x).isSome)
    (hrun : desc2 F K a x st = some (r, st1)) : GrowsTo st r st1 := by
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
      obtain ⟨w3, e3, d3⟩ := GrowsTo.intern w2 hrun (hK st₂ a2 x2 (isSome_ext e2 d1) d2)
      exact ⟨w3, (e1.trans e2).trans e3, d3⟩

theorem desc3_grows {F : Run} {K : Handle → Handle → Handle → NodeE} {t v x : Handle} {st : Store}
    {r : Handle} {st1 : Store} (hFt : GrowsR F t) (hFv : GrowsR F v) (hFx : GrowsR F x)
    (hK : ∀ (st' : Store) t2 v2 x2, (st'.decodeE t2).isSome → (st'.decodeE v2).isSome →
      (st'.decodeE x2).isSome → st'.KidsOK (.e (K t2 v2 x2)))
    (hwf : st.WF) (kt : (st.decodeE t).isSome) (kv : (st.decodeE v).isSome) (kx : (st.decodeE x).isSome)
    (hrun : desc3 F K t v x st = some (r, st1)) : GrowsTo st r st1 := by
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
        obtain ⟨w4, e4, d4⟩ := GrowsTo.intern w3 hrun
          (hK st₃ t2 v2 x2 (isSome_ext (e2.trans e3) d1) (isSome_ext e3 d2) d3)
        exact ⟨w4, ((e1.trans e2).trans e3).trans e4, d4⟩

theorem desc1_rewalk {F : Run} {K : Handle → NodeE} {x : Handle} {st : Store} {r : Handle} {st1 : Store}
    (gF : GrowsR F x) (rF : RewalkR F x) (hwf : st.WF) (kx : (st.decodeE x).isSome)
    (hrun : desc1 F K x st = some (r, st1)) {st2 : Store} (hx : Ext st1 st2) (hwf2 : st2.WF) :
    desc1 F K x st2 = some (r, st2) := by
  unfold desc1 at hrun ⊢
  cases h1 : F x st with
  | none => rw [h1] at hrun; cases hrun
  | some p1 =>
    obtain ⟨x2, st₁⟩ := p1
    rw [h1] at hrun; simp only at hrun
    have g1 := gF st x2 st₁ hwf kx h1
    have e2 := internE_ext g1.1 hrun
    rw [rF st x2 st₁ hwf kx h1 st2 (e2.trans hx) hwf2]
    simp only
    exact internE_found hwf2 hx (internE_node g1.1 hrun)

theorem desc2_rewalk {F : Run} {K : Handle → Handle → NodeE} {a x : Handle} {st : Store} {r : Handle}
    {st1 : Store} (gFa : GrowsR F a) (gFx : GrowsR F x) (rFa : RewalkR F a) (rFx : RewalkR F x)
    (hwf : st.WF) (ka : (st.decodeE a).isSome) (kx : (st.decodeE x).isSome)
    (hrun : desc2 F K a x st = some (r, st1)) {st2 : Store} (hx : Ext st1 st2) (hwf2 : st2.WF) :
    desc2 F K a x st2 = some (r, st2) := by
  unfold desc2 at hrun ⊢
  cases h1 : F a st with
  | none => rw [h1] at hrun; cases hrun
  | some p1 =>
    obtain ⟨a2, st₁⟩ := p1
    rw [h1] at hrun; simp only at hrun
    have g1 := gFa st a2 st₁ hwf ka h1
    cases h2 : F x st₁ with
    | none => rw [h2] at hrun; cases hrun
    | some p2 =>
      obtain ⟨x2, st₂⟩ := p2
      rw [h2] at hrun; simp only at hrun
      have g2 := gFx st₁ x2 st₂ g1.1 (isSome_ext g1.2.1 kx) h2
      have e3 := internE_ext g2.1 hrun
      rw [rFa st a2 st₁ hwf ka h1 st2 ((g2.2.1.trans e3).trans hx) hwf2]
      simp only
      rw [rFx st₁ x2 st₂ g1.1 (isSome_ext g1.2.1 kx) h2 st2 (e3.trans hx) hwf2]
      simp only
      exact internE_found hwf2 hx (internE_node g2.1 hrun)

theorem desc3_rewalk {F : Run} {K : Handle → Handle → Handle → NodeE} {t v x : Handle} {st : Store}
    {r : Handle} {st1 : Store} (gFt : GrowsR F t) (gFv : GrowsR F v) (gFx : GrowsR F x)
    (rFt : RewalkR F t) (rFv : RewalkR F v) (rFx : RewalkR F x)
    (hwf : st.WF) (kt : (st.decodeE t).isSome) (kv : (st.decodeE v).isSome) (kx : (st.decodeE x).isSome)
    (hrun : desc3 F K t v x st = some (r, st1)) {st2 : Store} (hx : Ext st1 st2) (hwf2 : st2.WF) :
    desc3 F K t v x st2 = some (r, st2) := by
  unfold desc3 at hrun ⊢
  cases h1 : F t st with
  | none => rw [h1] at hrun; cases hrun
  | some p1 =>
    obtain ⟨t2, st₁⟩ := p1
    rw [h1] at hrun; simp only at hrun
    have g1 := gFt st t2 st₁ hwf kt h1
    cases h2 : F v st₁ with
    | none => rw [h2] at hrun; cases hrun
    | some p2 =>
      obtain ⟨v2, st₂⟩ := p2
      rw [h2] at hrun; simp only at hrun
      have g2 := gFv st₁ v2 st₂ g1.1 (isSome_ext g1.2.1 kv) h2
      cases h3 : F x st₂ with
      | none => rw [h3] at hrun; cases hrun
      | some p3 =>
        obtain ⟨x2, st₃⟩ := p3
        rw [h3] at hrun; simp only at hrun
        have g3 := gFx st₂ x2 st₃ g2.1 (isSome_ext (g1.2.1.trans g2.2.1) kx) h3
        have e4 := internE_ext g3.1 hrun
        rw [rFt st t2 st₁ hwf kt h1 st2 (((g2.2.1.trans g3.2.1).trans e4).trans hx) hwf2]
        simp only
        rw [rFv st₁ v2 st₂ g1.1 (isSome_ext g1.2.1 kv) h2 st2 ((g3.2.1.trans e4).trans hx) hwf2]
        simp only
        rw [rFx st₂ x2 st₃ g2.1 (isSome_ext (g1.2.1.trans g2.2.1) kx) h3 st2 (e4.trans hx) hwf2]
        simp only
        exact internE_found hwf2 hx (internE_node g3.1 hrun)

theorem desc1_inv {F : Run} {K : Handle → NodeE} {x : Handle} {st : Store} {r : Handle} {st1 : Store}
    (hrun : desc1 F K x st = some (r, st1)) :
    ∃ x2 st₁, F x st = some (x2, st₁) ∧ st₁.internE2 (K x2) = some (r, st1) := by
  unfold desc1 at hrun
  cases h1 : F x st with
  | none => rw [h1] at hrun; cases hrun
  | some p => obtain ⟨x2, st₁⟩ := p; rw [h1] at hrun; exact ⟨x2, st₁, rfl, hrun⟩

theorem desc2_inv {F : Run} {K : Handle → Handle → NodeE} {a x : Handle} {st : Store} {r : Handle}
    {st1 : Store} (hrun : desc2 F K a x st = some (r, st1)) :
    ∃ a2 st₁ x2 st₂, F a st = some (a2, st₁) ∧ F x st₁ = some (x2, st₂) ∧
      st₂.internE2 (K a2 x2) = some (r, st1) := by
  unfold desc2 at hrun
  cases h1 : F a st with
  | none => rw [h1] at hrun; cases hrun
  | some p =>
    obtain ⟨a2, st₁⟩ := p
    rw [h1] at hrun; dsimp only at hrun
    cases h2 : F x st₁ with
    | none => rw [h2] at hrun; cases hrun
    | some q => obtain ⟨x2, st₂⟩ := q; rw [h2] at hrun; exact ⟨a2, st₁, x2, st₂, rfl, h2, hrun⟩

theorem desc3_inv {F : Run} {K : Handle → Handle → Handle → NodeE} {t v x : Handle} {st : Store} {r : Handle}
    {st1 : Store} (hrun : desc3 F K t v x st = some (r, st1)) :
    ∃ t2 st₁ v2 st₂ x2 st₃, F t st = some (t2, st₁) ∧ F v st₁ = some (v2, st₂) ∧ F x st₂ = some (x2, st₃) ∧
      st₃.internE2 (K t2 v2 x2) = some (r, st1) := by
  unfold desc3 at hrun
  cases h1 : F t st with
  | none => rw [h1] at hrun; cases hrun
  | some p =>
    obtain ⟨t2, st₁⟩ := p
    rw [h1] at hrun; dsimp only at hrun
    cases h2 : F v st₁ with
    | none => rw [h2] at hrun; cases hrun
    | some q =>
      obtain ⟨v2, st₂⟩ := q
      rw [h2] at hrun; dsimp only at hrun
      cases h3 : F x st₂ with
      | none => rw [h3] at hrun; cases hrun
      | some w => obtain ⟨x2, st₃⟩ := w; rw [h3] at hrun; exact ⟨t2, st₁, v2, st₂, x2, st₃, rfl, h2, h3, hrun⟩

end Desc

/-! ## `rapp`'s compound cases in the descent form -/

section DescForms

variable (names : List Handle) (us : Handle) (b n : Nat)

theorem rapp_app_d {st : Store} {h a x : Handle} (hv : st.viewE? h = some (.app a x)) :
    rapp names us b n h st =
      match appHoleS names us b n h st with
      | none => none
      | some (some r, st') => some (r, st')
      | some (none, st) =>
        if a < h then if x < h then desc2 (rapp names us b n) .app a x st else none else none := by
  rw [rapp_app names us b n hv]; rfl

theorem rapp_lam_d {st : Store} {h t bd : Handle} (hv : st.viewE? h = some (.lam t bd)) :
    rapp names us b n h st =
      if t < h then if bd < h then desc2 (rapp names us b n) .lam t bd st else none else none := by
  rw [rapp_lam names us b n hv]; rfl

theorem rapp_pi_d {st : Store} {h t bd : Handle} (hv : st.viewE? h = some (.forallE t bd)) :
    rapp names us b n h st =
      if t < h then if bd < h then desc2 (rapp names us b n) .forallE t bd st else none else none := by
  rw [rapp_pi names us b n hv]; rfl

theorem rapp_let_d {st : Store} {h t v bd : Handle} (hv : st.viewE? h = some (.letE t v bd)) :
    rapp names us b n h st =
      if t < h then if v < h then if bd < h then desc3 (rapp names us b n) .letE t v bd st
      else none else none else none := by
  rw [rapp_let names us b n hv]; rfl

theorem rapp_proj_d {st : Store} {h s x : Handle} {i : Nat} (hv : st.viewE? h = some (.proj s i x)) :
    rapp names us b n h st = if x < h then desc1 (rapp names us b n) (.proj s i) x st else none := by
  rw [rapp_proj names us b n hv]; rfl

end DescForms

/-! ## 3. GROWS -/

section GrowsF2

variable (names : List Handle) (us : Handle) (b n : Nat)

/-- `canonSubS` either leaves the store as it is and answers `none`, or grows it to a node that decodes. -/
theorem canonSubS_cases {st st' : Store} {c v : Handle} {o : Option Handle} (hwf : st.WF)
    (hrun : canonSubS names us n c v st = some (o, st')) :
    (o = none ∧ st' = st) ∨ (∃ r, o = some r ∧ GrowsTo st r st') := by
  rw [canonSubS_eq] at hrun
  split at hrun
  · cases hm : names.findIdx? (· == c) with
    | none => rw [hm] at hrun; cases hrun; exact Or.inl ⟨rfl, rfl⟩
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
            obtain ⟨w3, x3, d3⟩ := internFVar2_spec w2 d2 (mkFVar2_ok hf).2
            exact Or.inr ⟨r, rfl, w3, (x1.trans x2).trans x3, by rw [d3]; rfl⟩
  · cases hrun; exact Or.inl ⟨rfl, rfl⟩

/-- `appHoleS` either leaves the store as it is and answers `none`, or grows it to a node that decodes. -/
theorem appHoleS_cases {st st' : Store} {e : Handle} {o : Option Handle} (hwf : st.WF)
    (hrun : appHoleS names us b n e st = some (o, st')) :
    (o = none ∧ st' = st) ∨ (∃ r, o = some r ∧ GrowsTo st r st') := by
  rw [appHoleS_eq] at hrun
  cases hp : phAppS b st e n with
  | none => rw [hp] at hrun; cases hrun
  | some q =>
    rw [hp] at hrun
    cases q with
    | none => cases hrun; exact Or.inl ⟨rfl, rfl⟩
    | some cvF2 => obtain ⟨c, v⟩ := cvF2; exact canonSubS_cases names us n hwf hrun

/-- **`canonSubS` grows**: `WF` kept, the store only grows, a `some` result decodes. -/
theorem canonSubS_grows {st st' : Store} {c v : Handle} {o : Option Handle} (hwf : st.WF)
    (hrun : canonSubS names us n c v st = some (o, st')) :
    st'.WF ∧ Ext st st' ∧ ∀ r, o = some r → (st'.decodeE r).isSome := by
  rcases canonSubS_cases names us n hwf hrun with ⟨rfl, rfl⟩ | ⟨r, rfl, g⟩
  · exact ⟨hwf, Ext.refl _, fun r h => nomatch h⟩
  · exact ⟨g.1, g.2.1, fun r' h => by cases h; exact g.2.2⟩

/-- **`appHoleS` grows**: `WF` kept, the store only grows, a `some` result decodes. -/
theorem appHoleS_grows {st st' : Store} {e : Handle} {o : Option Handle} (hwf : st.WF)
    (hrun : appHoleS names us b n e st = some (o, st')) :
    st'.WF ∧ Ext st st' ∧ ∀ r, o = some r → (st'.decodeE r).isSome := by
  rcases appHoleS_cases names us b n hwf hrun with ⟨rfl, rfl⟩ | ⟨r, rfl, g⟩
  · exact ⟨hwf, Ext.refl _, fun r h => nomatch h⟩
  · exact ⟨g.1, g.2.1, fun r' h => by cases h; exact g.2.2⟩

/-- The expression children of a node of a well-formed store are below it (`Store.WF.kids_lt`). -/
theorem kid_lt {st : Store} (hwf : st.WF) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) {c : Handle}
    (hc : c ∈ (Node.e v).kids) : c < h :=
  hwf.kids_lt (node?_of_viewE hv) c hc

/-- **`rapp` grows**: from a well-formed store at a node that decodes, a run keeps `WF`, only grows the store,
and its result decodes. -/
theorem rapp_grows : ∀ (h : Handle) (st : Store) (r : Handle) (st1 : Store),
    st.WF → (st.decodeE h).isSome → rapp names us b n h st = some (r, st1) → GrowsTo st r st1 := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro st r st1 hwf hd hrun
  obtain ⟨v, hv⟩ := view_of_isSome hd
  have gr : ∀ c, c < h → GrowsR (rapp names us b n) c := fun c hc => ih c hc
  cases v with
  | const c u =>
    rw [rapp_const names us b n hv] at hrun
    cases hA : appHoleS names us b n h st with
    | none => rw [hA] at hrun; cases hrun
    | some p =>
      obtain ⟨o, st'⟩ := p
      rcases appHoleS_cases names us b n hwf hA with ⟨rfl, rfl⟩ | ⟨r', rfl, g⟩
      · rw [hA] at hrun; cases hrun; exact GrowsTo.refl hwf hd
      · rw [hA] at hrun; cases hrun; exact g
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
        exact desc2_grows (K := NodeE.app) (gr a la) (gr x lx) (fun _ _ _ h1 h2 => ⟨h1, h2⟩) hwf ka kx hrun
      · rw [hA] at hrun; cases hrun; exact g
  | lam t bd =>
    obtain ⟨kt, kb⟩ := kids_lam hwf hv
    have lt : t < h := kid_lt hwf hv (by simp [Node.kids])
    have lb : bd < h := kid_lt hwf hv (by simp [Node.kids])
    rw [rapp_lam_d names us b n hv, ite_eq_left lt, ite_eq_left lb] at hrun
    exact desc2_grows (K := NodeE.lam) (gr t lt) (gr bd lb) (fun _ _ _ h1 h2 => ⟨h1, h2⟩) hwf kt kb hrun
  | forallE t bd =>
    obtain ⟨kt, kb⟩ := kids_forallE hwf hv
    have lt : t < h := kid_lt hwf hv (by simp [Node.kids])
    have lb : bd < h := kid_lt hwf hv (by simp [Node.kids])
    rw [rapp_pi_d names us b n hv, ite_eq_left lt, ite_eq_left lb] at hrun
    exact desc2_grows (K := NodeE.forallE) (gr t lt) (gr bd lb) (fun _ _ _ h1 h2 => ⟨h1, h2⟩) hwf kt kb hrun
  | letE t w bd =>
    obtain ⟨kt, kw, kb⟩ := kids_letE hwf hv
    have lt : t < h := kid_lt hwf hv (by simp [Node.kids])
    have lw' : w < h := kid_lt hwf hv (by simp [Node.kids])
    have lb : bd < h := kid_lt hwf hv (by simp [Node.kids])
    rw [rapp_let_d names us b n hv, ite_eq_left lt, ite_eq_left lw', ite_eq_left lb] at hrun
    exact desc3_grows (K := NodeE.letE) (gr t lt) (gr w lw') (gr bd lb) (fun _ _ _ _ h1 h2 h3 => ⟨h1, h2, h3⟩) hwf kt kw kb hrun
  | proj s i x =>
    obtain ⟨ks, kx⟩ := kids_proj hwf hv
    have lx : x < h := kid_lt hwf hv (by simp [Node.kids])
    rw [rapp_proj_d names us b n hv, ite_eq_left lx] at hrun
    exact desc1_grows (K := NodeE.proj s i) (gr x lx) (fun st' e x2 d => ⟨isSomeN_ext e ks, d⟩) hwf kx hrun
  | bvar _ => rw [rapp_leaf names us b n hv trivial] at hrun; cases hrun; exact GrowsTo.refl hwf hd
  | fvar _ _ => rw [rapp_leaf names us b n hv trivial] at hrun; cases hrun; exact GrowsTo.refl hwf hd
  | sort _ => rw [rapp_leaf names us b n hv trivial] at hrun; cases hrun; exact GrowsTo.refl hwf hd
  | natLit _ => rw [rapp_leaf names us b n hv trivial] at hrun; cases hrun; exact GrowsTo.refl hwf hd
  | strLit _ => rw [rapp_leaf names us b n hv trivial] at hrun; cases hrun; exact GrowsTo.refl hwf hd

end GrowsF2

/-! ## 4. REWALK -/

section Rewalk

variable (names : List Handle) (us : Handle) (b n : Nat)

/-- **`canonSubS` rewalks**: a run from `st` to `st1` answers the same from every well-formed `st2 ≥ st1`, and
leaves `st2` as it is (every node it interns is found). -/
theorem canonSubS_rewalk {st st1 : Store} (hwf : st.WF) {c v : Handle} {o : Option Handle}
    (hrun : canonSubS names us n c v st = some (o, st1)) {st2 : Store} (hx : Ext st1 st2) (hwf2 : st2.WF) :
    canonSubS names us n c v st2 = some (o, st2) := by
  rw [canonSubS_eq] at hrun ⊢
  by_cases hvu : v = us
  · rw [ite_eq_left hvu] at hrun ⊢
    cases hm : names.findIdx? (· == c) with
    | none => rw [hm] at hrun; cases hrun; rfl
    | some m =>
      rw [hm] at hrun
      simp only at hrun ⊢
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
            obtain ⟨w3, x3, d3⟩ := internFVar2_spec w2 d2 (mkFVar2_ok hf).2
            have f1 : st2.mkLZero2 = some (z, st2) :=
              internAny_found hwf2 ((x2.trans x3).trans hx) (internAny_node hwf hz)
            have f2 : st2.mkSort2 z = some (s, st2) :=
              internAny_found hwf2 (x3.trans hx) (internAny_node w1 hs)
            have f3 : st2.mkFVar2 (n + m) s = some (r, st2) := by
              unfold Store.mkFVar2
              rw [ite_eq_left (mkFVar2_ok hf).1]
              exact internAny_found hwf2 hx (internAny_node w2 (mkFVar2_ok hf).2)
            rw [f1]; simp only; rw [f2]; simp only; rw [f3]
  · rw [ite_eq_right hvu] at hrun ⊢; cases hrun; rfl

/-- **`appHoleS` rewalks.** -/
theorem appHoleS_rewalk {st st1 : Store} (hwf : st.WF) {e : Handle} (hd : (st.decodeE e).isSome)
    {o : Option Handle} (hrun : appHoleS names us b n e st = some (o, st1)) {st2 : Store} (hx : Ext st1 st2)
    (hwf2 : st2.WF) : appHoleS names us b n e st2 = some (o, st2) := by
  have hx0 : Ext st st2 := (appHoleS_grows names us b n hwf hrun).2.1.trans hx
  rw [appHoleS_eq] at hrun ⊢
  rw [phAppS_ext b hwf hx0 n e hd]
  cases hp : phAppS b st e n with
  | none => rw [hp] at hrun; cases hrun
  | some q =>
    rw [hp] at hrun
    cases q with
    | none => cases hrun; rfl
    | some cvF2 => obtain ⟨c, v⟩ := cvF2; exact canonSubS_rewalk names us n hwf hrun hx hwf2

/-- **`rapp` rewalks**: a run that succeeded from `st` (ending at `st1`) succeeds from every well-formed
`st2 ≥ st1` with the same handle and no change of `st2`. -/
theorem rapp_rewalk : ∀ (h : Handle) (st : Store) (r : Handle) (st1 : Store),
    st.WF → (st.decodeE h).isSome → rapp names us b n h st = some (r, st1) →
    ∀ st2 : Store, Ext st1 st2 → st2.WF → rapp names us b n h st2 = some (r, st2) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro st r st1 hwf hd hrun st2 hx2 hwf2
  have hg := rapp_grows names us b n h st r st1 hwf hd hrun
  have hx02 : Ext st st2 := hg.2.1.trans hx2
  obtain ⟨v, hv⟩ := view_of_isSome hd
  have hv2 := hx02.viewE? hv
  have gr : ∀ c, c < h → GrowsR (rapp names us b n) c := fun c _ => rapp_grows names us b n c
  have rw' : ∀ c, c < h → RewalkR (rapp names us b n) c := fun c hc => ih c hc
  cases v with
  | const c u =>
    rw [rapp_const names us b n hv] at hrun
    rw [rapp_const names us b n hv2]
    cases hA : appHoleS names us b n h st with
    | none => rw [hA] at hrun; cases hrun
    | some p =>
      obtain ⟨o, st'⟩ := p
      rcases appHoleS_cases names us b n hwf hA with ⟨rfl, rfl⟩ | ⟨r', rfl, g⟩
      · rw [hA] at hrun; cases hrun; rw [appHoleS_rewalk names us b n hwf hd hA hx2 hwf2]
      · rw [hA] at hrun; cases hrun; rw [appHoleS_rewalk names us b n hwf hd hA hx2 hwf2]
  | app a x =>
    obtain ⟨ka, kx⟩ := kids_app hwf hv
    have la : a < h := kid_lt hwf hv (by simp [Node.kids])
    have lx : x < h := kid_lt hwf hv (by simp [Node.kids])
    rw [rapp_app_d names us b n hv] at hrun
    rw [rapp_app_d names us b n hv2]
    cases hA : appHoleS names us b n h st with
    | none => rw [hA] at hrun; cases hrun
    | some p =>
      obtain ⟨o, st'⟩ := p
      rcases appHoleS_cases names us b n hwf hA with ⟨rfl, rfl⟩ | ⟨r', rfl, g⟩
      · rw [hA] at hrun; simp only [ite_eq_left la, ite_eq_left lx] at hrun
        rw [appHoleS_rewalk names us b n hwf hd hA hx02 hwf2]; simp only [ite_eq_left la, ite_eq_left lx]
        exact desc2_rewalk (gr a la) (gr x lx) (rw' a la) (rw' x lx) hwf ka kx hrun hx2 hwf2
      · rw [hA] at hrun; cases hrun; rw [appHoleS_rewalk names us b n hwf hd hA hx2 hwf2]
  | lam t bd =>
    obtain ⟨kt, kb⟩ := kids_lam hwf hv
    have lt : t < h := kid_lt hwf hv (by simp [Node.kids])
    have lb : bd < h := kid_lt hwf hv (by simp [Node.kids])
    rw [rapp_lam_d names us b n hv, ite_eq_left lt, ite_eq_left lb] at hrun
    rw [rapp_lam_d names us b n hv2, ite_eq_left lt, ite_eq_left lb]
    exact desc2_rewalk (gr t lt) (gr bd lb) (rw' t lt) (rw' bd lb) hwf kt kb hrun hx2 hwf2
  | forallE t bd =>
    obtain ⟨kt, kb⟩ := kids_forallE hwf hv
    have lt : t < h := kid_lt hwf hv (by simp [Node.kids])
    have lb : bd < h := kid_lt hwf hv (by simp [Node.kids])
    rw [rapp_pi_d names us b n hv, ite_eq_left lt, ite_eq_left lb] at hrun
    rw [rapp_pi_d names us b n hv2, ite_eq_left lt, ite_eq_left lb]
    exact desc2_rewalk (gr t lt) (gr bd lb) (rw' t lt) (rw' bd lb) hwf kt kb hrun hx2 hwf2
  | letE t w bd =>
    obtain ⟨kt, kw, kb⟩ := kids_letE hwf hv
    have lt : t < h := kid_lt hwf hv (by simp [Node.kids])
    have lw' : w < h := kid_lt hwf hv (by simp [Node.kids])
    have lb : bd < h := kid_lt hwf hv (by simp [Node.kids])
    rw [rapp_let_d names us b n hv, ite_eq_left lt, ite_eq_left lw', ite_eq_left lb] at hrun
    rw [rapp_let_d names us b n hv2, ite_eq_left lt, ite_eq_left lw', ite_eq_left lb]
    exact desc3_rewalk (gr t lt) (gr w lw') (gr bd lb) (rw' t lt) (rw' w lw') (rw' bd lb) hwf kt kw kb hrun
      hx2 hwf2
  | proj s i x =>
    obtain ⟨ks, kx⟩ := kids_proj hwf hv
    have lx : x < h := kid_lt hwf hv (by simp [Node.kids])
    rw [rapp_proj_d names us b n hv, ite_eq_left lx] at hrun
    rw [rapp_proj_d names us b n hv2, ite_eq_left lx]
    exact desc1_rewalk (gr x lx) (rw' x lx) hwf kx hrun hx2 hwf2
  | bvar _ => rw [rapp_leaf names us b n hv trivial] at hrun; cases hrun; exact rapp_leaf names us b n hv2 trivial
  | fvar _ _ => rw [rapp_leaf names us b n hv trivial] at hrun; cases hrun; exact rapp_leaf names us b n hv2 trivial
  | sort _ => rw [rapp_leaf names us b n hv trivial] at hrun; cases hrun; exact rapp_leaf names us b n hv2 trivial
  | natLit _ => rw [rapp_leaf names us b n hv trivial] at hrun; cases hrun; exact rapp_leaf names us b n hv2 trivial
  | strLit _ => rw [rapp_leaf names us b n hv trivial] at hrun; cases hrun; exact rapp_leaf names us b n hv2 trivial

/-- A memo entry `h ↦ r` of `replaceApps` is STABLE at `st`: the memo-free walk from `st` returns `r` and leaves
`st` as it is. -/
def StableA (st : Store) (h r : Handle) : Prop := rapp names us b n h st = some (r, st)

/-- A run that succeeded starts at a node. -/
theorem isSome_of_rapp {st : Store} {h : Handle} {p : Handle × Store} (hwf : st.WF)
    (hrun : rapp names us b n h st = some p) : (st.decodeE h).isSome := by
  cases hv : st.viewE? h with
  | none => rw [rapp_none names us b n hv] at hrun; cases hrun
  | some v => exact decodeE_isSome_view hwf hv

/-- A run's own result is stable at its own store, and at every larger well-formed store. -/
theorem StableA.of_run {st : Store} {h r : Handle} {st1 : Store} (hwf : st.WF)
    (hrun : rapp names us b n h st = some (r, st1)) {st2 : Store} (hx : Ext st1 st2) (hwf2 : st2.WF) :
    StableA names us b n st2 h r :=
  rapp_rewalk names us b n h st r st1 hwf (isSome_of_rapp names us b n hwf hrun) hrun st2 hx hwf2

theorem StableA.self {st : Store} {h r : Handle} {st1 : Store} (hwf : st.WF)
    (hrun : rapp names us b n h st = some (r, st1)) : StableA names us b n st1 h r :=
  StableA.of_run names us b n hwf hrun (Ext.refl _)
    (rapp_grows names us b n h st r st1 hwf (isSome_of_rapp names us b n hwf hrun) hrun).1

/-- A stable entry stays stable as the store grows. -/
theorem StableA.mono {st : Store} {h r : Handle} (hs : StableA names us b n st h r) (hwf : st.WF) {st2 : Store}
    (hx : Ext st st2) (hwf2 : st2.WF) : StableA names us b n st2 h r :=
  StableA.of_run names us b n hwf hs hx hwf2

end Rewalk

/-! ## 5. The link to M4b: the reads, at any state with an `IndCtx` -/

section LinkRead

variable {σ : Type} [IndCtx σ]

/-- The tag `tagOf` reads off an expression node. -/
def tagV : NodeE → ETag
  | .bvar _ => .bvar
  | .fvar _ _ => .fvar
  | .sort _ => .sort
  | .const _ _ => .const
  | .app _ _ => .app
  | .lam _ _ => .lam
  | .forallE _ _ => .forallE
  | .letE _ _ _ => .letE
  | .natLit _ | .strLit _ => .lit
  | .proj _ _ _ => .proj

theorem tagOf_run {s : σ} {h : Handle} {v : NodeE} (hv : (IndCtx.store s).viewE? h = some v) :
    (tagOf (σ := σ) h).run s = .ok (tagV v, s) := by
  simp only [tagOf, getStore, StateT.run_bind, StateT.run_get, StateT.run_pure, WalkPureAux.pure_ok,
    WalkPureAux.ok_bind]
  rw [hv]
  cases v <;> rfl

theorem viewConst_run {s : σ} {h c u : Handle} (hv : (IndCtx.store s).viewE? h = some (.const c u)) :
    (viewConst (σ := σ) h).run s = .ok (some (c, u), s) := by
  simp only [viewConst, getStore, StateT.run_bind, StateT.run_get, StateT.run_pure, WalkPureAux.pure_ok,
    WalkPureAux.ok_bind]
  rw [hv]; rfl

theorem viewApp_run {s : σ} {h f a : Handle} (hv : (IndCtx.store s).viewE? h = some (.app f a)) :
    (viewApp (σ := σ) h).run s = .ok (some (f, a), s) := by
  simp only [viewApp, getStore, StateT.run_bind, StateT.run_get, StateT.run_pure, WalkPureAux.pure_ok,
    WalkPureAux.ok_bind]
  rw [hv]; rfl

theorem viewFVarIdx_run {s : σ} {h : Handle} {j : Nat} {t : Handle}
    (hv : (IndCtx.store s).viewE? h = some (.fvar j t)) :
    (viewFVarIdx (σ := σ) h).run s = .ok (some j, s) := by
  simp only [viewFVarIdx, getStore, StateT.run_bind, StateT.run_get, StateT.run_pure, WalkPureAux.pure_ok,
    WalkPureAux.ok_bind]
  rw [hv]; rfl

omit [IndCtx σ] in
/-- A step that answers `.ok` is bound. -/
theorem bind_run_ok {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ} {a : α}
    (hx : x.run s = .ok (a, s')) : (x >>= f).run s = (f a).run s' := by
  rw [StateT.run_bind, hx]; rfl

/-- **`phApp?` is `phAppS`** (it reads only: the state is kept), at any state. -/
theorem phApp_run' (b : Nat) {s : σ} : ∀ (n : Nat) (e : Handle) (o : Option (Handle × Handle)),
    phAppS b (IndCtx.store s) e n = some o → (phApp? (σ := σ) b e n).run s = .ok (o, s) := by
  intro n
  induction n with
  | zero =>
    intro e o hp
    cases hv : (IndCtx.store s).viewE? e with
    | none => rw [phAppS_none b hv] at hp; cases hp
    | some v =>
      rw [phAppS_zero b hv] at hp
      simp only [phApp?]
      rw [bind_run_ok (tagOf_run hv)]
      cases v with
      | const c u =>
        cases hp
        split
        · rw [bind_run_ok (viewConst_run hv)]; rfl
        · rename_i hc; exact (hc rfl).elim
      | _ =>
        cases hp
        split
        · rename_i hc; simp [tagV] at hc
        · rfl
  | succ n ih =>
    intro e o hp
    cases hv : (IndCtx.store s).viewE? e with
    | none => rw [phAppS_none b hv] at hp; cases hp
    | some v =>
      rw [phAppS_succ b n hv] at hp
      simp only [phApp?]
      rw [bind_run_ok (tagOf_run hv)]
      cases v with
      | app f a =>
        split
        · rw [bind_run_ok (viewApp_run hv)]
          simp only at hp
          cases hva : (IndCtx.store s).viewE? a with
          | none => rw [hva] at hp; cases hp
          | some w =>
            rw [hva] at hp
            dsimp only
            rw [bind_run_ok (tagOf_run hva)]
            cases w with
            | fvar j t =>
              split
              · rw [bind_run_ok (viewFVarIdx_run hva)]
                simp only at hp
                dsimp only
                by_cases hj : j = b + n
                · rw [ite_eq_left hj] at hp
                  have : (j == b + n) = true := beq_iff_eq.mpr hj
                  rw [ite_eq_left this]
                  exact ih f o hp
                · rw [ite_eq_right hj] at hp
                  cases hp
                  have : ¬ (j == b + n) = true := fun h => hj (beq_iff_eq.mp h)
                  rw [ite_eq_right this]
                  rfl
              · rename_i hc; exact (hc rfl).elim
            | _ =>
              cases hp
              split
              · rename_i hc; simp [tagV] at hc
              · rfl
        · rename_i hc; exact (hc rfl).elim
      | _ =>
        cases hp
        split
        · rename_i hc; simp [tagV] at hc
        · rfl

end LinkRead

/-! ## 5. The link to M4b at `RState` -/

/-- The state with its store replaced. -/
def upd (s : RState) (st : Store) : RState := { s with store := st }

theorem upd_upd (s : RState) (a c : Store) : upd (upd s a) c = upd s c := rfl
theorem upd_self (s : RState) : upd s s.store = s := rfl

/-- Every entry of a memo of `replaceApps` is stable at `st`. -/
def MemoA (names : List Handle) (us : Handle) (b n : Nat) (st : Store) (m : Std.HashMap Handle Handle) : Prop :=
  ∀ k r, m[k]? = some r → StableA names us b n st k r

section LinkR

variable (names : List Handle) (us : Handle) (b n : Nat)
variable (I : IndCtx RState) (hs : ∀ s, I.store s = s.store) (hss : ∀ s st, I.setStore s st = { s with store := st })

theorem MemoA.mono {st : Store} {m : Std.HashMap Handle Handle} (hm : MemoA names us b n st m) (hwf : st.WF)
    {st2 : Store} (hx : Ext st st2) (hwf2 : st2.WF) : MemoA names us b n st2 m :=
  fun k r hk => (hm k r hk).mono names us b n hwf hx hwf2

theorem MemoA.ins {st : Store} {m : Std.HashMap Handle Handle} (hm : MemoA names us b n st m) {h r : Handle}
    (hs : StableA names us b n st h r) : MemoA names us b n st (m.insert h r) := by
  intro k r' hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i heq; cases hk; rw [← eq_of_beq heq]; exact hs
  · exact hm k r' hk

theorem MemoA.empty (st : Store) : MemoA names us b n st (∅ : Std.HashMap Handle Handle) := by
  intro k r hk; rw [Std.HashMap.getElem?_empty] at hk; cases hk

include hs hss in
theorem intern2_runR {s : RState} {v : Node} {r : Handle} {st' : Store} (hi : s.store.intern2 v = some (r, st'))
    (hc : v.chunk2 = false := by rfl) :
    (@Ind.internF2 RState I v).run s = .ok (r, upd s st') := by
  have hi' : (I.store s).intern2 v = some (r, st') := by rw [hs]; exact hi
  have hg : (@Ind.getStore RState I).run s = .ok (I.store s, s) := rfl
  simp only [Ind.internF2]
  rw [bind_run_ok hg]
  rw [hi']
  rw [bind_run_ok (s' := I.setStore s st') (a := PUnit.unit) rfl, hss]
  rfl

include hs hss in
/-- The block's maker of a variable at `RState`: M1's `mkFVar`, the store replaced. -/
theorem fvar_runR {s : RState} {i : Nat} {ty r : Handle} {st' : Store} (hi : s.store.mkFVar2 i ty = some (r, st')) :
    (@Ind.internFVarEF2 RState I i ty).run s = .ok (r, upd s st') := by
  have hi' : (I.store s).mkFVar2 i ty = some (r, st') := by rw [hs]; exact hi
  have hg : (@Ind.getStore RState I).run s = .ok (I.store s, s) := rfl
  simp only [Ind.internFVarEF2]
  rw [bind_run_ok hg]
  rw [hi']
  rw [bind_run_ok (s' := I.setStore s st') (a := PUnit.unit) rfl, hss]
  rfl

include hs hss in
theorem nestCanonSub_run {s : RState} {c v : Handle} {o : Option Handle} {st' : Store}
    (hrun : canonSubS names us n c v s.store = some (o, st')) :
    @Ind.nestCanonSubF2 RState I names us n c v s = .ok (o, { s with store := st' }) := by
  show (@Ind.nestCanonSubF2 RState I names us n c v).run s = .ok (o, upd s st')
  rw [canonSubS_eq] at hrun
  simp only [Ind.nestCanonSubF2]
  by_cases hvu : v = us
  · rw [ite_eq_left hvu] at hrun
    have hb : (v == us) = true := beq_iff_eq.mpr hvu
    rw [ite_eq_left hb]
    cases hm : names.findIdx? (· == c) with
    | none => rw [hm] at hrun; cases hrun; rfl
    | some m =>
      rw [hm] at hrun
      dsimp only at hrun ⊢
      cases hz : s.store.mkLZero2 with
      | none => rw [hz] at hrun; cases hrun
      | some p1 =>
        obtain ⟨z, st₁⟩ := p1
        rw [hz] at hrun; dsimp only at hrun
        cases hst : st₁.mkSort2 z with
        | none => rw [hst] at hrun; cases hrun
        | some p2 =>
          obtain ⟨sh, st₂⟩ := p2
          rw [hst] at hrun; dsimp only at hrun
          cases hf : st₂.mkFVar2 (n + m) sh with
          | none => rw [hf] at hrun; cases hrun
          | some p3 =>
            obtain ⟨r, st₃⟩ := p3
            rw [hf] at hrun
            cases hrun
            rw [bind_run_ok (x := @Ind.zeroLevelF2 RState I) (intern2_runR I hs hss hz)]
            rw [bind_run_ok (x := @Ind.internSortEF2 RState I z) (intern2_runR I hs hss (s := upd s st₁) hst)]
            rw [bind_run_ok (x := @Ind.internFVarEF2 RState I (n + m) sh) (fvar_runR I hs hss (s := upd (upd s st₁) st₂) hf)]
            rfl
  · rw [ite_eq_right hvu] at hrun
    have hb : ¬ (v == us) = true := fun h => hvu (beq_iff_eq.mp h)
    rw [ite_eq_right hb]
    cases hrun; rfl

include hs hss in
/-- **`appHole?` is `appHoleS`** at `RState`. -/
theorem appHole_run {s : RState} {e : Handle} {o : Option Handle} {st' : Store}
    (hrun : appHoleS names us b n e s.store = some (o, st')) :
    @Ind.appHole?F2 RState I names us b n e s = .ok (o, { s with store := st' }) := by
  show (@Ind.appHole?F2 RState I names us b n e).run s = .ok (o, upd s st')
  rw [appHoleS_eq] at hrun
  simp only [Ind.appHole?F2]
  cases hp : phAppS b s.store e n with
  | none => rw [hp] at hrun; cases hrun
  | some q =>
    rw [hp] at hrun
    rw [bind_run_ok (@phApp_run' RState I b s n e q (by rw [hs]; exact hp))]
    cases q with
    | none => cases hrun; rfl
    | some cvF2 =>
      obtain ⟨c, v⟩ := cvF2
      exact nestCanonSub_run names us n I hs hss hrun

include hs hss in
/-- `appHole?` at `RState`, in the `run` form with `upd`. -/
theorem appHole_runR {s : RState} {e : Handle} {o : Option Handle} {st' : Store}
    (hrun : appHoleS names us b n e s.store = some (o, st')) :
    (@Ind.appHole?F2 RState I names us b n e).run s = .ok (o, upd s st') :=
  appHole_run names us b n I hs hss hrun

include hs hss in
/-- An expression intern at `RState`, in the `run` form with `upd`. -/
theorem internE_runR {s : RState} {v : NodeE} {r : Handle} {st' : Store} (hi : s.store.internE2 v = some (r, st'))
    (hc : (Node.e v).chunk2 = false := by rfl) :
    (@Ind.internEF2 RState I v).run s = .ok (r, upd s st') :=
  intern2_runR I hs hss hi hc

include hs hss in
/-- **`replaceAppsGo` with a stable memo is `rapp`**, in the `run` form: the memo-free walk's handle and store,
and a memo whose entries stay stable. -/
theorem replaceAppsGo_runR : ∀ (fuel : Nat) (h : Handle) (s : RState) (memo : Std.HashMap Handle Handle)
    (r : Handle) (st' : Store), s.store.WF → h < 3 * fuel → MemoA names us b n s.store memo →
    rapp names us b n h s.store = some (r, st') →
    ∃ m', MemoA names us b n st' m' ∧
      (@Ind.replaceAppsGoF2 RState I names us b n memo fuel h).run s = .ok ((r, m'), upd s st')
  | 0, h, s, memo, r, st', _, hlt, _, _ => absurd hlt (Nat.not_lt_zero _)
  | fuel + 1, h, s, memo, r, st', hwf, hlt, hm, hrun => by
    have hd := isSome_of_rapp names us b n hwf hrun
    have hg := rapp_grows names us b n h s.store r st' hwf hd hrun
    have hst : StableA names us b n st' h r := StableA.self names us b n hwf hrun
    have hmm : MemoA names us b n st' memo := hm.mono names us b n hwf hg.2.1 hg.1
    obtain ⟨v, hv⟩ := view_of_isSome hd
    have hv' : (I.store s).viewE? h = some v := by rw [hs]; exact hv
    have hk := WalkPureAux.kids hwf hv
    have fl := fun {c : Nat} (hc : c + 3 ≤ h) => WalkPureAux.fuel_lt hc hlt
    have hview := @WalkPureAux.view_run RState I s h v hv'
    have hit : ∀ r0, memo[h]? = some r0 → r0 = r ∧ st' = s.store := by
      intro r0 h0
      have e := (hm h r0 h0).symm.trans hrun
      cases e; exact ⟨rfl, rfl⟩
    cases v with
    | bvar _ =>
      rw [rapp_leaf names us b n hv trivial] at hrun; cases hrun
      refine ⟨memo, hm, ?_⟩
      simp only [Ind.replaceAppsGoF2]; rw [bind_run_ok hview]; rfl
    | fvar _ _ =>
      rw [rapp_leaf names us b n hv trivial] at hrun; cases hrun
      refine ⟨memo, hm, ?_⟩
      simp only [Ind.replaceAppsGoF2]; rw [bind_run_ok hview]; rfl
    | sort _ =>
      rw [rapp_leaf names us b n hv trivial] at hrun; cases hrun
      refine ⟨memo, hm, ?_⟩
      simp only [Ind.replaceAppsGoF2]; rw [bind_run_ok hview]; rfl
    | natLit _ =>
      rw [rapp_leaf names us b n hv trivial] at hrun; cases hrun
      refine ⟨memo, hm, ?_⟩
      simp only [Ind.replaceAppsGoF2]; rw [bind_run_ok hview]; rfl
    | strLit _ =>
      rw [rapp_leaf names us b n hv trivial] at hrun; cases hrun
      refine ⟨memo, hm, ?_⟩
      simp only [Ind.replaceAppsGoF2]; rw [bind_run_ok hview]; rfl
    | const c u =>
      rw [rapp_const names us b n hv] at hrun
      cases hA : appHoleS names us b n h s.store with
      | none => rw [hA] at hrun; cases hrun
      | some p =>
        obtain ⟨o, st₁⟩ := p
        have ra := appHole_runR names us b n I hs hss hA
        rcases appHoleS_cases names us b n hwf hA with ⟨rfl, rfl⟩ | ⟨r', rfl, g⟩
        · rw [hA] at hrun; cases hrun
          refine ⟨memo, hm, ?_⟩
          simp only [Ind.replaceAppsGoF2]; rw [bind_run_ok hview]; dsimp only
          rw [bind_run_ok ra]; rfl
        · rw [hA] at hrun; cases hrun
          refine ⟨memo, hmm, ?_⟩
          simp only [Ind.replaceAppsGoF2]; rw [bind_run_ok hview]; dsimp only
          rw [bind_run_ok ra]; rfl
    | app a x =>
      obtain ⟨⟨_, ha3⟩, ⟨_, hx3⟩⟩ := hk
      obtain ⟨ka, kx⟩ := kids_app hwf hv
      have la := WalkPureAux.lt3 ha3
      have lx := WalkPureAux.lt3 hx3
      cases hmh : memo[h]? with
      | some r0 =>
        obtain ⟨rfl, rfl⟩ := hit r0 hmh
        refine ⟨memo, hm, ?_⟩
        simp only [Ind.replaceAppsGoF2]; rw [bind_run_ok hview]; dsimp only
        rw [hmh]; rfl
      | none =>
        rw [rapp_app_d names us b n hv] at hrun
        cases hA : appHoleS names us b n h s.store with
        | none => rw [hA] at hrun; cases hrun
        | some p =>
          obtain ⟨o, st₀⟩ := p
          have ra := appHole_runR names us b n I hs hss hA
          rcases appHoleS_cases names us b n hwf hA with ⟨rfl, rfl⟩ | ⟨r', rfl, g⟩
          · rw [hA] at hrun; dsimp only at hrun
            rw [ite_eq_left la, ite_eq_left lx] at hrun
            rw [upd_self] at ra
            obtain ⟨a2, st₁, x2, st₂, h1, h2, hi⟩ := desc2_inv hrun
            have g1 := rapp_grows names us b n a s.store a2 st₁ hwf ka h1
            have g2 := rapp_grows names us b n x st₁ x2 st₂ g1.1 (isSome_ext g1.2.1 kx) h2
            obtain ⟨m1, hm1, r1⟩ := replaceAppsGo_runR fuel a s memo a2 st₁ hwf (fl ha3) hm h1
            obtain ⟨m2, hm2, r2⟩ := replaceAppsGo_runR fuel x (upd s st₁) m1 x2 st₂ g1.1 (fl hx3) hm1 h2
            have ri : (@Ind.internAppEF2 RState I a2 x2).run (upd s st₂) = .ok (r, upd (upd s st₂) st') :=
              internE_runR I hs hss (s := upd s st₂) hi
            rw [upd_upd] at r2 ri
            refine ⟨m2.insert h r, (hm2.mono names us b n g2.1 (internE_ext g2.1 hi) hg.1).ins names us b n hst, ?_⟩
            simp only [Ind.replaceAppsGoF2]; rw [bind_run_ok hview]; dsimp only
            rw [hmh]
            simp only [StateT.run_bind, ra, r1, r2, ri, WalkPureAux.ok_bind, StateT.run_pure, WalkPureAux.pure_ok]
          · rw [hA] at hrun; cases hrun
            refine ⟨memo.insert h r, (hm.mono names us b n hwf g.2.1 g.1).ins names us b n hst, ?_⟩
            simp only [Ind.replaceAppsGoF2]; rw [bind_run_ok hview]; dsimp only
            rw [hmh]
            simp only [StateT.run_bind, ra, WalkPureAux.ok_bind, StateT.run_pure, WalkPureAux.pure_ok]
    | lam t bd =>
      obtain ⟨⟨_, ht3⟩, ⟨_, hb3⟩⟩ := hk
      obtain ⟨kt, kb⟩ := kids_lam hwf hv
      have lt := WalkPureAux.lt3 ht3
      have lb := WalkPureAux.lt3 hb3
      cases hmh : memo[h]? with
      | some r0 =>
        obtain ⟨rfl, rfl⟩ := hit r0 hmh
        refine ⟨memo, hm, ?_⟩
        simp only [Ind.replaceAppsGoF2]; rw [bind_run_ok hview]; dsimp only
        rw [hmh]; rfl
      | none =>
        rw [rapp_lam_d names us b n hv, ite_eq_left lt, ite_eq_left lb] at hrun
        obtain ⟨t2, st₁, b2, st₂, h1, h2, hi⟩ := desc2_inv hrun
        have g1 := rapp_grows names us b n t s.store t2 st₁ hwf kt h1
        have g2 := rapp_grows names us b n bd st₁ b2 st₂ g1.1 (isSome_ext g1.2.1 kb) h2
        obtain ⟨m1, hm1, r1⟩ := replaceAppsGo_runR fuel t s memo t2 st₁ hwf (fl ht3) hm h1
        obtain ⟨m2, hm2, r2⟩ := replaceAppsGo_runR fuel bd (upd s st₁) m1 b2 st₂ g1.1 (fl hb3) hm1 h2
        have ri : (@Ind.internLamEF2 RState I t2 b2).run (upd s st₂) = .ok (r, upd (upd s st₂) st') :=
          internE_runR I hs hss (s := upd s st₂) hi
        rw [upd_upd] at r2 ri
        refine ⟨m2.insert h r, (hm2.mono names us b n g2.1 (internE_ext g2.1 hi) hg.1).ins names us b n hst, ?_⟩
        simp only [Ind.replaceAppsGoF2]; rw [bind_run_ok hview]; dsimp only
        rw [hmh]
        simp only [StateT.run_bind, r1, r2, ri, WalkPureAux.ok_bind, StateT.run_pure, WalkPureAux.pure_ok]
    | forallE t bd =>
      obtain ⟨⟨_, ht3⟩, ⟨_, hb3⟩⟩ := hk
      obtain ⟨kt, kb⟩ := kids_forallE hwf hv
      have lt := WalkPureAux.lt3 ht3
      have lb := WalkPureAux.lt3 hb3
      cases hmh : memo[h]? with
      | some r0 =>
        obtain ⟨rfl, rfl⟩ := hit r0 hmh
        refine ⟨memo, hm, ?_⟩
        simp only [Ind.replaceAppsGoF2]; rw [bind_run_ok hview]; dsimp only
        rw [hmh]; rfl
      | none =>
        rw [rapp_pi_d names us b n hv, ite_eq_left lt, ite_eq_left lb] at hrun
        obtain ⟨t2, st₁, b2, st₂, h1, h2, hi⟩ := desc2_inv hrun
        have g1 := rapp_grows names us b n t s.store t2 st₁ hwf kt h1
        have g2 := rapp_grows names us b n bd st₁ b2 st₂ g1.1 (isSome_ext g1.2.1 kb) h2
        obtain ⟨m1, hm1, r1⟩ := replaceAppsGo_runR fuel t s memo t2 st₁ hwf (fl ht3) hm h1
        obtain ⟨m2, hm2, r2⟩ := replaceAppsGo_runR fuel bd (upd s st₁) m1 b2 st₂ g1.1 (fl hb3) hm1 h2
        have ri : (@Ind.internForallEEF2 RState I t2 b2).run (upd s st₂) = .ok (r, upd (upd s st₂) st') :=
          internE_runR I hs hss (s := upd s st₂) hi
        rw [upd_upd] at r2 ri
        refine ⟨m2.insert h r, (hm2.mono names us b n g2.1 (internE_ext g2.1 hi) hg.1).ins names us b n hst, ?_⟩
        simp only [Ind.replaceAppsGoF2]; rw [bind_run_ok hview]; dsimp only
        rw [hmh]
        simp only [StateT.run_bind, r1, r2, ri, WalkPureAux.ok_bind, StateT.run_pure, WalkPureAux.pure_ok]
    | letE t w bd =>
      obtain ⟨⟨_, ht3⟩, ⟨_, hw3⟩, ⟨_, hb3⟩⟩ := hk
      obtain ⟨kt, kw, kb⟩ := kids_letE hwf hv
      have lt := WalkPureAux.lt3 ht3
      have lw' := WalkPureAux.lt3 hw3
      have lb := WalkPureAux.lt3 hb3
      cases hmh : memo[h]? with
      | some r0 =>
        obtain ⟨rfl, rfl⟩ := hit r0 hmh
        refine ⟨memo, hm, ?_⟩
        simp only [Ind.replaceAppsGoF2]; rw [bind_run_ok hview]; dsimp only
        rw [hmh]; rfl
      | none =>
        rw [rapp_let_d names us b n hv, ite_eq_left lt, ite_eq_left lw', ite_eq_left lb] at hrun
        obtain ⟨t2, st₁, w2, st₂, b2, st₃, h1, h2, h3, hi⟩ := desc3_inv hrun
        have g1 := rapp_grows names us b n t s.store t2 st₁ hwf kt h1
        have g2 := rapp_grows names us b n w st₁ w2 st₂ g1.1 (isSome_ext g1.2.1 kw) h2
        have g3 := rapp_grows names us b n bd st₂ b2 st₃ g2.1 (isSome_ext (g1.2.1.trans g2.2.1) kb) h3
        obtain ⟨m1, hm1, r1⟩ := replaceAppsGo_runR fuel t s memo t2 st₁ hwf (fl ht3) hm h1
        obtain ⟨m2, hm2, r2⟩ := replaceAppsGo_runR fuel w (upd s st₁) m1 w2 st₂ g1.1 (fl hw3) hm1 h2
        rw [upd_upd] at r2
        obtain ⟨m3, hm3, r3⟩ := replaceAppsGo_runR fuel bd (upd s st₂) m2 b2 st₃ g2.1 (fl hb3) hm2 h3
        have ri : (@Ind.internLetEEF2 RState I t2 w2 b2).run (upd s st₃) = .ok (r, upd (upd s st₃) st') :=
          internE_runR I hs hss (s := upd s st₃) hi
        rw [upd_upd] at r3 ri
        refine ⟨m3.insert h r, (hm3.mono names us b n g3.1 (internE_ext g3.1 hi) hg.1).ins names us b n hst, ?_⟩
        simp only [Ind.replaceAppsGoF2]; rw [bind_run_ok hview]; dsimp only
        rw [hmh]
        simp only [StateT.run_bind, r1, r2, r3, ri, WalkPureAux.ok_bind, StateT.run_pure, WalkPureAux.pure_ok]
    | proj sn i x =>
      have hx3 := hk.2
      obtain ⟨ks, kx⟩ := kids_proj hwf hv
      have lx := WalkPureAux.lt3 hx3
      cases hmh : memo[h]? with
      | some r0 =>
        obtain ⟨rfl, rfl⟩ := hit r0 hmh
        refine ⟨memo, hm, ?_⟩
        simp only [Ind.replaceAppsGoF2]; rw [bind_run_ok hview]; dsimp only
        rw [hmh]; rfl
      | none =>
        rw [rapp_proj_d names us b n hv, ite_eq_left lx] at hrun
        obtain ⟨x2, st₁, h1, hi⟩ := desc1_inv hrun
        have g1 := rapp_grows names us b n x s.store x2 st₁ hwf kx h1
        obtain ⟨m1, hm1, r1⟩ := replaceAppsGo_runR fuel x s memo x2 st₁ hwf (fl hx3) hm h1
        have ri : (@Ind.internProjEF2 RState I sn i x2).run (upd s st₁) = .ok (r, upd (upd s st₁) st') :=
          internE_runR I hs hss (s := upd s st₁) hi
        rw [upd_upd] at ri
        refine ⟨m1.insert h r, (hm1.mono names us b n g1.1 (internE_ext g1.1 hi) hg.1).ins names us b n hst, ?_⟩
        simp only [Ind.replaceAppsGoF2]; rw [bind_run_ok hview]; dsimp only
        rw [hmh]
        simp only [StateT.run_bind, r1, ri, WalkPureAux.ok_bind, StateT.run_pure, WalkPureAux.pure_ok]

include hs hss in
theorem replaceApps_run {s : RState} {e r : Handle} {st' : Store} (hwf : s.store.WF) (he : e < 2 ^ 32)
    (hrun : rapp names us b n e s.store = some (r, st')) :
    @Ind.replaceAppsF2 RState I names us b n e s = .ok (r, { s with store := st' }) := by
  obtain ⟨m', -, hgo⟩ := replaceAppsGo_runR names us b n I hs hss coreWalkFuel e s ∅ r st' hwf
    (WalkPureAux.lt_fuel he) (MemoA.empty names us b n _) hrun
  show (@Ind.replaceAppsF2 RState I names us b n e).run s = .ok (r, upd s st')
  simp only [Ind.replaceAppsF2]
  rw [bind_run_ok hgo]; rfl

end LinkR

end ConLecheX86.F2.Prove.F11.Replace
