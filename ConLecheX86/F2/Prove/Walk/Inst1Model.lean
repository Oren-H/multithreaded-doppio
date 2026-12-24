import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.M3a.Inst1
import ConLecheX86.M3a.InstRevLink
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

namespace I1

/-! ## The memo-free instantiate1 walk on stores -/

/-- `WS.rebuild` on stores: the input handle when no child changed, else the interned new node. -/
def rb (st : Store) (h : Handle) (orig new : NodeE) : Option (Handle × Store) :=
  if new = orig then some (h, st) else st.internE2 new

theorem internC_found {st st2 : Store} {v : NodeE} {r : Handle} (hc : (Node.e v).chunk2 = false) (h2 : st2.WF)
    (hx : Ext st st2) (hn : st.node? r = some (.e v)) : st2.internE2 v = some (r, st2) :=
  internE_found h2 hx hn

theorem internC_node {st st' : Store} {v : NodeE} {r : Handle} (hc : (Node.e v).chunk2 = false) (hwf : st.WF)
    (hi : st.internE2 v = some (r, st')) : st'.node? r = some (.e v) :=
  internE_node hwf hi

theorem internC_ext {st st' : Store} {v : NodeE} {r : Handle} (hc : (Node.e v).chunk2 = false) (hwf : st.WF)
    (hi : st.internE2 v = some (r, st')) : Ext st st' :=
  internE_ext hwf hi

theorem growsC {st st' : Store} {v : NodeE} {r : Handle} (hc : (Node.e v).chunk2 = false) (hwf : st.WF)
    (hi : st.internE2 v = some (r, st')) (hk : st.KidsOK (.e v)) : GrowsTo st r st' :=
  GrowsTo.intern hwf hi hk

set_option linter.unusedVariables false in
/-- The memo-free instantiate1 walk on stores: `inst1Go` with no memo (the cutoff inside, the rebuild). -/
def i1 (v : Handle) (h : Handle) (d : Nat) (st : Store) : Option (Handle × Store) :=
  if lbrCut st h d then some (h, st) else
  match st.viewE? h with
  | none => none
  | some (.bvar i) =>
    if i = d then some (v, st)
    else if d < i then st.internE2 (.bvar (i - 1))
    else some (h, st)
  | some (.fvar ..) | some (.sort _) | some (.const ..) | some (.natLit _) | some (.strLit _) =>
    some (h, st)
  | some (.app f a) =>
    if hf : f < h then if ha : a < h then
        match i1 v f d st with
        | none => none
        | some (f', st) =>
        match i1 v a d st with
        | none => none
        | some (a', st) => rb st h (.app f a) (.app f' a')
    else none else none
  | some (.lam ty b) =>
    if ht : ty < h then if hb : b < h then
        match i1 v ty d st with
        | none => none
        | some (ty', st) =>
        match i1 v b (d + 1) st with
        | none => none
        | some (b', st) => rb st h (.lam ty b) (.lam ty' b')
    else none else none
  | some (.forallE ty b) =>
    if ht : ty < h then if hb : b < h then
        match i1 v ty d st with
        | none => none
        | some (ty', st) =>
        match i1 v b (d + 1) st with
        | none => none
        | some (b', st) => rb st h (.forallE ty b) (.forallE ty' b')
    else none else none
  | some (.letE ty x b) =>
    if ht : ty < h then if hx : x < h then if hb : b < h then
        match i1 v ty d st with
        | none => none
        | some (ty', st) =>
        match i1 v x d st with
        | none => none
        | some (x', st) =>
        match i1 v b (d + 1) st with
        | none => none
        | some (b', st) => rb st h (.letE ty x b) (.letE ty' x' b')
    else none else none else none
  | some (.proj sn i e) =>
    if he : e < h then
        match i1 v e d st with
        | none => none
        | some (e', st) => rb st h (.proj sn i e) (.proj sn i e')
    else none
termination_by h

/-! ## `rb` facts -/

theorem rb_grows {st0 st : Store} {h : Handle} {orig new : NodeE} {r : Handle} {st1 : Store}
    (hwf : st.WF) (hx : Ext st0 st) (hd : (st0.decodeE h).isSome)
    (hrun : rb st h orig new = some (r, st1)) (hk : st.KidsOK (.e new))
    (hc : (Node.e new).chunk2 = false := by rfl) : GrowsTo st r st1 := by
  unfold rb at hrun
  split at hrun
  · cases hrun; exact GrowsTo.refl hwf (isSome_ext hx hd)
  · exact growsC hc hwf hrun hk

theorem rb_rewalk {st : Store} {h : Handle} {orig new : NodeE} {r : Handle} {st1 : Store}
    (hwf : st.WF) (hrun : rb st h orig new = some (r, st1)) {st2 : Store} (hx2 : Ext st1 st2) (hwf2 : st2.WF)
    (hc : (Node.e new).chunk2 = false := by rfl) :
    rb st2 h orig new = some (r, st2) := by
  unfold rb at hrun ⊢
  split at hrun
  · rename_i heq
    cases hrun
    rw [if_pos heq]
  · rename_i heq
    rw [if_neg heq]
    exact internC_found hc hwf2 hx2 (internC_node hc hwf hrun)

theorem rb_ext {st : Store} {h : Handle} {orig new : NodeE} {r : Handle} {st1 : Store}
    (hwf : st.WF) (hrun : rb st h orig new = some (r, st1))
    (hc : (Node.e new).chunk2 = false := by rfl) : Ext st st1 := by
  unfold rb at hrun
  split at hrun
  · cases hrun; exact Ext.refl _
  · exact internC_ext hc hwf hrun

/-! ## `i1` keeps `WF`, grows the store, and its result decodes -/

theorem i1_grows (v : Handle) : ∀ (h : Handle) (d : Nat) (st : Store) (r : Handle) (st1 : Store),
    st.WF → (st.decodeE h).isSome → (st.decodeE v).isSome → i1 v h d st = some (r, st1) →
    GrowsTo st r st1 := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro d st r st1 hwf hd hvd hrun
  rw [i1] at hrun
  split at hrun
  · cases hrun; exact GrowsTo.refl hwf hd
  obtain ⟨w, hw⟩ := view_of_isSome hd
  rw [hw] at hrun
  cases w with
  | bvar i =>
    simp only at hrun
    split at hrun
    · cases hrun; exact GrowsTo.refl hwf hvd
    · split at hrun
      · exact growsC rfl hwf hrun trivial
      · cases hrun; exact GrowsTo.refl hwf hd
  | fvar _ _ => cases hrun; exact GrowsTo.refl hwf hd
  | sort _ => cases hrun; exact GrowsTo.refl hwf hd
  | const _ _ => cases hrun; exact GrowsTo.refl hwf hd
  | natLit _ => cases hrun; exact GrowsTo.refl hwf hd
  | strLit _ => cases hrun; exact GrowsTo.refl hwf hd
  | app f a =>
    obtain ⟨kf, ka⟩ := kids_app hwf hw
    simp only at hrun
    split at hrun
    · rename_i hf
      split at hrun
      · rename_i ha
        cases h1 : i1 v f d st with
        | none => rw [h1] at hrun; cases hrun
        | some p1 =>
          obtain ⟨f', st₁⟩ := p1
          rw [h1] at hrun
          simp only at hrun
          obtain ⟨w1, x1, d1⟩ := ih f hf d st f' st₁ hwf kf hvd h1
          cases h2 : i1 v a d st₁ with
          | none => rw [h2] at hrun; cases hrun
          | some p2 =>
            obtain ⟨a', st₂⟩ := p2
            rw [h2] at hrun
            simp only at hrun
            obtain ⟨w2, x2, d2⟩ := ih a ha d st₁ a' st₂ w1 (isSome_ext x1 ka) (isSome_ext x1 hvd) h2
            obtain ⟨w3, x3, d3⟩ := rb_grows w2 (x1.trans x2) hd hrun ⟨isSome_ext x2 d1, d2⟩
            exact ⟨w3, (x1.trans x2).trans x3, d3⟩
      · cases hrun
    · cases hrun
  | lam t b =>
    obtain ⟨kt, kb⟩ := kids_lam hwf hw
    simp only at hrun
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hb
        cases h1 : i1 v t d st with
        | none => rw [h1] at hrun; cases hrun
        | some p1 =>
          obtain ⟨t', st₁⟩ := p1
          rw [h1] at hrun
          simp only at hrun
          obtain ⟨w1, x1, d1⟩ := ih t ht d st t' st₁ hwf kt hvd h1
          cases h2 : i1 v b (d + 1) st₁ with
          | none => rw [h2] at hrun; cases hrun
          | some p2 =>
            obtain ⟨b', st₂⟩ := p2
            rw [h2] at hrun
            simp only at hrun
            obtain ⟨w2, x2, d2⟩ := ih b hb (d + 1) st₁ b' st₂ w1 (isSome_ext x1 kb) (isSome_ext x1 hvd) h2
            obtain ⟨w3, x3, d3⟩ := rb_grows w2 (x1.trans x2) hd hrun ⟨isSome_ext x2 d1, d2⟩
            exact ⟨w3, (x1.trans x2).trans x3, d3⟩
      · cases hrun
    · cases hrun
  | forallE t b =>
    obtain ⟨kt, kb⟩ := kids_forallE hwf hw
    simp only at hrun
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hb
        cases h1 : i1 v t d st with
        | none => rw [h1] at hrun; cases hrun
        | some p1 =>
          obtain ⟨t', st₁⟩ := p1
          rw [h1] at hrun
          simp only at hrun
          obtain ⟨w1, x1, d1⟩ := ih t ht d st t' st₁ hwf kt hvd h1
          cases h2 : i1 v b (d + 1) st₁ with
          | none => rw [h2] at hrun; cases hrun
          | some p2 =>
            obtain ⟨b', st₂⟩ := p2
            rw [h2] at hrun
            simp only at hrun
            obtain ⟨w2, x2, d2⟩ := ih b hb (d + 1) st₁ b' st₂ w1 (isSome_ext x1 kb) (isSome_ext x1 hvd) h2
            obtain ⟨w3, x3, d3⟩ := rb_grows w2 (x1.trans x2) hd hrun ⟨isSome_ext x2 d1, d2⟩
            exact ⟨w3, (x1.trans x2).trans x3, d3⟩
      · cases hrun
    · cases hrun
  | letE t x b =>
    obtain ⟨kt, kx, kb⟩ := kids_letE hwf hw
    simp only at hrun
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hx
        split at hrun
        · rename_i hb
          cases h1 : i1 v t d st with
          | none => rw [h1] at hrun; cases hrun
          | some p1 =>
            obtain ⟨t', st₁⟩ := p1
            rw [h1] at hrun
            simp only at hrun
            obtain ⟨w1, x1, d1⟩ := ih t ht d st t' st₁ hwf kt hvd h1
            cases h2 : i1 v x d st₁ with
            | none => rw [h2] at hrun; cases hrun
            | some p2 =>
              obtain ⟨x', st₂⟩ := p2
              rw [h2] at hrun
              simp only at hrun
              obtain ⟨w2, x2, d2⟩ := ih x hx d st₁ x' st₂ w1 (isSome_ext x1 kx) (isSome_ext x1 hvd) h2
              cases h3 : i1 v b (d + 1) st₂ with
              | none => rw [h3] at hrun; cases hrun
              | some p3 =>
                obtain ⟨b', st₃⟩ := p3
                rw [h3] at hrun
                simp only at hrun
                obtain ⟨w3, x3, d3⟩ := ih b hb (d + 1) st₂ b' st₃ w2 (isSome_ext (x1.trans x2) kb)
                  (isSome_ext (x1.trans x2) hvd) h3
                obtain ⟨w4, x4, d4⟩ := rb_grows w3 ((x1.trans x2).trans x3) hd hrun
                  ⟨isSome_ext (x2.trans x3) d1, isSome_ext x3 d2, d3⟩
                exact ⟨w4, ((x1.trans x2).trans x3).trans x4, d4⟩
        · cases hrun
      · cases hrun
    · cases hrun
  | proj sn i e =>
    obtain ⟨kn, ke⟩ := kids_proj hwf hw
    simp only at hrun
    split at hrun
    · rename_i he
      cases h1 : i1 v e d st with
      | none => rw [h1] at hrun; cases hrun
      | some p1 =>
        obtain ⟨e', st₁⟩ := p1
        rw [h1] at hrun
        simp only at hrun
        obtain ⟨w1, x1, d1⟩ := ih e he d st e' st₁ hwf ke hvd h1
        obtain ⟨w2, x2, d2⟩ := rb_grows w1 x1 hd hrun ⟨isSomeN_ext x1 kn, d1⟩
        exact ⟨w2, x1.trans x2, d2⟩
    · cases hrun

/-! ## The rewalk: a run that succeeded succeeds again, unchanged, on every larger store -/

theorem i1_rewalk (v : Handle) : ∀ (h : Handle) (d : Nat) (st : Store) (r : Handle) (st1 : Store),
    st.WF → (st.decodeE h).isSome → (st.decodeE v).isSome → i1 v h d st = some (r, st1) →
    ∀ st2 : Store, Ext st1 st2 → st2.WF → i1 v h d st2 = some (r, st2) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro d st r st1 hwf hd hvd hrun st2 hx2 hwf2
  have hg := i1_grows v h d st r st1 hwf hd hvd hrun
  have hx02 : Ext st st2 := hg.2.1.trans hx2
  obtain ⟨w, hw⟩ := view_of_isSome hd
  have hw2 := hx02.viewE? hw
  rw [i1] at hrun ⊢
  rw [lbrCut_ext_view hx02 hw]
  split at hrun
  · rename_i hcut
    cases hrun
    rw [if_pos hcut]
  rename_i hcut
  rw [if_neg hcut, hw2]
  rw [hw] at hrun
  cases w with
  | bvar i =>
    simp only at hrun ⊢
    split at hrun
    · rename_i hid
      cases hrun
      rw [if_pos hid]
    · rename_i hid
      rw [if_neg hid]
      split at hrun
      · rename_i hdi
        rw [if_pos hdi]
        exact internC_found rfl hwf2 hx2 (internC_node rfl hwf hrun)
      · rename_i hdi
        cases hrun
        rw [if_neg hdi]
  | fvar _ _ => cases hrun; rfl
  | sort _ => cases hrun; rfl
  | const _ _ => cases hrun; rfl
  | natLit _ => cases hrun; rfl
  | strLit _ => cases hrun; rfl
  | app f a =>
    obtain ⟨kf, ka⟩ := kids_app hwf hw
    simp only at hrun ⊢
    split at hrun
    · rename_i hf
      split at hrun
      · rename_i ha
        rw [dif_pos hf, dif_pos ha]
        cases h1 : i1 v f d st with
        | none => rw [h1] at hrun; cases hrun
        | some p1 =>
          obtain ⟨f', st₁⟩ := p1
          rw [h1] at hrun
          simp only at hrun
          have g1 := i1_grows v f d st f' st₁ hwf kf hvd h1
          cases h2 : i1 v a d st₁ with
          | none => rw [h2] at hrun; cases hrun
          | some p2 =>
            obtain ⟨a', st₂⟩ := p2
            rw [h2] at hrun
            simp only at hrun
            have g2 := i1_grows v a d st₁ a' st₂ g1.1 (isSome_ext g1.2.1 ka) (isSome_ext g1.2.1 hvd) h2
            have x3 := rb_ext g2.1 hrun
            rw [ih f hf d st f' st₁ hwf kf hvd h1 st2 ((g2.2.1.trans x3).trans hx2) hwf2]
            simp only
            rw [ih a ha d st₁ a' st₂ g1.1 (isSome_ext g1.2.1 ka) (isSome_ext g1.2.1 hvd) h2 st2
              (x3.trans hx2) hwf2]
            simp only
            exact rb_rewalk g2.1 hrun hx2 hwf2
      · cases hrun
    · cases hrun
  | lam t b =>
    obtain ⟨kt, kb⟩ := kids_lam hwf hw
    simp only at hrun ⊢
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hb
        rw [dif_pos ht, dif_pos hb]
        cases h1 : i1 v t d st with
        | none => rw [h1] at hrun; cases hrun
        | some p1 =>
          obtain ⟨t', st₁⟩ := p1
          rw [h1] at hrun
          simp only at hrun
          have g1 := i1_grows v t d st t' st₁ hwf kt hvd h1
          cases h2 : i1 v b (d + 1) st₁ with
          | none => rw [h2] at hrun; cases hrun
          | some p2 =>
            obtain ⟨b', st₂⟩ := p2
            rw [h2] at hrun
            simp only at hrun
            have g2 := i1_grows v b (d + 1) st₁ b' st₂ g1.1 (isSome_ext g1.2.1 kb) (isSome_ext g1.2.1 hvd) h2
            have x3 := rb_ext g2.1 hrun
            rw [ih t ht d st t' st₁ hwf kt hvd h1 st2 ((g2.2.1.trans x3).trans hx2) hwf2]
            simp only
            rw [ih b hb (d + 1) st₁ b' st₂ g1.1 (isSome_ext g1.2.1 kb) (isSome_ext g1.2.1 hvd) h2 st2
              (x3.trans hx2) hwf2]
            simp only
            exact rb_rewalk g2.1 hrun hx2 hwf2
      · cases hrun
    · cases hrun
  | forallE t b =>
    obtain ⟨kt, kb⟩ := kids_forallE hwf hw
    simp only at hrun ⊢
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hb
        rw [dif_pos ht, dif_pos hb]
        cases h1 : i1 v t d st with
        | none => rw [h1] at hrun; cases hrun
        | some p1 =>
          obtain ⟨t', st₁⟩ := p1
          rw [h1] at hrun
          simp only at hrun
          have g1 := i1_grows v t d st t' st₁ hwf kt hvd h1
          cases h2 : i1 v b (d + 1) st₁ with
          | none => rw [h2] at hrun; cases hrun
          | some p2 =>
            obtain ⟨b', st₂⟩ := p2
            rw [h2] at hrun
            simp only at hrun
            have g2 := i1_grows v b (d + 1) st₁ b' st₂ g1.1 (isSome_ext g1.2.1 kb) (isSome_ext g1.2.1 hvd) h2
            have x3 := rb_ext g2.1 hrun
            rw [ih t ht d st t' st₁ hwf kt hvd h1 st2 ((g2.2.1.trans x3).trans hx2) hwf2]
            simp only
            rw [ih b hb (d + 1) st₁ b' st₂ g1.1 (isSome_ext g1.2.1 kb) (isSome_ext g1.2.1 hvd) h2 st2
              (x3.trans hx2) hwf2]
            simp only
            exact rb_rewalk g2.1 hrun hx2 hwf2
      · cases hrun
    · cases hrun
  | letE t x b =>
    obtain ⟨kt, kx, kb⟩ := kids_letE hwf hw
    simp only at hrun ⊢
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hx
        split at hrun
        · rename_i hb
          rw [dif_pos ht, dif_pos hx, dif_pos hb]
          cases h1 : i1 v t d st with
          | none => rw [h1] at hrun; cases hrun
          | some p1 =>
            obtain ⟨t', st₁⟩ := p1
            rw [h1] at hrun
            simp only at hrun
            have g1 := i1_grows v t d st t' st₁ hwf kt hvd h1
            cases h2 : i1 v x d st₁ with
            | none => rw [h2] at hrun; cases hrun
            | some p2 =>
              obtain ⟨x', st₂⟩ := p2
              rw [h2] at hrun
              simp only at hrun
              have g2 := i1_grows v x d st₁ x' st₂ g1.1 (isSome_ext g1.2.1 kx) (isSome_ext g1.2.1 hvd) h2
              have x12 := g1.2.1.trans g2.2.1
              cases h3 : i1 v b (d + 1) st₂ with
              | none => rw [h3] at hrun; cases hrun
              | some p3 =>
                obtain ⟨b', st₃⟩ := p3
                rw [h3] at hrun
                simp only at hrun
                have g3 := i1_grows v b (d + 1) st₂ b' st₃ g2.1 (isSome_ext x12 kb) (isSome_ext x12 hvd) h3
                have x4 := rb_ext g3.1 hrun
                rw [ih t ht d st t' st₁ hwf kt hvd h1 st2
                  (((g2.2.1.trans g3.2.1).trans x4).trans hx2) hwf2]
                simp only
                rw [ih x hx d st₁ x' st₂ g1.1 (isSome_ext g1.2.1 kx) (isSome_ext g1.2.1 hvd) h2 st2
                  ((g3.2.1.trans x4).trans hx2) hwf2]
                simp only
                rw [ih b hb (d + 1) st₂ b' st₃ g2.1 (isSome_ext x12 kb) (isSome_ext x12 hvd) h3 st2
                  (x4.trans hx2) hwf2]
                simp only
                exact rb_rewalk g3.1 hrun hx2 hwf2
        · cases hrun
      · cases hrun
    · cases hrun
  | proj sn i e =>
    obtain ⟨kn, ke⟩ := kids_proj hwf hw
    simp only at hrun ⊢
    split at hrun
    · rename_i he
      rw [dif_pos he]
      cases h1 : i1 v e d st with
      | none => rw [h1] at hrun; cases hrun
      | some p1 =>
        obtain ⟨e', st₁⟩ := p1
        rw [h1] at hrun
        simp only at hrun
        have g1 := i1_grows v e d st e' st₁ hwf ke hvd h1
        have x2 := rb_ext g1.1 hrun
        rw [ih e he d st e' st₁ hwf ke hvd h1 st2 (x2.trans hx2) hwf2]
        simp only
        exact rb_rewalk g1.1 hrun hx2 hwf2
    · cases hrun

/-! ## Stable memo entries -/

/-- A memo entry `(h, c) ↦ r` is STABLE at `st`: `h` decodes, and the memo-free walk from `st` returns `r` and
leaves `st` as it is. -/
def Stab (v : Handle) (st : Store) (h : Handle) (c : Nat) (r : Handle) : Prop :=
  (st.decodeE h).isSome ∧ i1 v h c st = some (r, st)

/-- Every entry of a walk state's memo is stable at its store. -/
def MOK (v : Handle) (s : WS) : Prop :=
  ∀ h c r, s.memo[(h, c)]? = some r → Stab v s.st h c r

theorem Stab.mono {v : Handle} {st : Store} {h : Handle} {c : Nat} {r : Handle} (hs : Stab v st h c r)
    (hwf : st.WF) (hvd : (st.decodeE v).isSome) {st2 : Store} (hx : Ext st st2) (hwf2 : st2.WF) :
    Stab v st2 h c r :=
  ⟨isSome_ext hx hs.1, i1_rewalk v h c st r st hwf hs.1 hvd hs.2 st2 hx hwf2⟩

theorem MOK.mono {v : Handle} {s : WS} (hm : MOK v s) (hwf : s.st.WF) (hvd : (s.st.decodeE v).isSome)
    {st2 : Store} (hx : Ext s.st st2) (hwf2 : st2.WF) : MOK v { s with st := st2 } :=
  fun h c r he => (hm h c r he).mono hwf hvd hx hwf2

theorem MOK.empty (v : Handle) (st : Store) : MOK v { st := st } := by
  intro h c r he; simp at he

/-- Recording a stable answer keeps the memo stable. -/
theorem MOK.record {v : Handle} {s : WS} (hm : MOK v s) {h : Handle} {c : Nat} {r : Handle}
    (hd : (s.st.decodeE h).isSome) (hr : i1 v h c s.st = some (r, s.st)) : MOK v (s.record h c r) := by
  intro k c' r' hk
  simp only [WS.record, Std.HashMap.getElem?_insert] at hk ⊢
  split at hk
  · rename_i heq
    simp only [beq_iff_eq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    cases hk
    exact ⟨hd, hr⟩
  · exact hm k c' r' hk

/-! ## `inst1Go` with a stable memo gives `i1`'s handle and store -/

/-- The step `o` gives `i1`'s answer `l`, and its memo stays stable. -/
def POK (v : Handle) (o : Option (Handle × WS)) (l : Option (Handle × Store)) : Prop :=
  hsOf o = l ∧ ∀ r s', o = some (r, s') → MOK v s'

theorem POK.none_iff {v : Handle} {o : Option (Handle × WS)} {l : Option (Handle × Store)}
    (h : POK v o l) : o = none → l = none := by
  intro ho; rw [← h.1, ho]; rfl

theorem POK.some_eq {v : Handle} {o : Option (Handle × WS)} {l : Option (Handle × Store)}
    (h : POK v o l) {r : Handle} {s' : WS} (ho : o = some (r, s')) : l = some (r, s'.st) ∧ MOK v s' :=
  ⟨by rw [← h.1, ho]; rfl, h.2 r s' ho⟩

/-- The intern of the bvar arm. -/
theorem pok_intern {v : Handle} {s : WS} {w : NodeE} (hm : MOK v s) (hwf : s.st.WF)
    (hvd : (s.st.decodeE v).isSome) (hk : s.st.KidsOK (.e w)) (hc : (Node.e w).chunk2 = false := by rfl) :
    POK v (s.internF2 w) (s.st.internE2 w) := by
  cases hi : s.internF2 w with
  | none => exact ⟨by rw [← internEC2_walk hc, WS.intern_none hi hc]; rfl, fun _ _ h => nomatch h⟩
  | some p =>
    obtain ⟨r, s'⟩ := p
    obtain ⟨st', hst, rfl⟩ := WS.intern_eqE2 hc hi
    refine ⟨by rw [hst]; rfl, fun r' s'' h => ?_⟩
    cases h
    have g := growsC hc hwf hst hk
    exact hm.mono hwf hvd g.2.1 g.1

theorem pok_rb_rec {v : Handle} {s s2 : WS} {h : Handle} {d : Nat} {orig new : NodeE}
    (hwf : s.st.WF) (hd : (s.st.decodeE h).isSome) (hvd : (s.st.decodeE v).isSome)
    (hwf2 : s2.st.WF) (hx : Ext s.st s2.st) (hm2 : MOK v s2)
    (hI : i1 v h d s.st = rb s2.st h orig new) (hk : s2.st.KidsOK (.e new))
    (hc : (Node.e new).chunk2 = false := by rfl) :
    POK v (match s2.rebuildF2 h orig new with
      | none => none
      | some (r, s') => some (r, s'.record h d r)) (rb s2.st h orig new) := by
  have hvd2 := isSome_ext hx hvd
  have hd2 := isSome_ext hx hd
  unfold WS.rebuildF2 rb
  by_cases heq : new = orig
  · rw [if_pos heq, if_pos heq]
    rw [rb, if_pos heq] at hI
    refine ⟨rfl, fun r' s' he => ?_⟩
    cases he
    exact MOK.record hm2 hd2 (i1_rewalk v h d s.st h s2.st hwf hd hvd hI s2.st (Ext.refl _) hwf2)
  · rw [if_neg heq, if_neg heq]
    rw [rb, if_neg heq] at hI
    cases hi : s2.internF2 new with
    | none => exact ⟨by rw [← internEC2_walk hc, WS.intern_none hi hc]; rfl, fun _ _ he => nomatch he⟩
    | some q =>
      obtain ⟨r, s3⟩ := q
      obtain ⟨st', hst, rfl⟩ := WS.intern_eqE2 hc hi
      refine ⟨by rw [hst]; rfl, fun r' s'' he => ?_⟩
      cases he
      have g := growsC hc hwf2 hst hk
      rw [hst] at hI
      exact MOK.record (hm2.mono hwf2 hvd2 g.2.1 g.1) (isSome_ext (hx.trans g.2.1) hd)
        (i1_rewalk v h d s.st r st' hwf hd hvd hI st' (Ext.refl _) g.1)

/-- **`inst1Go` with a stable memo gives `i1`'s handle and store, and its memo stays stable.** -/
theorem inst1Go_memo (v : Handle) : ∀ (h : Handle) (d : Nat) (s : WS),
    s.st.WF → (s.st.decodeE h).isSome → (s.st.decodeE v).isSome → MOK v s →
    POK v (inst1GoF2 v h d s) (i1 v h d s.st) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro d s hwf hd hvd hm
  obtain ⟨w, hw⟩ := view_of_isSome hd
  have leaf : POK v (some (h, s)) (some (h, s.st)) := ⟨rfl, fun r s' he => by cases he; exact hm⟩
  have nn : POK v none none := ⟨rfl, fun _ _ he => nomatch he⟩
  have hit : ∀ r, s.memo[(h, d)]? = some r → POK v (some (r, s)) (i1 v h d s.st) :=
    fun r hmem => ⟨by rw [(hm h d r hmem).2]; rfl, fun r' s' he => by cases he; exact hm⟩
  by_cases hcut : lbrCut s.st h d = true
  · rw [inst1GoF2, if_pos hcut, i1, if_pos hcut]; exact leaf
  rw [inst1GoF2, if_neg hcut, hw]
  cases w with
  | bvar i =>
    rw [i1, if_neg hcut, hw]
    simp only
    by_cases hid : i = d
    · rw [if_pos hid, if_pos hid]; exact ⟨rfl, fun r s' he => by cases he; exact hm⟩
    · rw [if_neg hid, if_neg hid]
      by_cases hdi : d < i
      · rw [if_pos hdi, if_pos hdi]; exact pok_intern hm hwf hvd trivial
      · rw [if_neg hdi, if_neg hdi]; exact leaf
  | fvar _ _ => rw [i1, if_neg hcut, hw]; exact leaf
  | sort _ => rw [i1, if_neg hcut, hw]; exact leaf
  | const _ _ => rw [i1, if_neg hcut, hw]; exact leaf
  | natLit _ => rw [i1, if_neg hcut, hw]; exact leaf
  | strLit _ => rw [i1, if_neg hcut, hw]; exact leaf
  | app f a =>
    obtain ⟨kf, ka⟩ := kids_app hwf hw
    simp only
    by_cases hf : f < h
    · by_cases ha : a < h
      · rw [dif_pos hf, dif_pos ha]
        cases hmem : s.memo[(h, d)]? with
        | some r => exact hit r hmem
        | none =>
          simp only
          generalize hL : i1 v h d s.st = L
          have hL0 := hL
          rw [i1, if_neg hcut, hw] at hL
          simp only at hL
          rw [dif_pos hf, dif_pos ha] at hL
          have e1 := ih f hf d s hwf kf hvd hm
          cases h1 : inst1GoF2 v f d s with
          | none => rw [e1.none_iff h1] at hL; simp only at hL; subst hL; exact nn
          | some q1 =>
            obtain ⟨f', s1⟩ := q1
            obtain ⟨l12, m1⟩ := e1.some_eq h1
            simp only
            rw [l12] at hL; simp only at hL
            have g1 := i1_grows v f d s.st f' s1.st hwf kf hvd l12
            have e2 := ih a ha d s1 g1.1 (isSome_ext g1.2.1 ka) (isSome_ext g1.2.1 hvd) m1
            cases h2 : inst1GoF2 v a d s1 with
            | none => rw [e2.none_iff h2] at hL; simp only at hL; subst hL; exact nn
            | some q2 =>
              obtain ⟨a', s2⟩ := q2
              obtain ⟨l2, m2⟩ := e2.some_eq h2
              simp only
              rw [l2] at hL; simp only at hL
              have g2 := i1_grows v a d s1.st a' s2.st g1.1 (isSome_ext g1.2.1 ka) (isSome_ext g1.2.1 hvd) l2
              subst hL
              exact pok_rb_rec hwf hd hvd g2.1 (g1.2.1.trans g2.2.1) m2 hL0
                ⟨isSome_ext g2.2.1 g1.2.2, g2.2.2⟩
      · rw [dif_pos hf, dif_neg ha, i1, if_neg hcut, hw]; simp only; rw [dif_pos hf, dif_neg ha]; exact nn
    · rw [dif_neg hf, i1, if_neg hcut, hw]; simp only; rw [dif_neg hf]; exact nn
  | lam t b =>
    obtain ⟨kt, kb⟩ := kids_lam hwf hw
    simp only
    by_cases ht : t < h
    · by_cases hb : b < h
      · rw [dif_pos ht, dif_pos hb]
        cases hmem : s.memo[(h, d)]? with
        | some r => exact hit r hmem
        | none =>
          simp only
          generalize hL : i1 v h d s.st = L
          have hL0 := hL
          rw [i1, if_neg hcut, hw] at hL
          simp only at hL
          rw [dif_pos ht, dif_pos hb] at hL
          have e1 := ih t ht d s hwf kt hvd hm
          cases h1 : inst1GoF2 v t d s with
          | none => rw [e1.none_iff h1] at hL; simp only at hL; subst hL; exact nn
          | some q1 =>
            obtain ⟨t', s1⟩ := q1
            obtain ⟨l12, m1⟩ := e1.some_eq h1
            simp only
            rw [l12] at hL; simp only at hL
            have g1 := i1_grows v t d s.st t' s1.st hwf kt hvd l12
            have e2 := ih b hb (d + 1) s1 g1.1 (isSome_ext g1.2.1 kb) (isSome_ext g1.2.1 hvd) m1
            cases h2 : inst1GoF2 v b (d + 1) s1 with
            | none => rw [e2.none_iff h2] at hL; simp only at hL; subst hL; exact nn
            | some q2 =>
              obtain ⟨b', s2⟩ := q2
              obtain ⟨l2, m2⟩ := e2.some_eq h2
              simp only
              rw [l2] at hL; simp only at hL
              have g2 := i1_grows v b (d + 1) s1.st b' s2.st g1.1 (isSome_ext g1.2.1 kb)
                (isSome_ext g1.2.1 hvd) l2
              subst hL
              exact pok_rb_rec hwf hd hvd g2.1 (g1.2.1.trans g2.2.1) m2 hL0
                ⟨isSome_ext g2.2.1 g1.2.2, g2.2.2⟩
      · rw [dif_pos ht, dif_neg hb, i1, if_neg hcut, hw]; simp only; rw [dif_pos ht, dif_neg hb]; exact nn
    · rw [dif_neg ht, i1, if_neg hcut, hw]; simp only; rw [dif_neg ht]; exact nn
  | forallE t b =>
    obtain ⟨kt, kb⟩ := kids_forallE hwf hw
    simp only
    by_cases ht : t < h
    · by_cases hb : b < h
      · rw [dif_pos ht, dif_pos hb]
        cases hmem : s.memo[(h, d)]? with
        | some r => exact hit r hmem
        | none =>
          simp only
          generalize hL : i1 v h d s.st = L
          have hL0 := hL
          rw [i1, if_neg hcut, hw] at hL
          simp only at hL
          rw [dif_pos ht, dif_pos hb] at hL
          have e1 := ih t ht d s hwf kt hvd hm
          cases h1 : inst1GoF2 v t d s with
          | none => rw [e1.none_iff h1] at hL; simp only at hL; subst hL; exact nn
          | some q1 =>
            obtain ⟨t', s1⟩ := q1
            obtain ⟨l12, m1⟩ := e1.some_eq h1
            simp only
            rw [l12] at hL; simp only at hL
            have g1 := i1_grows v t d s.st t' s1.st hwf kt hvd l12
            have e2 := ih b hb (d + 1) s1 g1.1 (isSome_ext g1.2.1 kb) (isSome_ext g1.2.1 hvd) m1
            cases h2 : inst1GoF2 v b (d + 1) s1 with
            | none => rw [e2.none_iff h2] at hL; simp only at hL; subst hL; exact nn
            | some q2 =>
              obtain ⟨b', s2⟩ := q2
              obtain ⟨l2, m2⟩ := e2.some_eq h2
              simp only
              rw [l2] at hL; simp only at hL
              have g2 := i1_grows v b (d + 1) s1.st b' s2.st g1.1 (isSome_ext g1.2.1 kb)
                (isSome_ext g1.2.1 hvd) l2
              subst hL
              exact pok_rb_rec hwf hd hvd g2.1 (g1.2.1.trans g2.2.1) m2 hL0
                ⟨isSome_ext g2.2.1 g1.2.2, g2.2.2⟩
      · rw [dif_pos ht, dif_neg hb, i1, if_neg hcut, hw]; simp only; rw [dif_pos ht, dif_neg hb]; exact nn
    · rw [dif_neg ht, i1, if_neg hcut, hw]; simp only; rw [dif_neg ht]; exact nn
  | letE t x b =>
    obtain ⟨kt, kx, kb⟩ := kids_letE hwf hw
    simp only
    by_cases ht : t < h
    · by_cases hx : x < h
      · by_cases hb : b < h
        · rw [dif_pos ht, dif_pos hx, dif_pos hb]
          cases hmem : s.memo[(h, d)]? with
          | some r => exact hit r hmem
          | none =>
            simp only
            generalize hL : i1 v h d s.st = L
            have hL0 := hL
            rw [i1, if_neg hcut, hw] at hL
            simp only at hL
            rw [dif_pos ht, dif_pos hx, dif_pos hb] at hL
            have e1 := ih t ht d s hwf kt hvd hm
            cases h1 : inst1GoF2 v t d s with
            | none => rw [e1.none_iff h1] at hL; simp only at hL; subst hL; exact nn
            | some q1 =>
              obtain ⟨t', s1⟩ := q1
              obtain ⟨l12, m1⟩ := e1.some_eq h1
              simp only
              rw [l12] at hL; simp only at hL
              have g1 := i1_grows v t d s.st t' s1.st hwf kt hvd l12
              have e2 := ih x hx d s1 g1.1 (isSome_ext g1.2.1 kx) (isSome_ext g1.2.1 hvd) m1
              cases h2 : inst1GoF2 v x d s1 with
              | none => rw [e2.none_iff h2] at hL; simp only at hL; subst hL; exact nn
              | some q2 =>
                obtain ⟨x', s2⟩ := q2
                obtain ⟨l2, m2⟩ := e2.some_eq h2
                simp only
                rw [l2] at hL; simp only at hL
                have g2 := i1_grows v x d s1.st x' s2.st g1.1 (isSome_ext g1.2.1 kx) (isSome_ext g1.2.1 hvd) l2
                have x12 := g1.2.1.trans g2.2.1
                have e3 := ih b hb (d + 1) s2 g2.1 (isSome_ext x12 kb) (isSome_ext x12 hvd) m2
                cases h3 : inst1GoF2 v b (d + 1) s2 with
                | none => rw [e3.none_iff h3] at hL; simp only at hL; subst hL; exact nn
                | some q3 =>
                  obtain ⟨b', s3⟩ := q3
                  obtain ⟨l3, m3⟩ := e3.some_eq h3
                  simp only
                  rw [l3] at hL; simp only at hL
                  have g3 := i1_grows v b (d + 1) s2.st b' s3.st g2.1 (isSome_ext x12 kb) (isSome_ext x12 hvd) l3
                  subst hL
                  exact pok_rb_rec hwf hd hvd g3.1 (x12.trans g3.2.1) m3 hL0
                    ⟨isSome_ext (g2.2.1.trans g3.2.1) g1.2.2, isSome_ext g3.2.1 g2.2.2, g3.2.2⟩
        · rw [dif_pos ht, dif_pos hx, dif_neg hb, i1, if_neg hcut, hw]; simp only
          rw [dif_pos ht, dif_pos hx, dif_neg hb]; exact nn
      · rw [dif_pos ht, dif_neg hx, i1, if_neg hcut, hw]; simp only; rw [dif_pos ht, dif_neg hx]; exact nn
    · rw [dif_neg ht, i1, if_neg hcut, hw]; simp only; rw [dif_neg ht]; exact nn
  | proj sn i e =>
    obtain ⟨kn, ke⟩ := kids_proj hwf hw
    simp only
    by_cases he : e < h
    · rw [dif_pos he]
      cases hmem : s.memo[(h, d)]? with
      | some r => exact hit r hmem
      | none =>
        simp only
        generalize hL : i1 v h d s.st = L
        have hL0 := hL
        rw [i1, if_neg hcut, hw] at hL
        simp only at hL
        rw [dif_pos he] at hL
        have e1 := ih e he d s hwf ke hvd hm
        cases h1 : inst1GoF2 v e d s with
        | none => rw [e1.none_iff h1] at hL; simp only at hL; subst hL; exact nn
        | some q1 =>
          obtain ⟨e', s1⟩ := q1
          obtain ⟨l12, m1⟩ := e1.some_eq h1
          simp only
          rw [l12] at hL; simp only at hL
          have g1 := i1_grows v e d s.st e' s1.st hwf ke hvd l12
          subst hL
          exact pok_rb_rec hwf hd hvd g1.1 g1.2.1 m1 hL0 ⟨isSomeN_ext g1.2.1 kn, g1.2.2⟩
    · rw [dif_neg he, i1, if_neg hcut, hw]; simp only; rw [dif_neg he]; exact nn

/-! ## `instRevGo` with one value refines `i1` -/

/-- A refinement step: every answer of `o` is `i1`'s answer `l`, and its memo is stable. -/
def ROK (v : Handle) (o : Option (Handle × WS)) (l : Option (Handle × Store)) : Prop :=
  ∀ r s', o = some (r, s') → l = some (r, s'.st) ∧ MOK v s'

theorem ROK.none (v : Handle) (l : Option (Handle × Store)) : ROK v none l := fun _ _ he => nomatch he

/-- The memo step of `instRevGo` (any policy): a hit is stable, a miss records a stable entry. -/
theorem withMemo_ref {p : MemoPolicy} {v h : Handle} {c : Nat} {s : WS} {body : WS → Option (Handle × WS)}
    (hwf : s.st.WF) (hd : (s.st.decodeE h).isSome) (hvd : (s.st.decodeE v).isSome) (hm : MOK v s)
    (hb : ROK v (body s) (i1 v h c s.st)) : ROK v (withMemo p h c s body) (i1 v h c s.st) := by
  intro r s' hrun
  unfold withMemo at hrun
  split at hrun
  · split at hrun
    · rename_i r₀ hmem
      cases hrun
      exact ⟨(hm h c _ hmem).2, hm⟩
    · split at hrun
      · cases hrun
      · rename_i r₁ s₁ hr₁
        cases hrun
        obtain ⟨hl, hm₁⟩ := hb _ _ hr₁
        have g := i1_grows v h c s.st _ _ hwf hd hvd hl
        exact ⟨hl, MOK.record hm₁ (isSome_ext g.2.1 hd)
          (i1_rewalk v h c s.st _ _ hwf hd hvd hl _ (Ext.refl _) g.1)⟩
  · exact hb r s' hrun

/-- The intern at the end of a descent of `instRevGo` against `i1`'s rebuild: when no child changed, the intern
finds `h` (the store is interned) and leaves the store unchanged. -/
theorem ref_intern {v : Handle} {s s2 : WS} {h : Handle} {orig new : NodeE}
    (hw : s.st.viewE? h = some orig) (hwf2 : s2.st.WF) (hx : Ext s.st s2.st)
    (hvd2 : (s2.st.decodeE v).isSome) (hm2 : MOK v s2) (hk : s2.st.KidsOK (.e new))
    (hc : (Node.e new).chunk2 = false := by rfl) :
    ROK v (s2.internF2 new) (rb s2.st h orig new) := by
  intro r s' hi
  obtain ⟨st', hin, rfl⟩ := WS.intern_eqE2 hc hi
  have g := growsC hc hwf2 hin hk
  refine ⟨?_, hm2.mono hwf2 hvd2 g.2.1 g.1⟩
  unfold rb
  by_cases heq : new = orig
  · subst heq
    rw [if_pos rfl]
    rw [internC_found hc hwf2 hx (node?_of_viewE hw)] at hin
    cases hin
    rfl
  · rw [if_neg heq]; exact hin

/-- **A term whose bound variables all lie below the cursor is unchanged**, handle and store: the rebuild finds no
child changed. -/
theorem i1_closed {v : Handle} {st : Store} {E : Expr} {h d : Nat} (hE : st.decodeE h = some E)
    (hb : E.bvarBound ≤ d) : i1 v h d st = some (h, st) := by
  induction E generalizing h d with
  | bvar i =>
    have hv := decodeE_bvar_inv hE
    simp only [Expr.bvarBound] at hb
    rw [i1]
    split
    · rfl
    · simp only [hv]
      rw [if_neg (by omega), if_neg (by omega)]
  | fvar idx T =>
    obtain ⟨_, ty, -, hv, -, -⟩ := decodeE_fvar_inv hE
    rw [i1]; split <;> simp only [hv]
  | sort u =>
    obtain ⟨uh, hv, -, -⟩ := decodeE_sort_inv hE
    rw [i1]; split <;> simp only [hv]
  | const nm us =>
    obtain ⟨nh, ush, hv, -, -, -, -⟩ := decodeE_const_inv hE
    rw [i1]; split <;> simp only [hv]
  | lit l =>
    cases l with
    | natVal w =>
      have hv := decodeE_natLit_inv hE
      rw [i1]; split <;> simp only [hv]
    | strVal x =>
      obtain ⟨sh, hv, -, -⟩ := decodeE_strLit_inv hE
      rw [i1]; split <;> simp only [hv]
    | byteArrayVal x =>
      obtain ⟨sh, hv, -, -, -⟩ := decodeE_byteLit_inv hE
      rw [i1]; split <;> simp only [hv]
  | app F A ihF ihA =>
    obtain ⟨f, a, hv, hfl, hal, hf, ha⟩ := decodeE_app_inv hE
    simp only [Expr.bvarBound] at hb
    rw [i1]
    split
    · rfl
    · have h1 := ihF (d := d) hf (by omega)
      have h2 := ihA (d := d) ha (by omega)
      simp only [hv, dif_pos hfl, dif_pos hal, h1, h2, rb, if_true]
  | lam T B ihT ihB =>
    obtain ⟨ty, b, hv, htl, hbl, ht, hbd⟩ := decodeE_lam_inv hE
    simp only [Expr.bvarBound] at hb
    rw [i1]
    split
    · rfl
    · have h1 := ihT (d := d) ht (by omega)
      have h2 := ihB (d := d + 1) hbd (by omega)
      simp only [hv, dif_pos htl, dif_pos hbl, h1, h2, rb, if_true]
  | forallE T B ihT ihB =>
    obtain ⟨ty, b, hv, htl, hbl, ht, hbd⟩ := decodeE_forallE_inv hE
    simp only [Expr.bvarBound] at hb
    rw [i1]
    split
    · rfl
    · have h1 := ihT (d := d) ht (by omega)
      have h2 := ihB (d := d + 1) hbd (by omega)
      simp only [hv, dif_pos htl, dif_pos hbl, h1, h2, rb, if_true]
  | letE T X B ihT ihX ihB =>
    obtain ⟨ty, x, b, hv, htl, hxl, hbl, ht, hx, hbd⟩ := decodeE_letE_inv hE
    simp only [Expr.bvarBound] at hb
    rw [i1]
    split
    · rfl
    · have h1 := ihT (d := d) ht (by omega)
      have h2 := ihX (d := d) hx (by omega)
      have h3 := ihB (d := d + 1) hbd (by omega)
      simp only [hv, dif_pos htl, dif_pos hxl, dif_pos hbl, h1, h2, h3, rb, if_true]
  | proj N i X ihX =>
    obtain ⟨nh, eh, hv, -, hel, -, he⟩ := decodeE_proj_inv hE
    simp only [Expr.bvarBound] at hb
    rw [i1]
    split
    · rfl
    · have h1 := ihX (d := d) he (by omega)
      simp only [hv, dif_pos hel, h1, rb, if_true]

theorem instRevGo_refines (p : MemoPolicy) (v : Handle) : ∀ (h : Handle) (d : Nat) (s : WS),
    s.st.WF → (s.st.decodeE h).isSome → (s.st.decodeE v).isSome → MOK v s →
    lbrCut s.st h d = false →
    ROK v (instRevGoF2 p #[v] 1 1 h d s) (i1 v h d s.st) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have henter : ∀ x, x < h → ∀ (d : Nat) (s : WS), s.st.WF → (s.st.decodeE x).isSome →
      (s.st.decodeE v).isSome → MOK v s →
      ROK v (instRevEnterF2 p #[v] 1 1 x d s) (i1 v x d s.st) := by
    intro x hx d s hwf hd hvd hm
    rw [instRevEnterF2]
    by_cases hcut : lbrCut s.st x d = true
    · rw [if_pos hcut]
      intro r s' he
      cases he
      exact ⟨by rw [i1, if_pos hcut], hm⟩
    · rw [if_neg hcut]
      exact ih x hx d s hwf hd hvd hm (by simpa using hcut)
  have hbody : ∀ x, x < h → ∀ (d : Nat) (s : WS), s.st.WF → (s.st.decodeE x).isSome →
      (s.st.decodeE v).isSome → MOK v s →
      ROK v (if d < satLbr then instRevEnterF2 p #[v] 1 1 x (d + 1) s else some (x, s)) (i1 v x (d + 1) s.st) := by
    intro x hx d s hwf hd hvd hm
    by_cases hdl : d < satLbr
    · rw [if_pos hdl]
      exact henter x hx (d + 1) s hwf hd hvd hm
    · rw [if_neg hdl]
      intro r s' he
      cases he
      obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
      have hle := decodeE_bvarBound_le hwf hE
      exact ⟨i1_closed hE (by omega), hm⟩
  intro d s hwf hd hvd hm hcut
  have hcut' : ¬ (lbrCut s.st h d = true) := by rw [hcut]; decide
  obtain ⟨w, hw⟩ := view_of_isSome hd
  have leaf : ROK v (some (h, s)) (some (h, s.st)) := fun r s' he => by cases he; exact ⟨rfl, hm⟩
  rw [instRevGoF2, hw]
  cases w with
  | bvar i =>
    rw [i1, if_neg hcut', hw]
    simp only
    by_cases hb : i < d
    · rw [if_pos hb, if_neg (by omega), if_neg (by omega)]
      exact leaf
    rw [if_neg hb]
    have hdi : d ≤ i := Nat.le_of_not_lt hb
    by_cases hj : i - d < 1
    · have hid : i = d := by omega
      have hlt : i - d < 1 ∧ 1 ≤ (#[v] : Array Handle).size := ⟨hj, by simp⟩
      rw [dif_pos hj, dif_pos hlt, if_pos hid]
      intro r s' hrun
      split at hrun
      · cases hrun
        exact ⟨by simp, hm⟩
      · rename_i hc
        exfalso; apply hc; simp; omega
    · have hid : ¬ i = d := by omega
      have hdi' : d < i := by omega
      rw [dif_neg hj, if_neg hid, if_pos hdi']
      intro r s' hrun
      obtain ⟨st', hin, rfl⟩ := WS.intern_eqE2 rfl hrun
      have g := growsC rfl hwf hin trivial
      exact ⟨hin, hm.mono hwf hvd g.2.1 g.1⟩
  | fvar _ _ => rw [i1, if_neg hcut', hw]; exact leaf
  | sort _ => rw [i1, if_neg hcut', hw]; exact leaf
  | const _ _ => rw [i1, if_neg hcut', hw]; exact leaf
  | natLit _ => rw [i1, if_neg hcut', hw]; exact leaf
  | strLit _ => rw [i1, if_neg hcut', hw]; exact leaf
  | app f a =>
    obtain ⟨kf, ka⟩ := kids_app hwf hw
    simp only
    by_cases hf : f < h
    · by_cases ha : a < h
      · rw [dif_pos hf, dif_pos ha]
        refine withMemo_ref hwf hd hvd hm ?_
        rw [i1, if_neg hcut', hw]; simp only; rw [dif_pos hf, dif_pos ha]
        have e1 := henter f hf d s hwf kf hvd hm
        cases h1 : instRevEnterF2 p #[v] 1 1 f d s with
        | none => exact ROK.none _ _
        | some q1 =>
          obtain ⟨f', s1⟩ := q1
          obtain ⟨l12, m1⟩ := e1 f' s1 h1
          simp only; rw [l12]; simp only
          have g1 := i1_grows v f d s.st f' s1.st hwf kf hvd l12
          have e2 := henter a ha d s1 g1.1 (isSome_ext g1.2.1 ka) (isSome_ext g1.2.1 hvd) m1
          cases h2 : instRevEnterF2 p #[v] 1 1 a d s1 with
          | none => exact ROK.none _ _
          | some q2 =>
            obtain ⟨a', s2⟩ := q2
            obtain ⟨l2, m2⟩ := e2 a' s2 h2
            simp only; rw [l2]; simp only
            have g2 := i1_grows v a d s1.st a' s2.st g1.1 (isSome_ext g1.2.1 ka) (isSome_ext g1.2.1 hvd) l2
            have x12 := g1.2.1.trans g2.2.1
            exact ref_intern hw g2.1 x12 (isSome_ext x12 hvd) m2 ⟨isSome_ext g2.2.1 g1.2.2, g2.2.2⟩
      · rw [dif_pos hf, dif_neg ha]; exact ROK.none _ _
    · rw [dif_neg hf]; exact ROK.none _ _
  | lam t b =>
    obtain ⟨kt, kb⟩ := kids_lam hwf hw
    simp only
    by_cases ht : t < h
    · by_cases hb : b < h
      · rw [dif_pos ht, dif_pos hb]
        refine withMemo_ref hwf hd hvd hm ?_
        rw [i1, if_neg hcut', hw]; simp only; rw [dif_pos ht, dif_pos hb]
        have e1 := henter t ht d s hwf kt hvd hm
        cases h1 : instRevEnterF2 p #[v] 1 1 t d s with
        | none => exact ROK.none _ _
        | some q1 =>
          obtain ⟨t', s1⟩ := q1
          obtain ⟨l12, m1⟩ := e1 t' s1 h1
          simp only; rw [l12]; simp only
          have g1 := i1_grows v t d s.st t' s1.st hwf kt hvd l12
          have e2 := hbody b hb d s1 g1.1 (isSome_ext g1.2.1 kb) (isSome_ext g1.2.1 hvd) m1
          cases h2 : (if d < satLbr then instRevEnterF2 p #[v] 1 1 b (d + 1) s1 else some (b, s1)) with
          | none => exact ROK.none _ _
          | some q2 =>
            obtain ⟨b', s2⟩ := q2
            obtain ⟨l2, m2⟩ := e2 b' s2 h2
            simp only; rw [l2]; simp only
            have g2 := i1_grows v b (d + 1) s1.st b' s2.st g1.1 (isSome_ext g1.2.1 kb)
              (isSome_ext g1.2.1 hvd) l2
            have x12 := g1.2.1.trans g2.2.1
            exact ref_intern hw g2.1 x12 (isSome_ext x12 hvd) m2 ⟨isSome_ext g2.2.1 g1.2.2, g2.2.2⟩
      · rw [dif_pos ht, dif_neg hb]; exact ROK.none _ _
    · rw [dif_neg ht]; exact ROK.none _ _
  | forallE t b =>
    obtain ⟨kt, kb⟩ := kids_forallE hwf hw
    simp only
    by_cases ht : t < h
    · by_cases hb : b < h
      · rw [dif_pos ht, dif_pos hb]
        refine withMemo_ref hwf hd hvd hm ?_
        rw [i1, if_neg hcut', hw]; simp only; rw [dif_pos ht, dif_pos hb]
        have e1 := henter t ht d s hwf kt hvd hm
        cases h1 : instRevEnterF2 p #[v] 1 1 t d s with
        | none => exact ROK.none _ _
        | some q1 =>
          obtain ⟨t', s1⟩ := q1
          obtain ⟨l12, m1⟩ := e1 t' s1 h1
          simp only; rw [l12]; simp only
          have g1 := i1_grows v t d s.st t' s1.st hwf kt hvd l12
          have e2 := hbody b hb d s1 g1.1 (isSome_ext g1.2.1 kb) (isSome_ext g1.2.1 hvd) m1
          cases h2 : (if d < satLbr then instRevEnterF2 p #[v] 1 1 b (d + 1) s1 else some (b, s1)) with
          | none => exact ROK.none _ _
          | some q2 =>
            obtain ⟨b', s2⟩ := q2
            obtain ⟨l2, m2⟩ := e2 b' s2 h2
            simp only; rw [l2]; simp only
            have g2 := i1_grows v b (d + 1) s1.st b' s2.st g1.1 (isSome_ext g1.2.1 kb)
              (isSome_ext g1.2.1 hvd) l2
            have x12 := g1.2.1.trans g2.2.1
            exact ref_intern hw g2.1 x12 (isSome_ext x12 hvd) m2 ⟨isSome_ext g2.2.1 g1.2.2, g2.2.2⟩
      · rw [dif_pos ht, dif_neg hb]; exact ROK.none _ _
    · rw [dif_neg ht]; exact ROK.none _ _
  | letE t x b =>
    obtain ⟨kt, kx, kb⟩ := kids_letE hwf hw
    simp only
    by_cases ht : t < h
    · by_cases hx : x < h
      · by_cases hb : b < h
        · rw [dif_pos ht, dif_pos hx, dif_pos hb]
          refine withMemo_ref hwf hd hvd hm ?_
          rw [i1, if_neg hcut', hw]; simp only; rw [dif_pos ht, dif_pos hx, dif_pos hb]
          have e1 := henter t ht d s hwf kt hvd hm
          cases h1 : instRevEnterF2 p #[v] 1 1 t d s with
          | none => exact ROK.none _ _
          | some q1 =>
            obtain ⟨t', s1⟩ := q1
            obtain ⟨l12, m1⟩ := e1 t' s1 h1
            simp only; rw [l12]; simp only
            have g1 := i1_grows v t d s.st t' s1.st hwf kt hvd l12
            have e2 := henter x hx d s1 g1.1 (isSome_ext g1.2.1 kx) (isSome_ext g1.2.1 hvd) m1
            cases h2 : instRevEnterF2 p #[v] 1 1 x d s1 with
            | none => exact ROK.none _ _
            | some q2 =>
              obtain ⟨x', s2⟩ := q2
              obtain ⟨l2, m2⟩ := e2 x' s2 h2
              simp only; rw [l2]; simp only
              have g2 := i1_grows v x d s1.st x' s2.st g1.1 (isSome_ext g1.2.1 kx) (isSome_ext g1.2.1 hvd) l2
              have x12 := g1.2.1.trans g2.2.1
              have e3 := hbody b hb d s2 g2.1 (isSome_ext x12 kb) (isSome_ext x12 hvd) m2
              cases h3 : (if d < satLbr then instRevEnterF2 p #[v] 1 1 b (d + 1) s2 else some (b, s2)) with
              | none => exact ROK.none _ _
              | some q3 =>
                obtain ⟨b', s3⟩ := q3
                obtain ⟨l3, m3⟩ := e3 b' s3 h3
                simp only; rw [l3]; simp only
                have g3 := i1_grows v b (d + 1) s2.st b' s3.st g2.1 (isSome_ext x12 kb) (isSome_ext x12 hvd) l3
                have x13 := x12.trans g3.2.1
                exact ref_intern hw g3.1 x13 (isSome_ext x13 hvd) m3
                  ⟨isSome_ext (g2.2.1.trans g3.2.1) g1.2.2, isSome_ext g3.2.1 g2.2.2, g3.2.2⟩
        · rw [dif_pos ht, dif_pos hx, dif_neg hb]; exact ROK.none _ _
      · rw [dif_pos ht, dif_neg hx]; exact ROK.none _ _
    · rw [dif_neg ht]; exact ROK.none _ _
  | proj sn i e =>
    obtain ⟨kn, ke⟩ := kids_proj hwf hw
    simp only
    by_cases he : e < h
    · rw [dif_pos he]
      refine withMemo_ref hwf hd hvd hm ?_
      rw [i1, if_neg hcut', hw]; simp only; rw [dif_pos he]
      have e1 := henter e he d s hwf ke hvd hm
      cases h1 : instRevEnterF2 p #[v] 1 1 e d s with
      | none => exact ROK.none _ _
      | some q1 =>
        obtain ⟨e', s1⟩ := q1
        obtain ⟨l12, m1⟩ := e1 e' s1 h1
        simp only; rw [l12]; simp only
        have g1 := i1_grows v e d s.st e' s1.st hwf ke hvd l12
        exact ref_intern hw g1.1 g1.2.1 (isSome_ext g1.2.1 hvd) m1 ⟨isSomeN_ext g1.2.1 kn, g1.2.2⟩
    · rw [dif_neg he]; exact ROK.none _ _

/-! ## The top -/

/-- The model's `inst1W` (a fresh memo) is the memo-free walk, handle and store. -/
theorem inst1W_eq_i1 {st : Store} (hwf : st.WF) {e v : Handle} (hd : (st.decodeE e).isSome)
    (hv : (st.decodeE v).isSome) (d : Nat) : inst1WF2 st e v d = i1 v e d st := by
  have h := (inst1Go_memo v e d { st := st } hwf hd hv (MOK.empty v st)).1
  unfold inst1WF2
  rw [← h]; rcases inst1GoF2 v e d { st := st } with _ | ⟨r, w⟩ <;> rfl

end I1

open I1 in
/-- **The machine's instantiate1 walk (the bulk walk with ONE value) gives the model's `inst1W`**, handle AND
store, for every memo policy: a result of `instRevRangeW p st e #[v] 0 1 d` is `inst1W st e v d`. -/
theorem inst1W_of_instRev (p : MemoPolicy) {st : Store} (hwf : st.WF) {e v : Handle}
    (hd : (st.decodeE e).isSome) (hv : (st.decodeE v).isSome) {d : Nat} {r : Handle} {st' : Store} :
    instRevRangeWF2 p st e #[v] 0 1 d = some (r, st') → inst1WF2 st e v d = some (r, st') := by
  intro H
  rw [inst1W_eq_i1 hwf hd hv d]
  have hs : min 1 (#[v] : Array Handle).size = 1 := rfl
  unfold instRevRangeWF2 at H
  simp only [hs, Nat.sub_zero] at H
  rw [if_neg (by decide)] at H
  by_cases hcut : lbrCut st e d = true
  · rw [if_pos hcut] at H
    cases H
    rw [i1, if_pos hcut]
  · rw [if_neg hcut] at H
    by_cases hdl : d < satLbr
    · rw [if_pos hdl] at H
      cases hg : instRevGoF2 p #[v] 1 1 e d { st := st } with
      | none => rw [hg] at H; cases H
      | some q =>
        obtain ⟨r0, w⟩ := q
        rw [hg] at H
        simp only at H
        cases H
        exact (instRevGo_refines p v e d { st := st } hwf hd hv (MOK.empty v st) (by simpa using hcut)
          _ w hg).1
    · rw [if_neg hdl] at H; cases H

end ConLecheX86.F2.Prove.Walk
