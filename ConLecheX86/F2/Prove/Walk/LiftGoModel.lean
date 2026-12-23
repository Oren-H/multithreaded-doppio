import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.Prove.Store.Views
import ConLecheX86.M1.LinkInternAux
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Walk.LiftGoModel

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk.LiftGo
open_if_ns ConLecheX86.Prove.Walk.LiftGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftGo

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Walk

theorem lwE_cut {amount : Nat} {st : Store} {x : Handle} {c : Nat} (hc : lbrCut st x c = true) :
    lwE amount x c st = some (x, st) := by
  rw [lwE, if_pos hc]

theorem lwE_go {amount : Nat} {st : Store} {x : Handle} {c : Nat} (hc : lbrCut st x c = false) :
    lwE amount x c st = lw amount x c st := by
  rw [lwE]; simp [hc]

theorem lw_leaf {amount : Nat} {st : Store} {h : Handle} {c : Nat} {v : NodeE} (hv : st.viewE? h = some v)
    (h1 : tagOf (.e v) ≠ 1) (h5 : tagOf (.e v) ≠ 5) (h6 : tagOf (.e v) ≠ 6) (h7 : tagOf (.e v) ≠ 7)
    (h8 : tagOf (.e v) ≠ 8) (h11 : tagOf (.e v) ≠ 11) :
    lw amount h c st = some (h, st) := by
  rw [lw]
  cases v <;> simp_all [tagOf]

theorem lw_bvar {amount : Nat} {st : Store} {h : Handle} {c i : Nat} (hv : st.viewE? h = some (.bvar i))
    (hci : c ≤ i) : lw amount h c st = st.mkBVar2 (i + amount) := by
  rw [lw]
  simp only [hv, if_pos hci, Store.mkBVar2]

theorem lw_app_run {amount : Nat} {st st1 st2 : Store} {h f a f' a' : Handle} {c : Nat}
    (hv : st.viewE? h = some (.app f a)) (hf : f < h) (ha : a < h)
    (h1 : lwE amount f c st = some (f', st1)) (h2 : lwE amount a c st1 = some (a', st2)) :
    lw amount h c st = st2.mkApp2 f' a' := by
  rw [lw]
  simp only [hv, dif_pos hf, dif_pos ha, h1, h2, Store.mkApp2]

theorem lw_lam_run {amount : Nat} {st st1 st2 : Store} {h ty b ty' b' : Handle} {c : Nat}
    (hv : st.viewE? h = some (.lam ty b)) (ht : ty < h) (hb : b < h) (hc1 : c < satLbr)
    (h1 : lwE amount ty c st = some (ty', st1)) (h2 : lwE amount b (c + 1) st1 = some (b', st2)) :
    lw amount h c st = st2.mkLam2 ty' b' := by
  rw [lw]
  simp only [hv, dif_pos ht, dif_pos hb, if_pos hc1, h1, h2, Store.mkLam2]

theorem lw_forallE_run {amount : Nat} {st st1 st2 : Store} {h ty b ty' b' : Handle} {c : Nat}
    (hv : st.viewE? h = some (.forallE ty b)) (ht : ty < h) (hb : b < h) (hc1 : c < satLbr)
    (h1 : lwE amount ty c st = some (ty', st1)) (h2 : lwE amount b (c + 1) st1 = some (b', st2)) :
    lw amount h c st = st2.mkForallE2 ty' b' := by
  rw [lw]
  simp only [hv, dif_pos ht, dif_pos hb, if_pos hc1, h1, h2, Store.mkForallE2]

theorem lw_letE_run {amount : Nat} {st st1 st2 st3 : Store} {h ty x b ty' x' b' : Handle} {c : Nat}
    (hv : st.viewE? h = some (.letE ty x b)) (ht : ty < h) (hx : x < h) (hb : b < h) (hc1 : c < satLbr)
    (h1 : lwE amount ty c st = some (ty', st1)) (h2 : lwE amount x c st1 = some (x', st2))
    (h3 : lwE amount b (c + 1) st2 = some (b', st3)) :
    lw amount h c st = st3.mkLetE2 ty' x' b' := by
  rw [lw]
  simp only [hv, dif_pos ht, dif_pos hx, dif_pos hb, if_pos hc1, h1, h2, h3, Store.mkLetE2]

theorem lw_proj_run {amount : Nat} {st st1 : Store} {h sn e e' : Handle} {i c : Nat}
    (hv : st.viewE? h = some (.proj sn i e)) (he : e < h) (h1 : lwE amount e c st = some (e', st1)) :
    lw amount h c st = st1.mkProj2 sn i e' := by
  rw [lw]
  simp only [hv, dif_pos he, h1, Store.mkProj2]

/-- A child at the depth `satLbr` that is cut, or at which the walk returns the child itself. -/
theorem lwE_edge {amount : Nat} {st : Store} {x : Handle}
    (hx : lbrCut st x satLbr = false → Stable amount st x satLbr x) : lwE amount x satLbr st = some (x, st) := by
  cases hc : lbrCut st x satLbr with
  | true => exact lwE_cut hc
  | false => rw [lwE_go hc]; exact hx hc

/-- A variable below the depth stays. -/
theorem edge_bvar {amount : Nat} {st : Store} {h : Handle} {i : Nat} (hv : st.viewE? h = some (.bvar i))
    (hi : i < satLbr) : Stable amount st h satLbr h := by
  rw [Stable, lw]
  simp only [hv, if_neg (Nat.not_le.mpr hi)]

theorem edge_app {amount : Nat} {st : Store} {h f a : Handle} (hwf : st.WF) (hv : st.viewE? h = some (.app f a))
    (h1 : lwE amount f satLbr st = some (f, st)) (h2 : lwE amount a satLbr st = some (a, st)) :
    Stable amount st h satLbr h := by
  have hk := kids_lt hwf hv
  rw [Stable, lw_app_run hv (hk f (by simp [Node.kids])) (hk a (by simp [Node.kids])) h1 h2]
  exact internE_found hwf (Ext.refl _) (node?_of_viewE hv)

/-- A binder at the depth `satLbr`: its body is not walked. -/
theorem edge_lam {amount : Nat} {st : Store} {h ty b : Handle} (hwf : st.WF) (hv : st.viewE? h = some (.lam ty b))
    (h1 : lwE amount ty satLbr st = some (ty, st)) : Stable amount st h satLbr h := by
  have hk := kids_lt hwf hv
  rw [Stable, lw]
  simp only [hv, dif_pos (hk ty (by simp [Node.kids])), dif_pos (hk b (by simp [Node.kids])), h1,
    if_neg (Nat.lt_irrefl satLbr)]
  exact internE_found hwf (Ext.refl _) (node?_of_viewE hv)

theorem edge_forallE {amount : Nat} {st : Store} {h ty b : Handle} (hwf : st.WF)
    (hv : st.viewE? h = some (.forallE ty b)) (h1 : lwE amount ty satLbr st = some (ty, st)) :
    Stable amount st h satLbr h := by
  have hk := kids_lt hwf hv
  rw [Stable, lw]
  simp only [hv, dif_pos (hk ty (by simp [Node.kids])), dif_pos (hk b (by simp [Node.kids])), h1,
    if_neg (Nat.lt_irrefl satLbr)]
  exact internE_found hwf (Ext.refl _) (node?_of_viewE hv)

theorem edge_letE {amount : Nat} {st : Store} {h ty x b : Handle} (hwf : st.WF)
    (hv : st.viewE? h = some (.letE ty x b)) (h1 : lwE amount ty satLbr st = some (ty, st))
    (h2 : lwE amount x satLbr st = some (x, st)) : Stable amount st h satLbr h := by
  have hk := kids_lt hwf hv
  rw [Stable, lw]
  simp only [hv, dif_pos (hk ty (by simp [Node.kids])), dif_pos (hk x (by simp [Node.kids])),
    dif_pos (hk b (by simp [Node.kids])), h1, h2, if_neg (Nat.lt_irrefl satLbr)]
  exact internE_found hwf (Ext.refl _) (node?_of_viewE hv)

theorem edge_proj {amount : Nat} {st : Store} {h sn e : Handle} {i : Nat} (hwf : st.WF)
    (hv : st.viewE? h = some (.proj sn i e)) (h1 : lwE amount e satLbr st = some (e, st)) :
    Stable amount st h satLbr h := by
  have hk := kids_lt hwf hv
  rw [Stable, lw_proj_run hv (hk e (by simp [Node.kids])) h1]
  exact internE_found hwf (Ext.refl _) (node?_of_viewE hv)

/-- **A walk at the depth `satLbr` that ends returns the term itself and leaves the store.** -/
theorem edge_self (amount : Nat) : ∀ (h : Handle) (st : Store) (r : Handle) (st' : Store),
    st.WF → (st.decodeE h).isSome → lw amount h satLbr st = some (r, st') → r = h ∧ st' = st := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro st r st' hwf hd hrun
  have henter : ∀ x, x < h → ∀ (r : Handle) (st' : Store), (st.decodeE x).isSome →
      lwE amount x satLbr st = some (r, st') → r = x ∧ st' = st := by
    intro x hx r st' hd hrun
    rw [lwE] at hrun
    split at hrun
    · cases hrun; exact ⟨rfl, rfl⟩
    · exact ih x hx st r st' hwf hd hrun
  obtain ⟨v, hv⟩ := view_of_isSome hd
  have hfin : st.internE2 v = some (r, st') → r = h ∧ st' = st := by
    intro hi
    rw [internE_found hwf (Ext.refl _) (node?_of_viewE hv)] at hi
    cases hi; exact ⟨rfl, rfl⟩
  rw [lw, hv] at hrun
  cases v with
  | bvar i =>
    simp only at hrun
    split at hrun
    · rename_i hci
      have hw' := (GrowsTo.intern hwf hrun trivial).1
      have hn := internE_node hwf hrun
      unfold Store.node? at hn
      obtain ⟨ent, he, hen⟩ := Option.map_eq_some_iff.mp hn
      have hfit := hw'.fits _ _ he
      rw [hen] at hfit
      simp only [Node.fits, decide_eq_true_eq] at hfit
      have h0 : amount = 0 := by simp only [satLbr] at hci; omega
      subst h0
      exact hfin hrun
    · cases hrun; exact ⟨rfl, rfl⟩
  | fvar _ _ => cases hrun; exact ⟨rfl, rfl⟩
  | sort _ => cases hrun; exact ⟨rfl, rfl⟩
  | const _ _ => cases hrun; exact ⟨rfl, rfl⟩
  | natLit _ => cases hrun; exact ⟨rfl, rfl⟩
  | strLit _ => cases hrun; exact ⟨rfl, rfl⟩
  | app f a =>
    obtain ⟨kf, ka⟩ := kids_app hwf hv
    have hk := kids_lt hwf hv
    simp only [dif_pos (hk f (by simp [Node.kids])), dif_pos (hk a (by simp [Node.kids]))] at hrun
    cases h1 : lwE amount f satLbr st with
    | none => rw [h1] at hrun; cases hrun
    | some p1 =>
      obtain ⟨f', s1⟩ := p1
      obtain ⟨rfl, rfl⟩ := henter f (hk f (by simp [Node.kids])) f' s1 kf h1
      rw [h1] at hrun
      simp only at hrun
      cases h2 : lwE amount a satLbr s1 with
      | none => rw [h2] at hrun; cases hrun
      | some p2 =>
        obtain ⟨a', s2⟩ := p2
        obtain ⟨rfl, rfl⟩ := henter a (hk a (by simp [Node.kids])) a' s2 ka h2
        rw [h2] at hrun
        exact hfin hrun
  | lam t b =>
    obtain ⟨kt, kb⟩ := kids_lam hwf hv
    have hk := kids_lt hwf hv
    simp only [dif_pos (hk t (by simp [Node.kids])), dif_pos (hk b (by simp [Node.kids])),
      if_neg (Nat.lt_irrefl satLbr)] at hrun
    cases h1 : lwE amount t satLbr st with
    | none => rw [h1] at hrun; cases hrun
    | some p1 =>
      obtain ⟨t', s1⟩ := p1
      obtain ⟨rfl, rfl⟩ := henter t (hk t (by simp [Node.kids])) t' s1 kt h1
      rw [h1] at hrun
      exact hfin hrun
  | forallE t b =>
    obtain ⟨kt, kb⟩ := kids_forallE hwf hv
    have hk := kids_lt hwf hv
    simp only [dif_pos (hk t (by simp [Node.kids])), dif_pos (hk b (by simp [Node.kids])),
      if_neg (Nat.lt_irrefl satLbr)] at hrun
    cases h1 : lwE amount t satLbr st with
    | none => rw [h1] at hrun; cases hrun
    | some p1 =>
      obtain ⟨t', s1⟩ := p1
      obtain ⟨rfl, rfl⟩ := henter t (hk t (by simp [Node.kids])) t' s1 kt h1
      rw [h1] at hrun
      exact hfin hrun
  | letE t x b =>
    obtain ⟨kt, kx, kb⟩ := kids_letE hwf hv
    have hk := kids_lt hwf hv
    simp only [dif_pos (hk t (by simp [Node.kids])), dif_pos (hk x (by simp [Node.kids])),
      dif_pos (hk b (by simp [Node.kids])), if_neg (Nat.lt_irrefl satLbr)] at hrun
    cases h1 : lwE amount t satLbr st with
    | none => rw [h1] at hrun; cases hrun
    | some p1 =>
      obtain ⟨t', s1⟩ := p1
      obtain ⟨rfl, rfl⟩ := henter t (hk t (by simp [Node.kids])) t' s1 kt h1
      rw [h1] at hrun
      simp only at hrun
      cases h2 : lwE amount x satLbr s1 with
      | none => rw [h2] at hrun; cases hrun
      | some p2 =>
        obtain ⟨x', s2⟩ := p2
        obtain ⟨rfl, rfl⟩ := henter x (hk x (by simp [Node.kids])) x' s2 kx h2
        rw [h2] at hrun
        exact hfin hrun
  | proj sn i e =>
    obtain ⟨kn, ke⟩ := kids_proj hwf hv
    have hk := kids_lt hwf hv
    simp only [dif_pos (hk e (by simp [Node.kids]))] at hrun
    cases h1 : lwE amount e satLbr st with
    | none => rw [h1] at hrun; cases hrun
    | some p1 =>
      obtain ⟨e', s1⟩ := p1
      obtain ⟨rfl, rfl⟩ := henter e (hk e (by simp [Node.kids])) e' s1 ke h1
      rw [h1] at hrun
      exact hfin hrun

end ConLecheX86.F2.Prove.Walk.LiftGo
