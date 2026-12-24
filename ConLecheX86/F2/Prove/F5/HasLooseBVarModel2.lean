import ConLecheX86.M3b.ProjGuard
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.M1.LinkBase

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F5.HLB

/-! ## The disjunction of two optional answers, in the models' order -/

/-- The models' `match x with | some true => some true | some false => y | none => none`. -/
def orB (x y : Option Bool) : Option Bool :=
  match x with
  | some true => some true
  | some false => y
  | none => none

theorem orB_false (x : Option Bool) : orB x (some false) = x := by
  rcases x with _ | _ | _ <;> rfl

theorem orB_isSome {x y : Option Bool} (hx : x.isSome) (hy : y.isSome) : (orB x y).isSome := by
  rcases x with _ | _ | _
  · cases hx
  · exact hy
  · rfl

theorem orB_some {bx by' : Bool} : orB (some bx) (some by') = some (bx || by') := by
  cases bx <;> rfl

/-! ## The children of a node that decodes -/

/-- What a node that decodes says of its expression children: below it, and decoding. -/
def KidsDec (st : Store) (h : Handle) : NodeE → Prop
  | .app f a => f < h ∧ a < h ∧ (st.decodeE f).isSome ∧ (st.decodeE a).isSome
  | .lam ty b => ty < h ∧ b < h ∧ (st.decodeE ty).isSome ∧ (st.decodeE b).isSome
  | .forallE ty b => ty < h ∧ b < h ∧ (st.decodeE ty).isSome ∧ (st.decodeE b).isSome
  | .letE ty v b => ty < h ∧ v < h ∧ b < h ∧ (st.decodeE ty).isSome ∧ (st.decodeE v).isSome ∧
      (st.decodeE b).isSome
  | .proj sn _ e => sn < h ∧ e < h ∧ (st.decodeE e).isSome
  | _ => True

theorem kids_of_decodeE {st : Store} {h : Handle} {v : NodeE} (hd : (st.decodeE h).isSome)
    (hv : st.viewE? h = some v) : KidsDec st h v := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  cases E with
  | app ef ea =>
    obtain ⟨f, a, hv', hf, ha, hdf, hda⟩ := decodeE_app_inv hE
    rw [hv] at hv'; cases hv'
    exact ⟨hf, ha, by rw [hdf]; rfl, by rw [hda]; rfl⟩
  | lam et eb =>
    obtain ⟨ty, b, hv', h1, h2, h3, h4⟩ := decodeE_lam_inv hE
    rw [hv] at hv'; cases hv'
    exact ⟨h1, h2, by rw [h3]; rfl, by rw [h4]; rfl⟩
  | forallE et eb =>
    obtain ⟨ty, b, hv', h1, h2, h3, h4⟩ := decodeE_forallE_inv hE
    rw [hv] at hv'; cases hv'
    exact ⟨h1, h2, by rw [h3]; rfl, by rw [h4]; rfl⟩
  | letE et ev eb =>
    obtain ⟨ty, vv, b, hv', h1, h2, h3, h4, h5, h6⟩ := decodeE_letE_inv hE
    rw [hv] at hv'; cases hv'
    exact ⟨h1, h2, h3, by rw [h4]; rfl, by rw [h5]; rfl, by rw [h6]; rfl⟩
  | proj n i e =>
    obtain ⟨nh, eh, hv', h1, h2, h3, h4⟩ := decodeE_proj_inv hE
    rw [hv] at hv'; cases hv'
    exact ⟨h1, h2, by rw [h4]; rfl⟩
  | bvar i =>
    have hv' := decodeE_bvar_inv hE
    rw [hv] at hv'; cases hv'; trivial
  | fvar idx ety =>
    obtain ⟨_, ty, -, hv', -⟩ := decodeE_fvar_inv hE
    rw [hv] at hv'; cases hv'; trivial
  | sort u =>
    obtain ⟨uh, hv', -⟩ := decodeE_sort_inv hE
    rw [hv] at hv'; cases hv'; trivial
  | const n us =>
    obtain ⟨nh, ush, hv', -⟩ := decodeE_const_inv hE
    rw [hv] at hv'; cases hv'; trivial
  | lit l =>
    cases l with
    | natVal n =>
      have hv' := decodeE_natLit_inv hE
      rw [hv] at hv'; cases hv'; trivial
    | strVal x =>
      obtain ⟨sh, hv', -⟩ := decodeE_strLit_inv hE
      rw [hv] at hv'; cases hv'; trivial
    | byteArrayVal x =>
      obtain ⟨sh, hv', -⟩ := decodeE_byteLit_inv hE
      rw [hv] at hv'; cases hv'; trivial

/-- A handle that decodes is a live expression node. -/
theorem view_of_decodeE {st : Store} {h : Handle} (hd : (st.decodeE h).isSome) : ∃ v, st.viewE? h = some v := by
  obtain ⟨v, hv⟩ := live_of_decodeE hd
  exact ⟨v, by unfold Store.viewE?; rw [hv]⟩

/-! ## The arms of `looseBVarInS` -/

section arms
variable {st : Store} {w : Nat} {h d : Nat}

theorem lbi_cut (hc : lbrCut st h d = true) : looseBVarInS st w h d = some false := by
  rw [looseBVarInS]; simp only [hc, ite_true]

theorem lbi_bvar {j : Nat} (hc : lbrCut st h d = false) (hv : st.viewE? h = some (.bvar j)) :
    looseBVarInS st w h d = some (decide (d ≤ j) && decide (j < d + w)) := by
  rw [looseBVarInS]; simp only [hc, hv, Bool.false_eq_true, ite_false]

theorem lbi_app {f a : Nat} (hc : lbrCut st h d = false) (hv : st.viewE? h = some (.app f a)) (hf : f < h)
    (ha : a < h) : looseBVarInS st w h d = orB (looseBVarInS st w f d) (looseBVarInS st w a d) := by
  rw [looseBVarInS]; simp only [hc, hv, hf, ha, Bool.false_eq_true, ite_false, ite_true]; rfl

theorem lbi_lam {ty b : Nat} (hc : lbrCut st h d = false) (hv : st.viewE? h = some (.lam ty b)) (h1 : ty < h)
    (h2 : b < h) : looseBVarInS st w h d = orB (looseBVarInS st w ty d) (looseBVarInS st w b (d + 1)) := by
  rw [looseBVarInS]; simp only [hc, hv, h1, h2, Bool.false_eq_true, ite_false, ite_true]; rfl

theorem lbi_forallE {ty b : Nat} (hc : lbrCut st h d = false) (hv : st.viewE? h = some (.forallE ty b))
    (h1 : ty < h) (h2 : b < h) :
    looseBVarInS st w h d = orB (looseBVarInS st w ty d) (looseBVarInS st w b (d + 1)) := by
  rw [looseBVarInS]; simp only [hc, hv, h1, h2, Bool.false_eq_true, ite_false, ite_true]; rfl

theorem lbi_letE {ty v b : Nat} (hc : lbrCut st h d = false) (hv : st.viewE? h = some (.letE ty v b))
    (h1 : ty < h) (h2 : v < h) (h3 : b < h) :
    looseBVarInS st w h d =
      orB (looseBVarInS st w ty d) (orB (looseBVarInS st w v d) (looseBVarInS st w b (d + 1))) := by
  rw [looseBVarInS]; simp only [hc, hv, h1, h2, h3, Bool.false_eq_true, ite_false, ite_true]; rfl

theorem lbi_proj {sn i e : Nat} (hc : lbrCut st h d = false) (hv : st.viewE? h = some (.proj sn i e))
    (h1 : e < h) : looseBVarInS st w h d = looseBVarInS st w e d := by
  rw [looseBVarInS]; simp only [hc, hv, h1, Bool.false_eq_true, ite_false, ite_true]

/-- The leaves without a bvar (`fvar`, `sort`, `const`, `natLit`, `strLit`): `some false`. -/
def NoWalk : NodeE → Prop
  | .fvar .. | .sort _ | .const .. | .natLit _ | .strLit _ => True
  | _ => False

theorem lbi_leaf {v : NodeE} (hc : lbrCut st h d = false) (hv : st.viewE? h = some v) (hl : NoWalk v) :
    looseBVarInS st w h d = some false := by
  rw [looseBVarInS]
  cases v <;> simp only [NoWalk] at hl <;> simp only [hc, hv, Bool.false_eq_true, ite_false]

end arms

/-! ## (1) Totality -/

/-- **`looseBVarInS` answers on every handle that decodes**, at every cursor and window. -/
theorem lbi_some {st : Store} {w : Nat} : ∀ (h d : Nat), (st.decodeE h).isSome → (looseBVarInS st w h d).isSome := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro d hd
    cases hc : lbrCut st h d
    · obtain ⟨v, hv⟩ := view_of_decodeE hd
      have hk := kids_of_decodeE hd hv
      cases v with
      | bvar j => rw [lbi_bvar hc hv]; rfl
      | app f a =>
        obtain ⟨h1, h2, h3, h4⟩ := hk
        rw [lbi_app hc hv h1 h2]; exact orB_isSome (ih f h1 d h3) (ih a h2 d h4)
      | lam ty b =>
        obtain ⟨h1, h2, h3, h4⟩ := hk
        rw [lbi_lam hc hv h1 h2]; exact orB_isSome (ih ty h1 d h3) (ih b h2 (d + 1) h4)
      | forallE ty b =>
        obtain ⟨h1, h2, h3, h4⟩ := hk
        rw [lbi_forallE hc hv h1 h2]; exact orB_isSome (ih ty h1 d h3) (ih b h2 (d + 1) h4)
      | letE ty vv b =>
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hk
        rw [lbi_letE hc hv h1 h2 h3]
        exact orB_isSome (ih ty h1 d h4) (orB_isSome (ih vv h2 d h5) (ih b h3 (d + 1) h6))
      | proj sn i e =>
        obtain ⟨-, h1, h2⟩ := hk
        rw [lbi_proj hc hv h1]; exact ih e h1 d h2
      | fvar _ _ => rw [lbi_leaf hc hv trivial]; rfl
      | sort _ => rw [lbi_leaf hc hv trivial]; rfl
      | const _ _ => rw [lbi_leaf hc hv trivial]; rfl
      | natLit _ => rw [lbi_leaf hc hv trivial]; rfl
      | strLit _ => rw [lbi_leaf hc hv trivial]; rfl
    · rw [lbi_cut hc]; rfl

/-! ## (2) `looseBVarBS` is `looseBVarInS` at the window 1 -/

theorem beq_window (i j : Nat) : (i == j) = (decide (i ≤ j) && decide (j < i + 1)) := by
  by_cases h : i = j
  · subst h; simp
  · have h1 : (i == j) = false := by simp [h]
    rw [h1]
    by_cases h2 : i ≤ j
    · have h3 : ¬ j < i + 1 := by omega
      simp [h3]
    · simp [h2]

/-- **(2)** For every handle and index: the single-index walk is the window walk of width 1. -/
theorem lbb_eq_lbi {st : Store} : ∀ (h i : Nat), looseBVarBS st h i = looseBVarInS st 1 h i := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro i
    rw [looseBVarBS, looseBVarInS]
    cases hc : lbrCut st h i
    · simp only [Bool.false_eq_true, ite_false]
      cases hv : st.viewE? h with
      | none => rfl
      | some v =>
        cases v with
        | bvar j => simp only [beq_window]
        | app f a =>
          dsimp only
          by_cases h1 : f < h
          · by_cases h2 : a < h
            · simp only [h1, h2, ite_true, ih f h1, ih a h2]
            · simp only [h1, h2, ite_true, ite_false]
          · simp only [h1, ite_false]
        | lam ty b =>
          dsimp only
          by_cases h1 : ty < h
          · by_cases h2 : b < h
            · simp only [h1, h2, ite_true, ih ty h1, ih b h2]
            · simp only [h1, h2, ite_true, ite_false]
          · simp only [h1, ite_false]
        | forallE ty b =>
          dsimp only
          by_cases h1 : ty < h
          · by_cases h2 : b < h
            · simp only [h1, h2, ite_true, ih ty h1, ih b h2]
            · simp only [h1, h2, ite_true, ite_false]
          · simp only [h1, ite_false]
        | letE ty vv b =>
          dsimp only
          by_cases h1 : ty < h
          · by_cases h2 : vv < h
            · by_cases h3 : b < h
              · simp only [h1, h2, h3, ite_true, ih ty h1, ih vv h2, ih b h3]
              · simp only [h1, h2, h3, ite_true, ite_false]
            · simp only [h1, h2, ite_true, ite_false]
          · simp only [h1, ite_false]
        | proj sn k e =>
          dsimp only
          by_cases h1 : e < h
          · simp only [h1, ite_true, ih e h1]
          · simp only [h1, ite_false]
        | fvar _ _ => rfl
        | sort _ => rfl
        | const _ _ => rfl
        | natLit _ => rfl
        | strLit _ => rfl
    · simp only [ite_true]

/-! ## (3) The app arm in the text's order -/

/-- The app arm with both children's answers: their disjunction, in either order. -/
theorem lbi_app_or {st : Store} {w h d f a : Nat} {bf ba : Bool} (hc : lbrCut st h d = false)
    (hv : st.viewE? h = some (.app f a)) (hf : f < h) (ha : a < h) (hbf : looseBVarInS st w f d = some bf)
    (hba : looseBVarInS st w a d = some ba) : looseBVarInS st w h d = some (ba || bf) := by
  rw [lbi_app hc hv hf ha, hbf, hba, orB_some, Bool.or_comm]

/-! ## The bridge to M3b's monadic readers -/

/-- `hasLooseBVarInH d w e` (M3b) run on a state whose store answers `b`: returns `b`, the state unchanged. -/
theorem hasLooseBVarInH_run {σ : RState} {d w e : Nat} {b : Bool}
    (h : (if w = 0 then some false else looseBVarInS σ.store w e d) = some b) :
    (hasLooseBVarInH d w e).run σ = .ok (b, σ) := by
  by_cases hw : w = 0
  · simp only [hw, ite_true, Option.some.injEq] at h
    subst h
    simp only [hasLooseBVarInH, hw, ite_true]
    rfl
  · simp only [hw, ite_false] at h
    simp only [hasLooseBVarInH, hw, ite_false, Red.readS, StateT.run, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, Except.pure, Except.bind]
    rw [h]
    rfl

end ConLecheX86.F2.Prove.F5.HLB
