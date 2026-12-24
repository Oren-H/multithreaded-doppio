module

public import ConLecheX86.M3k.MovedAsk
public import ConLecheX86.M3k.OpenLink

@[expose] public section

namespace ConLecheX86.Link.Moved

open ConLeche ConLeche.Expr ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Names

variable {st : Store}

/-! ## The first name of a type -/

/-- **The variable of number 0 stands below every other variable of its type.** -/
theorem first_below {l : List Handle} (hO : OpenedOK st l) {p q : Nat} {x x' T : Handle} {i : Nat} (hx : l[p]? = some x) (vx : st.viewE? x = some (.fvar i T)) (hi : i ≠ nameBase)
    (hx' : l[q]? = some x') (hx0' : x' ≠ 0) (vx' : st.viewE? x' = some (.fvar nameBase T)) : q < p := by
  obtain ⟨T1, h1⟩ := hO.entry q x' hx' hx0'
  rw [vx'] at h1
  simp only [Option.some.injEq, NodeE.fvar.injEq] at h1
  obtain ⟨h1, rfl⟩ := h1
  have h0 : nameCount st l q T = 0 := by omega
  rcases Nat.lt_trichotomy q p with h | h | h
  · exact h
  · subst h
    rw [hx] at hx'
    cases hx'
    rw [vx] at vx'
    cases vx'
    exact absurd rfl hi
  · have := nameCount_lt h hx (varTy_of_view vx)
    omega

/-! ## A term's variables are nodes -/

/-- **A variable of a node's term, with nothing open, is the term of a variable's node.** -/
theorem leaf_node (h : Handle) : ∀ {n : Expr}, (st.withCtx []).decodeE h = some n → ∀ l ∈ n.fvarLeaves,
    ∃ v i T, st.viewE? v = some (.fvar i T) ∧ l.1 = numIn [] v i ∧ (st.withCtx []).decodeE T = some l.2 := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro n hn l hl
    rw [decodeE.eq_def, show (st.withCtx []).viewE? h = st.viewE? h from rfl] at hn
    cases hv : st.viewE? h with
    | none => rw [hv] at hn; exact nomatch hn
    | some w =>
      rw [hv] at hn
      cases w with
      | bvar i => cases hn; simp [fvarLeaves] at hl
      | fvar idx ty =>
        dsimp only at hn
        split at hn
        case isFalse => exact nomatch hn
        rename_i ht
        obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hn
        rw [fvarLeaves] at hl
        rcases List.mem_cons.mp hl with rfl | hl
        · exact ⟨h, idx, ty, hv, rfl, he⟩
        · exact ih ty ht he l hl
      | sort u =>
        dsimp only at hn
        obtain ⟨u', -, rfl⟩ := Option.map_eq_some_iff.mp hn
        simp [fvarLeaves] at hl
      | const c us =>
        dsimp only at hn
        obtain ⟨a, b, -, -, rfl⟩ := opt2_eq_some.mp hn
        simp [fvarLeaves] at hl
      | app f a =>
        dsimp only at hn
        split at hn
        case isFalse => exact nomatch hn
        split at hn
        case isFalse => exact nomatch hn
        rename_i h1 h2
        obtain ⟨x, y, hx, hy, rfl⟩ := opt2_eq_some.mp hn
        rw [fvarLeaves] at hl
        rcases List.mem_append.mp hl with hl | hl
        · exact ih f h1 hx l hl
        · exact ih a h2 hy l hl
      | lam f a =>
        dsimp only at hn
        split at hn
        case isFalse => exact nomatch hn
        split at hn
        case isFalse => exact nomatch hn
        rename_i h1 h2
        obtain ⟨x, y, hx, hy, rfl⟩ := opt2_eq_some.mp hn
        rw [fvarLeaves] at hl
        rcases List.mem_append.mp hl with hl | hl
        · exact ih f h1 hx l hl
        · exact ih a h2 hy l hl
      | forallE f a =>
        dsimp only at hn
        split at hn
        case isFalse => exact nomatch hn
        split at hn
        case isFalse => exact nomatch hn
        rename_i h1 h2
        obtain ⟨x, y, hx, hy, rfl⟩ := opt2_eq_some.mp hn
        rw [fvarLeaves] at hl
        rcases List.mem_append.mp hl with hl | hl
        · exact ih f h1 hx l hl
        · exact ih a h2 hy l hl
      | letE t v b =>
        dsimp only at hn
        split at hn
        case isFalse => exact nomatch hn
        split at hn
        case isFalse => exact nomatch hn
        split at hn
        case isFalse => exact nomatch hn
        rename_i h1 h2 h3
        cases h4 : (st.withCtx []).decodeE t with
        | none => rw [h4] at hn; exact nomatch hn
        | some x =>
        cases h5 : (st.withCtx []).decodeE v with
        | none => rw [h4, h5] at hn; exact nomatch hn
        | some y =>
        cases h6 : (st.withCtx []).decodeE b with
        | none => rw [h4, h5, h6] at hn; exact nomatch hn
        | some z =>
        rw [h4, h5, h6] at hn
        cases hn
        rw [fvarLeaves] at hl
        rcases List.mem_append.mp hl with hl | hl
        · rcases List.mem_append.mp hl with hl | hl
          · exact ih t h1 h4 l hl
          · exact ih v h2 h5 l hl
        · exact ih b h3 h6 l hl
      | natLit v => cases hn; simp [fvarLeaves] at hl
      | strLit x =>
        dsimp only at hn
        split at hn <;> obtain ⟨u', -, rfl⟩ := Option.map_eq_some_iff.mp hn <;> simp [fvarLeaves] at hl
      | proj sn i e =>
        dsimp only at hn
        split at hn
        case isFalse => exact nomatch hn
        rename_i h1
        obtain ⟨x, y, -, hy, rfl⟩ := opt2_eq_some.mp hn
        rw [fvarLeaves] at hl
        exact ih e h1 hy l hl

/-! ## The first variable set open -/

/-- **What the walk over a question's terms says**: every variable is a named one with a closed type, and none is `x'`. -/
structure Beside (st : Store) (x' h : Handle) : Prop where
  leaf : ∀ n, (st.withCtx []).decodeE h = some n → ∀ l ∈ n.fvarLeaves, l.2.hasFvar = false ∧ ∃ v, 0 < v ∧ v ≠ x' ∧ l.1 = 2 ^ 29 + 2 * v

section Set

variable {G O : List Handle} {p q : Nat} {x x' T : Handle}

/-- A place below the open ones is among them, empty or with the name given there. -/
theorem getD_of_ctx (hG : CtxOK (st.withCtx G) O) (hq : O[q]? = some x') : G[q]?.getD 0 = 0 ∨ G[q]? = some x' := by
  cases h : G[q]? with
  | none => left; rfl
  | some v =>
    by_cases h0 : v = 0
    · left; rw [h0]; rfl
    · right
      have h1 := (hG.entry q v h h0).2
      rw [hq] at h1
      exact h1.symm ▸ rfl

/-- **`x'` can be set open at its place.** -/
theorem ctxOK_set (hG : CtxOK (st.withCtx G) O) (hq : O[q]? = some x') (h16 : q < 65536) : CtxOK (st.withCtx (G.set q x')) O where
  entry := fun j v hj hv => by
    have hj' : (G.set q x')[j]? = some v := hj
    rw [List.getElem?_set] at hj'
    split at hj'
    · rename_i e
      subst e
      split at hj'
      · cases hj'; exact ⟨h16, hq⟩
      · exact nomatch hj'
    · exact hG.entry j v hj' hv
  len := by
    show (G.set q x').length ≤ 2 ^ 29
    rw [List.length_set]; exact hG.len

/-- A node that is not `x'` stands where it stood. -/
theorem idxOf_set (hG : CtxOK (st.withCtx G) O) (hq : O[q]? = some x') {v : Handle} (h0 : 0 < v) (hv : v ≠ x') : (G.set q x').idxOf? v = G.idxOf? v := by
  have hget : ∀ j : Nat, (G.set q x')[j]? = some v ↔ G[j]? = some v := by
    intro j
    rw [List.getElem?_set]
    by_cases e : q = j
    · subst e
      rw [ite_eq_left rfl]
      constructor
      · intro h
        split at h
        · cases h; exact absurd rfl hv
        · exact nomatch h
      · intro h
        rcases getD_of_ctx hG hq with h1 | h1
        · rw [h, Option.getD_some] at h1; exact absurd h1 (Nat.ne_of_gt h0)
        · rw [h] at h1; cases h1; exact absurd rfl hv
    · rw [ite_eq_right e]
  cases h1 : G.idxOf? v with
  | none =>
    rw [List.idxOf?_eq_none_iff] at h1 ⊢
    intro hm
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
    exact h1 (List.mem_iff_getElem?.mpr ⟨j, (hget j).mp hj⟩)
  | some k =>
    rw [List.idxOf?_eq_some_iff] at h1 ⊢
    obtain ⟨hlt, hk, hlow⟩ := h1
    have hk' : G[k]? = some v := by rw [List.getElem?_eq_getElem hlt]; exact congrArg some (by simpa using hk)
    have hlt' : k < (G.set q x').length := by rw [List.length_set]; exact hlt
    refine ⟨hlt', ?_, fun j hj => ?_⟩
    · have := (hget k).mpr hk'
      rw [List.getElem?_eq_getElem hlt'] at this
      simpa using Option.some.inj this
    · have hjl : j < G.length := Nat.lt_trans hj hlt
      have h2 := hlow j hj
      intro h3
      have h4 : (G.set q x')[j]? = some v := by
        rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hjl)]; exact congrArg some (by simpa using h3)
      have h5 := (hget j).mp h4
      rw [List.getElem?_eq_getElem hjl] at h5
      exact h2 (by simpa using Option.some.inj h5)

/-- **No term changes that has neither `x'` nor a variable without a name.** -/
theorem decode_set (hwf : st.WF) (hG : CtxOK (st.withCtx G) O) (hq : O[q]? = some x') {h : Handle} (hb : Beside st x' h) :
    (st.withCtx (G.set q x')).decodeE h = (st.withCtx G).decodeE h := by
  rw [decodeE_ren hwf, decodeE_ren hwf G]
  cases hn : (st.withCtx []).decodeE h with
  | none => rw [Option.map_none, Option.map_none]
  | some n =>
    rw [Option.map_some, Option.map_some, Option.some.injEq]
    refine ren_congr fun l hl => ?_
    obtain ⟨-, v, h0, hv, hl1⟩ := hb.leaf n hn l hl
    have e : l.1 = numIn [] v (2 ^ 29) := by rw [hl1]; simp only [numIn, Nat.lt_irrefl, ite_false, List.idxOf?_nil, List.length_nil, Nat.zero_add]
    rw [e, phi_numIn _ h0, phi_numIn _ h0]
    simp only [numIn, Nat.lt_irrefl, ite_false, idxOf_set hG hq h0 hv, List.length_set]

/-- **`x'` is the variable of the place `q`**, where its type has no variable. -/
theorem decode_first (hwf : st.WF) (hO : OpenedOK st O) (hG : CtxOK (st.withCtx G) O) (hq : O[q]? = some x') (hql : q < G.length) (h0 : x' ≠ 0)
    (vx' : st.viewE? x' = some (.fvar nameBase T)) {Ty : Expr} (hT : (st.withCtx G).decodeE T = some Ty) (hc : Ty.hasFvar = false) :
    (st.withCtx (G.set q x')).decodeE x' = some (.fvar q Ty) := by
  obtain ⟨T1, h1⟩ := hO.entry q x' hq h0
  rw [vx'] at h1
  simp only [Option.some.injEq, NodeE.fvar.injEq] at h1
  obtain ⟨h1, rfl⟩ := h1
  have h2 : nameCount st O q T = 0 := by omega
  have hTx : T < x' := by
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (decodeE_isSome_of_view hwf vx')
    rw [decodeE.eq_def, vx'] at hn
    dsimp only at hn
    split at hn
    · assumption
    · exact nomatch hn
  have hid : (G.set q x').idxOf? x' = some q := by
    rw [List.idxOf?_eq_some_iff]
    refine ⟨by rw [List.length_set]; exact hql, by simp, fun j hj he => ?_⟩
    have hjl : j < G.length := Nat.lt_trans hj hql
    have h3 : G[j]? = some x' := by
      rw [List.getElem?_eq_getElem hjl]
      rw [List.getElem_set_ne (by omega)] at he
      exact congrArg some (by simpa using he)
    have h4 := nameCount_lt hj (hG.entry j x' h3 h0).2 (varTy_of_view vx')
    omega
  rw [decodeE.eq_def, show (st.withCtx (G.set q x')).viewE? x' = st.viewE? x' from rfl, vx']
  dsimp only
  rw [dite_eq_left hTx, decode_closed hwf hT hc, Option.map_some]
  simp only [withCtx_ctx, numIn, nameBase, show ¬ (2 : Nat) ^ 30 < 2 ^ 29 by decide, ite_false, hid]

/-- **A variable of a question's term**: it is not at `x'`'s place, its type has no variable, and at `x`'s place it has `x`'s type. -/
theorem leaf_beside (hwf : st.WF) (hG : CtxOK (st.withCtx G) O) (hq : O[q]? = some x') (h16 : q < 65536) {h : Handle} (hb : Beside st x' h) {E : Expr}
    (hd : (st.withCtx G).decodeE h = some E) {i : Nat} (hx : G.idxOf? x = some p) (vx : st.viewE? x = some (.fvar i T)) {Ty : Expr} (hT : (st.withCtx G).decodeE T = some Ty) :
    ∀ l ∈ E.fvarLeaves, l.2.hasFvar = false ∧ l.1 ≠ q ∧ (l.1 = p → l.2 = Ty) := by
  obtain ⟨n, hn, rfl⟩ := decodeE_names hwf hd
  intro l hl
  rw [fvarLeaves_ren] at hl
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
  obtain ⟨hc, v, h0, hv, hm1⟩ := hb.leaf n hn m hm
  obtain ⟨w, j, U, vw, hw1, hU⟩ := leaf_node h hn m hm
  have hwv : w = v := by
    rw [hm1] at hw1
    by_cases hj : j < 2 ^ 29
    · rw [numIn_nil hj] at hw1; omega
    · have e : numIn [] w j = 2 ^ 29 + 2 * w := by simp only [numIn, hj, ite_false, List.idxOf?_nil, List.length_nil, Nat.zero_add]
      rw [e] at hw1; exact (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.add_left_cancel hw1)).symm
  subst hwv
  have e : m.1 = numIn [] w (2 ^ 29) := by rw [hm1]; simp only [numIn, Nat.lt_irrefl, ite_false, List.idxOf?_nil, List.length_nil, Nat.zero_add]
  have e1 : (renLeaf (phi G) m).1 = numIn G w (2 ^ 29) := by show phi G m.1 = _; rw [e, phi_numIn _ h0]
  refine ⟨by show (ren (phi G) m.2).hasFvar = false; rw [hasFvar_ren]; exact hc, ?_, fun hp => ?_⟩
  · rw [e1]
    intro hq1
    rcases numIn_named G w (i := 2 ^ 29) (Nat.lt_irrefl _) with ⟨k, -, h2, h3, h4, -⟩ | h2
    · rw [h2] at hq1
      subst hq1
      rcases getD_of_ctx hG hq with h5 | h5
      · rw [h4] at h5; exact absurd h5 (Nat.ne_of_gt h0)
      · rw [h5, Option.getD_some] at h4; exact hv h4.symm
    · rw [h2] at hq1; omega
  · rw [e1] at hp
    have hxl := (List.idxOf?_eq_some_iff.mp hx).1
    have hwx : w = x := by
      rcases numIn_named G w (i := 2 ^ 29) (Nat.lt_irrefl _) with ⟨k, -, h2, h3, h4, -⟩ | h2
      · rw [h2] at hp
        subst hp
        obtain ⟨hlt, h5, -⟩ := List.idxOf?_eq_some_iff.mp hx
        rw [List.getElem?_eq_getElem hlt, Option.getD_some] at h4
        rw [← h4]; simpa using h5
      · have := hG.len
        have h6 : G.length ≤ 2 ^ 29 := this
        rw [h2] at hp; omega
    subst hwx
    rw [vx] at vw
    cases vw
    rw [decodeE_ren hwf, hU] at hT
    exact Option.some.inj hT

/-- **THE QUESTION ABOUT `x'` IS THE QUESTION ABOUT `x`**: with `x` taken out of both sides and the variable of the place `q` put in, con-leche's comparison has the same answer. -/
theorem moved_question {env : ConLeche.Env} {eager : Bool} (henv : EnvWF env) (hwf : st.WF) (hG : CtxOK (st.withCtx G) O) (hq : O[q]? = some x') (h16 : q < 65536) {a b : Handle}
    (ha : Beside st x' a) (hb : Beside st x' b) {Ea Eb Ty : Expr} (da : (st.withCtx G).decodeE a = some Ea) (db : (st.withCtx G).decodeE b = some Eb) {i d : Nat}
    (hx : G.idxOf? x = some p) (vx : st.viewE? x = some (.fvar i T)) (hT : (st.withCtx G).decodeE T = some Ty) (hc : Ty.hasFvar = false) (hqp : q < p) (hpd : p < d)
    (wa : WScoped d Ea) (wb : WScoped d Eb) (la : Ea.looseBVarsBounded 0 = true) (lb : Eb.looseBVarsBounded 0 = true) :
    WScoped d ((Ea.abstract1 p).instantiate1 (.fvar q Ty)) ∧ WScoped d ((Eb.abstract1 p).instantiate1 (.fvar q Ty)) ∧
      isDefEqCore .verified eager env d ((Ea.abstract1 p).instantiate1 (.fvar q Ty)) ((Eb.abstract1 p).instantiate1 (.fvar q Ty)) = isDefEqCore .verified eager env d Ea Eb := by
  have hA := leaf_beside hwf hG hq h16 ha da hx vx hT
  have hB := leaf_beside hwf hG hq h16 hb db hx vx hT
  have cl : ∀ k, WScoped k Ty := fun k => WScoped.of_not_hasFvar hc
  have asideOf : ∀ {E : Expr}, (∀ l ∈ E.fvarLeaves, l.2.hasFvar = false ∧ l.1 ≠ q ∧ (l.1 = p → l.2 = Ty)) → Aside q (E.abstract1 p) := fun h l hl =>
    have h1 := h l (Expr.fvarLeaves_abstract1_sub _ _ hl)
    ⟨h1.1, h1.2.1⟩
  have hqd : q < d := Nat.lt_trans hqp hpd
  have mA := Moves.of_aside 0 (fun l hl => (hA l hl).2.2) (asideOf hA) (cl p) (cl q) (Nat.ne_of_lt hqp)
  have mB := Moves.of_aside 0 (fun l hl => (hB l hl).2.2) (asideOf hB) (cl p) (cl q) (Nat.ne_of_lt hqp)
  refine ⟨?_, ?_, aside_defeq henv wa wb la lb (fun l hl => (hA l hl).2.2) (fun l hl => (hB l hl).2.2) (asideOf hA) (asideOf hB) (cl p) hqd (cl q) (Nat.ne_of_lt hqp)⟩
  · rw [← ren_move 0 mA la]; exact wscoped_move mA wa hqd (cl q)
  · rw [← ren_move 0 mB lb]; exact wscoped_move mB wb hqd (cl q)

end Set

end ConLecheX86.Link.Moved
