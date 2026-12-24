-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M3k.AskSlot

public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Link.Kept

/-- **A kept answer about a recursor is right.** -/
@[expose] def RkSlotOK (P : Env) (st : Store) : RkSlot → Prop
  | .rule r c b nf na => ∃ G K us cn cv mI rP isK rules rl cvj nP nF T, (st.withCtx G).decodeE r = some (.const K us) ∧ (st.withCtx G).decodeN c = some cn ∧
      P.find? K = some (.recInfo cv mI rP isK rules) ∧ us.length = cv.levelParams.length ∧ (Expr.peelPis (mI + 1) cv.type).isSome = true ∧
      rules.find? (fun r' => r'.ctor == cn) = some rl ∧ P.find? cn = some (.ctorInfo cvj nP nF T) ∧ nf = rl.nfields ∧ na = nP + rl.nfields ∧
      iotaNoCert P.find? isK T (recFireLevelCount rl cvj.levelParams) = true ∧
      (st.withCtx G).decodeE b = some ((rl.rhs.lamBody (rP + rl.nfields)).instantiateLevelParams cv.levelParams us)
  | .short r => ∃ G K us cv mI rP rules, (st.withCtx G).decodeE r = some (.const K us) ∧ P.find? K = some (.recInfo cv mI rP false rules) ∧
      us.length = cv.levelParams.length ∧ (Expr.peelPis (mI + 1) cv.type).isSome = true ∧ 2 ≤ rules.length ∧ rulesNeverZero P.find? rules = true

/-! ## What keeps it -/

/-- A store in which every term and every name still stands keeps it. -/
theorem RkSlotOK.of_dec {P : Env} {st st' : Store} (hd : ∀ G h E, (st.withCtx G).decodeE h = some E → (st'.withCtx G).decodeE h = some E)
    (hn : ∀ G h N, (st.withCtx G).decodeN h = some N → (st'.withCtx G).decodeN h = some N) {a : RkSlot} (h : RkSlotOK P st a) : RkSlotOK P st' a := by
  cases a with
  | rule r c b nf na =>
    obtain ⟨G, K, us, cn, cv, mI, rP, isK, rules, rl, cvj, nP, nF, T, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
    exact ⟨G, K, us, cn, cv, mI, rP, isK, rules, rl, cvj, nP, nF, T, hd G _ _ h1, hn G _ _ h2, h3, h4, h5, h6, h7, h8, h9, h10, hd G _ _ h11⟩
  | short r =>
    obtain ⟨G, K, us, cv, mI, rP, rules, h1, h2⟩ := h
    exact ⟨G, K, us, cv, mI, rP, rules, hd G _ _ h1, h2⟩

/-- A larger store keeps it. -/
theorem RkSlotOK.ext {P : Env} {st st' : Store} (hx : Store.Ext st st') {a : RkSlot} (h : RkSlotOK P st a) : RkSlotOK P st' a :=
  h.of_dec (fun G _ _ => decodeE_ext (hx.withCtx G)) fun G _ _ => decodeN_ext (hx.withCtx G)

/-- It does not read which variables are open. -/
theorem RkSlotOK.withCtx {P : Env} {st : Store} {a : RkSlot} (h : RkSlotOK P st a) (G : List Handle) : RkSlotOK P (st.withCtx G) a := by
  cases a <;> exact h

theorem ctorFamily_kept {P P' : Env} (hP : EnvExtT P P') {T : Name} {x : ConstantVal × IndCaps} (h : ctorFamily P.find? T = some x) :
    ctorFamily P'.find? T = some x := by
  unfold ctorFamily at h ⊢
  cases hf : P.find? T with
  | none => rw [hf] at h; exact nomatch h
  | some ci => rw [hf] at h; rw [hP.find T ci hf]; exact h

/-- 'No certificate is needed' stays so in a later environment. -/
theorem iotaNoCert_kept {P P' : Env} (hP : EnvExtT P P') {isK : Bool} {T : Name} {n : Nat} (h : iotaNoCert P.find? isK T n = true) :
    iotaNoCert P'.find? isK T n = true := by
  unfold iotaNoCert at h ⊢
  cases isK with
  | true => rfl
  | false =>
    cases hf : ctorFamily P.find? T with
    | none => rw [hf] at h; exact nomatch h
    | some x => rw [hf] at h; rw [ctorFamily_kept hP hf]; exact h

/-- 'The family is never a proposition' stays so in a later environment. -/
theorem rulesNeverZero_kept {P P' : Env} (hP : EnvExtT P P') : ∀ {rules : List RecRule}, rulesNeverZero P.find? rules = true → rulesNeverZero P'.find? rules = true
  | [], h => nomatch h
  | rl :: rs, h => by
    unfold rulesNeverZero at h ⊢
    dsimp only at h ⊢
    cases hf : P.find? rl.ctor with
    | none => rw [hf] at h; exact nomatch h
    | some ci =>
      rw [hf] at h
      rw [hP.find _ ci hf]
      cases ci with
      | ctorInfo cv np nf T =>
        dsimp only at h ⊢
        cases hg : ctorFamily P.find? T with
        | none => rw [hg] at h; exact nomatch h
        | some x => rw [hg] at h; rw [ctorFamily_kept hP hg]; exact h
      | _ => exact nomatch h

/-- **A later environment keeps it.** -/
theorem RkSlotOK.kept {P P' : Env} (hP : EnvExtT P P') {st : Store} {a : RkSlot} (h : RkSlotOK P st a) : RkSlotOK P' st a := by
  cases a with
  | rule r c b nf na =>
    obtain ⟨G, K, us, cn, cv, mI, rP, isK, rules, rl, cvj, nP, nF, T, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
    exact ⟨G, K, us, cn, cv, mI, rP, isK, rules, rl, cvj, nP, nF, T, h1, h2, hP.find _ _ h3, h4, h5, h6, hP.find _ _ h7, h8, h9, iotaNoCert_kept hP h10, h11⟩
  | short r =>
    obtain ⟨G, K, us, cv, mI, rP, rules, h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨G, K, us, cv, mI, rP, rules, h1, hP.find _ _ h2, h3, h4, h5, rulesNeverZero_kept hP h6⟩

end ConLecheX86.Link
