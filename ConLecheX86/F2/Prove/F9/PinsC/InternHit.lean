import ConLecheX86.Prove.F9.PinsC.InternHit
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Roots.InternHit2

namespace ConLecheX86.F2.Prove.F9.PinsC

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.NatPins ConLecheX86.Link
  ConLecheX86.Link.NatPins

section Hits

variable {st : Store}

/-- **The name intern hits**: a name some handle decodes to is interned to that handle, the store unchanged. -/
theorem internNameT_hit (hwf : st.WF) : ∀ (N : Name) {h : Handle}, st.decodeN h = some N →
    ConLecheX86.Model.NatPins.internNameTF2 N st = some (h, st)
  | .anonymous, h, hd => by
    have hv : st.viewN? h = some .anonymous := decodeN_inv hd
    simp only [ConLecheX86.Model.NatPins.internNameTF2]
    exact intern_hitN hwf (node?_of_viewN hv)
  | .str p x, h, hd => by
    obtain ⟨ph, xh, hv, -, -, hp, hx⟩ := decodeN_inv hd
    have hs : st.internS2 x = some (xh, st) := intern_hitN hwf (node?_of_viewS hx)
    simp only [ConLecheX86.Model.NatPins.internNameTF2, internNameT_hit hwf p hp, hs]
    exact intern_hitN hwf (node?_of_viewN hv)
  | .num p k, h, hd => by
    obtain ⟨ph, hv, -, hp⟩ := decodeN_inv hd
    simp only [ConLecheX86.Model.NatPins.internNameTF2, internNameT_hit hwf p hp]
    exact intern_hitN hwf (node?_of_viewN hv)

/-- **The level intern hits.** -/
theorem internLevelT_hit (hwf : st.WF) : ∀ (u : Level) {h : Handle}, st.decodeL h = some u →
    ConLecheX86.Model.NatPins.internLevelTF2 u st = some (h, st)
  | .zero, h, hd => by
    have hv : st.viewL? h = some .zero := decodeL_inv hd
    simp only [ConLecheX86.Model.NatPins.internLevelTF2]
    exact intern_hitN hwf (node?_of_viewL hv)
  | .succ u, h, hd => by
    obtain ⟨a, hv, -, ha⟩ := decodeL_inv hd
    simp only [ConLecheX86.Model.NatPins.internLevelTF2, internLevelT_hit hwf u ha]
    exact intern_hitN hwf (node?_of_viewL hv)
  | .max u v, h, hd => by
    obtain ⟨a, b, hv, -, -, ha, hb⟩ := decodeL_inv hd
    simp only [ConLecheX86.Model.NatPins.internLevelTF2, internLevelT_hit hwf u ha, internLevelT_hit hwf v hb]
    exact intern_hitN hwf (node?_of_viewL hv)
  | .imax u v, h, hd => by
    obtain ⟨a, b, hv, -, -, ha, hb⟩ := decodeL_inv hd
    simp only [ConLecheX86.Model.NatPins.internLevelTF2, internLevelT_hit hwf u ha, internLevelT_hit hwf v hb]
    exact intern_hitN hwf (node?_of_viewL hv)
  | .param n, h, hd => by
    obtain ⟨nh, hv, -, hn⟩ := decodeL_inv hd
    simp only [ConLecheX86.Model.NatPins.internLevelTF2, internNameT_hit hwf n hn]
    exact intern_hitN hwf (node?_of_viewL hv)

/-- **The levels intern hits** (a list of level handles that decodes, `decodeLList`). -/
theorem internLevelsT_hit (hwf : st.WF) : ∀ (hs : List Handle) {us : List Level},
    st.decodeLList hs = some us → ConLecheX86.Model.NatPins.internLevelsTF2 us st = some (hs, st)
  | [], us, hd => by
    simp only [decodeLList, Option.some.injEq] at hd
    subst hd
    rfl
  | h :: hs, us, hd => by
    simp only [decodeLList] at hd
    cases h₁ : st.decodeL h with
    | none => rw [h₁] at hd; simp [opt2] at hd
    | some u =>
      cases h₂ : st.decodeLList hs with
      | none => rw [h₁, h₂] at hd; simp [opt2] at hd
      | some us' =>
        rw [h₁, h₂] at hd
        simp only [opt2, Option.some.injEq] at hd
        subst hd
        simp only [ConLecheX86.Model.NatPins.internLevelsTF2, internLevelT_hit hwf u h₁, internLevelsT_hit hwf hs h₂]

/-- **The level-list intern hits.** -/
theorem internLsT_hit (hwf : st.WF) {us : List Level} {h : Handle} (hd : st.decodeLs h = some us) :
    ConLecheX86.Model.NatPins.internLsTF2 us st = some (h, st) := by
  obtain ⟨hs, hv, -, hl⟩ := decodeLs_inv hd
  simp only [ConLecheX86.Model.NatPins.internLsTF2, internLevelsT_hit hwf hs hl]
  exact intern_hitN hwf (node?_of_viewLs hv)

/-- **A variable that decodes is found**, in every open context. -/
theorem mkVarAs_hit2 {i : Nat} {ty h : Handle} {et : Expr} (hwf : st.WF) (ht : st.decodeE ty = some et)
    (hd : st.decodeE h = some (.fvar i et)) : ConLecheX86.Model.NatPins.mkVarAsF2 st i ty = some (h, st) := by
  obtain ⟨j, a, hij, hv, -, ha⟩ := decodeE_fvar_inv hd
  cases decodeE_inj hwf ha ht
  have hself : ConLecheX86.Model.NatPins.isVarAs st i ty h = true := by
    unfold ConLecheX86.Model.NatPins.isVarAs; rw [hv]; simp only [beq_self_eq_true, Bool.true_and, beq_iff_eq]; exact hij.symm
  have hpos := viewE_pos hwf hv
  have hmake : j < 2 ^ 29 → st.mkFVar2 j ty = some (h, st) := by
    intro hj
    rw [mkFVar2_eq hj]
    have hx : st.index[Node.e (.fvar j ty)]? = some h := (hwf.index _ h).2 (node?_of_viewE hv)
    show st.intern2 (.e (.fvar j ty)) = _
    unfold Store.intern2; rw [hx]
  have same : ∀ {h'}, ConLecheX86.Model.NatPins.isVarAs st i ty h' = true → (some (h', st) : Option (Handle × Store)) = some (h, st) := by
    intro h' h1
    rw [decodeE_inj hwf (ConLecheX86.Link.NatPins.isVarAs_dec hwf ht h1) hd]
  unfold ConLecheX86.Model.NatPins.mkVarAsF2
  by_cases hj : j < 2 ^ 29
  · by_cases h0 : st.ctx[j]?.getD 0 = 0
    · have e : i = j := by rw [hij]; simp only [Store.numIn, hj, h0, if_true]
      subst e
      rw [if_pos ⟨hj, h0⟩]
      exact hmake hj
    · have e : i = 2 ^ 29 + (st.ctx.length + (2 * j + 1)) := by rw [hij]; simp only [Store.numIn, hj, h0, if_true, if_false]
      rw [if_neg (by omega)]
      split
      · next h1 => exact same h1
      · split
        · next h1 => exact same h1
        · have e2 : (i - 2 ^ 29 - st.ctx.length) / 2 = j := by omega
          rw [e2, if_pos ⟨hj, (Store.numIn_plain hj).trans hij.symm⟩]
          exact hmake hj
  · cases hp : st.ctx.idxOf? h with
    | some p =>
      have e : i = p := by rw [hij]; simp only [Store.numIn, hj, if_false, hp]
      subst e
      have hc : st.ctx[i]?.getD 0 = h := by
        rw [List.idxOf?_eq_some_iff] at hp
        obtain ⟨hlt, hx, -⟩ := hp
        simp only [List.getElem?_eq_getElem hlt, Option.getD_some]
        simpa using hx
      rw [hc, if_neg (fun hx => Nat.ne_of_gt hpos hx.2), if_pos hself]
    | none =>
      have e : i = 2 ^ 29 + (st.ctx.length + 2 * h) := by rw [hij]; simp only [Store.numIn, hj, if_false, hp]
      rw [if_neg (by omega)]
      split
      · next h1 => exact same h1
      · have e2 : (i - 2 ^ 29 - st.ctx.length) / 2 = h := by show @Eq Nat _ _; omega
        rw [e2, if_pos hself]

/-- **The memoised term intern hits**: with a sound memo, a term some handle `h` decodes to is interned to `h`,
the store unchanged; the memo that comes back is sound. -/
theorem internExprGo_hit (hwf : st.WF) : ∀ (T : Expr) {m : EMemo} {h : Handle}, EMemoOK st m →
    st.decodeE h = some T → ∃ m', ConLecheX86.Model.NatPins.internExprGoF2 T st m = some (h, st, m') ∧ EMemoOK st m'
  | .bvar i, m, h, hm, hd => by
    have hv := decodeE_bvar_inv hd
    have hk : st.mkBVar2 i = some (h, st) := intern_hitN hwf (node?_of_viewE hv)
    exact ⟨m, by simp only [ConLecheX86.Model.NatPins.internExprGoF2, hk], hm⟩
  | .fvar idx ty, m, h, hm, hd => by
    obtain ⟨_, tyh, -, hv, -, ht⟩ := decodeE_fvar_inv hd
    obtain ⟨m₁, h₁, hm₁⟩ := internExprGo_hit hwf ty hm ht
    have hk : ConLecheX86.Model.NatPins.mkVarAsF2 st idx tyh = some (h, st) := mkVarAs_hit2 hwf ht hd
    exact ⟨m₁, by simp only [ConLecheX86.Model.NatPins.internExprGoF2, h₁, hk], hm₁⟩
  | .sort u, m, h, hm, hd => by
    obtain ⟨uh, hv, -, hu⟩ := decodeE_sort_inv hd
    have hk : st.mkSort2 uh = some (h, st) := intern_hitN hwf (node?_of_viewE hv)
    exact ⟨m, by simp only [ConLecheX86.Model.NatPins.internExprGoF2, internLevelT_hit hwf u hu, hk], hm⟩
  | .const n us, m, h, hm, hd => by
    obtain ⟨nh, ush, hv, -, -, hn, hus⟩ := decodeE_const_inv hd
    have hk : st.mkConst2 nh ush = some (h, st) := intern_hitN hwf (node?_of_viewE hv)
    exact ⟨m, by simp only [ConLecheX86.Model.NatPins.internExprGoF2, internNameT_hit hwf n hn, internLsT_hit hwf hus, hk], hm⟩
  | .lit (.natVal v), m, h, hm, hd => by
    have hv := decodeE_natLit_inv hd
    have hk : st.mkNatLit2 v = some (h, st) := intern_hitN hwf (node?_of_viewE hv)
    exact ⟨m, by simp only [ConLecheX86.Model.NatPins.internExprGoF2, hk], hm⟩
  | .lit (.strVal x), m, h, hm, hd => by
    obtain ⟨sh, hv, -, hs⟩ := decodeE_strLit_inv hd
    have hs' : st.internS2 x = some (sh, st) := intern_hitN hwf (node?_of_viewS hs)
    have hk : st.mkStrLit2 sh = some (h, st) := intern_hitN hwf (node?_of_viewE hv)
    exact ⟨m, by simp only [ConLecheX86.Model.NatPins.internExprGoF2, hs', hk], hm⟩
  | .lit (.byteArrayVal x), m, h, hm, hd => by
    obtain ⟨w, hv, hm', -, hs⟩ := decodeE_byteLit_inv hd
    obtain ⟨sh, rfl⟩ : ∃ sh, w = sh + byteMark := ⟨w - byteMark, (Nat.sub_add_cancel hm').symm⟩
    rw [litKid_add] at hs
    have hs' : st.internB2 x = some (sh, st) := intern_hitN hwf (node?_of_viewB hwf hs)
    have hk : st.mkByteLit2 sh = some (h, st) := intern_hitN hwf (node?_of_viewE hv)
    exact ⟨m, by simp only [ConLecheX86.Model.NatPins.internExprGoF2, hs', hk], hm⟩
  | .app f a, m, h, hm, hd => by
    cases hmh : m[Expr.app f a]? with
    | some h' =>
      have e' : h' = h := decodeE_inj hwf (hm _ _ hmh) hd
      subst e'
      exact ⟨m, by simp only [ConLecheX86.Model.NatPins.internExprGoF2, hmh], hm⟩
    | none =>
      obtain ⟨fh, ah, hv, -, -, hf, ha⟩ := decodeE_app_inv hd
      obtain ⟨m₁, h₁, hm₁⟩ := internExprGo_hit hwf f hm hf
      obtain ⟨m₂, h₂, hm₂⟩ := internExprGo_hit hwf a hm₁ ha
      have hk : st.mkApp2 fh ah = some (h, st) := intern_hitN hwf (node?_of_viewE hv)
      exact ⟨m₂.insert (Expr.app f a) h, by simp only [ConLecheX86.Model.NatPins.internExprGoF2, hmh, h₁, h₂, hk], hm₂.insert hd⟩
  | .lam ty b, m, h, hm, hd => by
    cases hmh : m[Expr.lam ty b]? with
    | some h' =>
      have e' : h' = h := decodeE_inj hwf (hm _ _ hmh) hd
      subst e'
      exact ⟨m, by simp only [ConLecheX86.Model.NatPins.internExprGoF2, hmh], hm⟩
    | none =>
      obtain ⟨th, bh, hv, -, -, ht, hb⟩ := decodeE_lam_inv hd
      obtain ⟨m₁, h₁, hm₁⟩ := internExprGo_hit hwf ty hm ht
      obtain ⟨m₂, h₂, hm₂⟩ := internExprGo_hit hwf b hm₁ hb
      have hk : st.mkLam2 th bh = some (h, st) := intern_hitN hwf (node?_of_viewE hv)
      exact ⟨m₂.insert (Expr.lam ty b) h, by simp only [ConLecheX86.Model.NatPins.internExprGoF2, hmh, h₁, h₂, hk], hm₂.insert hd⟩
  | .forallE ty b, m, h, hm, hd => by
    cases hmh : m[Expr.forallE ty b]? with
    | some h' =>
      have e' : h' = h := decodeE_inj hwf (hm _ _ hmh) hd
      subst e'
      exact ⟨m, by simp only [ConLecheX86.Model.NatPins.internExprGoF2, hmh], hm⟩
    | none =>
      obtain ⟨th, bh, hv, -, -, ht, hb⟩ := decodeE_forallE_inv hd
      obtain ⟨m₁, h₁, hm₁⟩ := internExprGo_hit hwf ty hm ht
      obtain ⟨m₂, h₂, hm₂⟩ := internExprGo_hit hwf b hm₁ hb
      have hk : st.mkForallE2 th bh = some (h, st) := intern_hitN hwf (node?_of_viewE hv)
      exact ⟨m₂.insert (Expr.forallE ty b) h, by simp only [ConLecheX86.Model.NatPins.internExprGoF2, hmh, h₁, h₂, hk],
        hm₂.insert hd⟩
  | .letE ty v b, m, h, hm, hd => by
    cases hmh : m[Expr.letE ty v b]? with
    | some h' =>
      have e' : h' = h := decodeE_inj hwf (hm _ _ hmh) hd
      subst e'
      exact ⟨m, by simp only [ConLecheX86.Model.NatPins.internExprGoF2, hmh], hm⟩
    | none =>
      obtain ⟨th, vh, bh, hv, -, -, -, ht, hvv, hb⟩ := decodeE_letE_inv hd
      obtain ⟨m₁, h₁, hm₁⟩ := internExprGo_hit hwf ty hm ht
      obtain ⟨m₂, h₂, hm₂⟩ := internExprGo_hit hwf v hm₁ hvv
      obtain ⟨m₃, h₃, hm₃⟩ := internExprGo_hit hwf b hm₂ hb
      have hk : st.mkLetE2 th vh bh = some (h, st) := intern_hitN hwf (node?_of_viewE hv)
      exact ⟨m₃.insert (Expr.letE ty v b) h, by simp only [ConLecheX86.Model.NatPins.internExprGoF2, hmh, h₁, h₂, h₃, hk],
        hm₃.insert hd⟩
  | .proj sn i x, m, h, hm, hd => by
    cases hmh : m[Expr.proj sn i x]? with
    | some h' =>
      have e' : h' = h := decodeE_inj hwf (hm _ _ hmh) hd
      subst e'
      exact ⟨m, by simp only [ConLecheX86.Model.NatPins.internExprGoF2, hmh], hm⟩
    | none =>
      obtain ⟨snh, xh, hv, -, -, hsn, hx⟩ := decodeE_proj_inv hd
      obtain ⟨m₁, h₁, hm₁⟩ := internExprGo_hit hwf x hm hx
      have hk : st.mkProj2 snh i xh = some (h, st) := intern_hitN hwf (node?_of_viewE hv)
      exact ⟨m₁.insert (Expr.proj sn i x) h,
        by simp only [ConLecheX86.Model.NatPins.internExprGoF2, hmh, internNameT_hit hwf sn hsn, h₁, hk], hm₁.insert hd⟩

/-- **The term intern hits** (a fresh memo). -/
theorem internExprT_hit (hwf : st.WF) {T : Expr} {h : Handle} (hd : st.decodeE h = some T) :
    ConLecheX86.Model.NatPins.internExprTF2 T st = some (h, st) := by
  obtain ⟨m', h₁, -⟩ := internExprGo_hit hwf T (EMemoOK.empty st) hd
  simp only [ConLecheX86.Model.NatPins.internExprTF2, h₁]

/-- **The terms intern hits** (one memo threaded through; a sound memo comes back). -/
theorem internExprsGo_hit (hwf : st.WF) : ∀ (hs : List Handle) {Ts : List Expr} {m : EMemo}, EMemoOK st m →
    st.decEs hs = some Ts → ∃ m', ConLecheX86.Model.NatPins.internExprsGoF2 Ts st m = some (hs, st, m') ∧ EMemoOK st m'
  | [], Ts, m, hm, hd => by
    simp only [decEs, List.mapM_nil, Option.pure_def, Option.some.injEq] at hd
    subst hd
    exact ⟨m, rfl, hm⟩
  | h :: hs, Ts, m, hm, hd => by
    simp only [decEs, List.mapM_cons] at hd
    cases h₁ : st.decodeE h with
    | none => rw [h₁] at hd; simp at hd
    | some T =>
      cases h₂ : hs.mapM st.decodeE with
      | none => rw [h₁, h₂] at hd; simp at hd
      | some Ts' =>
        rw [h₁, h₂] at hd
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hd
        subst hd
        obtain ⟨m₁, g₁, hm₁⟩ := internExprGo_hit hwf T hm h₁
        obtain ⟨m₂, g₂, hm₂⟩ := internExprsGo_hit hwf hs (Ts := Ts') hm₁ (by simp only [decEs]; exact h₂)
        exact ⟨m₂, by simp only [ConLecheX86.Model.NatPins.internExprsGoF2, g₁, g₂], hm₂⟩

/-- **The terms intern hits** (a fresh memo). -/
theorem internExprsT_hit (hwf : st.WF) {hs : List Handle} {Ts : List Expr} (hd : st.decEs hs = some Ts) :
    ConLecheX86.Model.NatPins.internExprsTF2 Ts st = some (hs, st) := by
  obtain ⟨m', h₁, -⟩ := internExprsGo_hit hwf hs (EMemoOK.empty st) hd
  simp only [ConLecheX86.Model.NatPins.internExprsTF2, h₁]

theorem internNameT_hitWF2 : ∀ {st : Store}, st.WF2 → ∀ (N : Name) {h : Handle}, st.decodeN h = some N →
    ConLecheX86.Model.NatPins.internNameTF2 N st = some (h, st) :=
  fun hwf N _ hd => internNameT_hit hwf.toWF N hd

theorem internExprT_hitWF2 : ∀ {st : Store}, st.WF2 → ∀ {T : Expr} {h : Handle}, st.decodeE h = some T →
    ConLecheX86.Model.NatPins.internExprTF2 T st = some (h, st) :=
  fun hwf _ _ hd => internExprT_hit hwf.toWF hd

end Hits

end ConLecheX86.F2.Prove.F9.PinsC
