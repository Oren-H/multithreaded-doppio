import ConLecheX86.M4a.NatPinsLink
import ConLecheX86.M4a.Names

namespace ConLecheX86.Prove.F9.PinsC

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.NatPins ConLecheX86.Link
  ConLecheX86.Link.NatPins

/-- **An intern of a node the store holds** returns its handle and the store unchanged (`WF.index`). -/
theorem intern_hitN {st : Store} (hwf : st.WF) {h : Handle} {v : Node} (hv : st.node? h = some v) :
    st.intern v = some (h, st) := by
  unfold Store.intern
  rw [(hwf.index v h).mpr hv]

section Hits

variable {st : Store}

/-- **The name intern hits**: a name some handle decodes to is interned to that handle, the store unchanged. -/
theorem internNameT_hit (hwf : st.WF) : ∀ (N : Name) {h : Handle}, st.decodeN h = some N →
    internNameT N st = some (h, st)
  | .anonymous, h, hd => by
    have hv : st.viewN? h = some .anonymous := decodeN_inv hd
    simp only [internNameT]
    exact intern_hitN hwf (node?_of_viewN hv)
  | .str p x, h, hd => by
    obtain ⟨ph, xh, hv, -, -, hp, hx⟩ := decodeN_inv hd
    have hs : st.internS x = some (xh, st) := intern_hitN hwf (node?_of_viewS hx)
    simp only [internNameT, internNameT_hit hwf p hp, hs]
    exact intern_hitN hwf (node?_of_viewN hv)
  | .num p k, h, hd => by
    obtain ⟨ph, hv, -, hp⟩ := decodeN_inv hd
    simp only [internNameT, internNameT_hit hwf p hp]
    exact intern_hitN hwf (node?_of_viewN hv)

/-- **The names intern hits** (a list of name handles that decodes). -/
theorem internNamesT_hit (hwf : st.WF) : ∀ (hs : List Handle) {Ns : List Name}, st.decNs hs = some Ns →
    internNamesT Ns st = some (hs, st)
  | [], Ns, hd => by
    simp only [decNs, List.mapM_nil, Option.pure_def, Option.some.injEq] at hd
    subst hd
    rfl
  | h :: hs, Ns, hd => by
    simp only [decNs, List.mapM_cons] at hd
    cases h₁ : st.decodeN h with
    | none => rw [h₁] at hd; simp at hd
    | some N =>
      cases h₂ : hs.mapM st.decodeN with
      | none => rw [h₁, h₂] at hd; simp at hd
      | some Ns' =>
        rw [h₁, h₂] at hd
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hd
        subst hd
        have ih := internNamesT_hit hwf hs (Ns := Ns') (by simp only [decNs]; exact h₂)
        simp only [internNamesT, internNameT_hit hwf N h₁, ih]

/-- **The level intern hits.** -/
theorem internLevelT_hit (hwf : st.WF) : ∀ (u : Level) {h : Handle}, st.decodeL h = some u →
    internLevelT u st = some (h, st)
  | .zero, h, hd => by
    have hv : st.viewL? h = some .zero := decodeL_inv hd
    simp only [internLevelT]
    exact intern_hitN hwf (node?_of_viewL hv)
  | .succ u, h, hd => by
    obtain ⟨a, hv, -, ha⟩ := decodeL_inv hd
    simp only [internLevelT, internLevelT_hit hwf u ha]
    exact intern_hitN hwf (node?_of_viewL hv)
  | .max u v, h, hd => by
    obtain ⟨a, b, hv, -, -, ha, hb⟩ := decodeL_inv hd
    simp only [internLevelT, internLevelT_hit hwf u ha, internLevelT_hit hwf v hb]
    exact intern_hitN hwf (node?_of_viewL hv)
  | .imax u v, h, hd => by
    obtain ⟨a, b, hv, -, -, ha, hb⟩ := decodeL_inv hd
    simp only [internLevelT, internLevelT_hit hwf u ha, internLevelT_hit hwf v hb]
    exact intern_hitN hwf (node?_of_viewL hv)
  | .param n, h, hd => by
    obtain ⟨nh, hv, -, hn⟩ := decodeL_inv hd
    simp only [internLevelT, internNameT_hit hwf n hn]
    exact intern_hitN hwf (node?_of_viewL hv)

/-- **The levels intern hits** (a list of level handles that decodes, `decodeLList`). -/
theorem internLevelsT_hit (hwf : st.WF) : ∀ (hs : List Handle) {us : List Level},
    st.decodeLList hs = some us → internLevelsT us st = some (hs, st)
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
        simp only [internLevelsT, internLevelT_hit hwf u h₁, internLevelsT_hit hwf hs h₂]

/-- **The level-list intern hits.** -/
theorem internLsT_hit (hwf : st.WF) {us : List Level} {h : Handle} (hd : st.decodeLs h = some us) :
    internLsT us st = some (h, st) := by
  obtain ⟨hs, hv, -, hl⟩ := decodeLs_inv hd
  simp only [internLsT, internLevelsT_hit hwf hs hl]
  exact intern_hitN hwf (node?_of_viewLs hv)

/-- **The memoised term intern hits**: with a sound memo, a term some handle `h` decodes to is interned to `h`,
the store unchanged; the memo that comes back is sound. -/
theorem internExprGo_hit (hwf : st.WF) : ∀ (T : Expr) {m : EMemo} {h : Handle}, EMemoOK st m →
    st.decodeE h = some T → ∃ m', internExprGo T st m = some (h, st, m') ∧ EMemoOK st m'
  | .bvar i, m, h, hm, hd => by
    have hv := decodeE_bvar_inv hd
    have hk : st.mkBVar i = some (h, st) := intern_hitN hwf (node?_of_viewE hv)
    exact ⟨m, by simp only [internExprGo, hk], hm⟩
  | .fvar idx ty, m, h, hm, hd => by
    obtain ⟨tyh, hv, -, ht⟩ := decodeE_fvar_inv hd
    obtain ⟨m₁, h₁, hm₁⟩ := internExprGo_hit hwf ty hm ht
    have hk : st.mkFVar idx tyh = some (h, st) := intern_hitN hwf (node?_of_viewE hv)
    exact ⟨m₁, by simp only [internExprGo, h₁, hk], hm₁⟩
  | .sort u, m, h, hm, hd => by
    obtain ⟨uh, hv, -, hu⟩ := decodeE_sort_inv hd
    have hk : st.mkSort uh = some (h, st) := intern_hitN hwf (node?_of_viewE hv)
    exact ⟨m, by simp only [internExprGo, internLevelT_hit hwf u hu, hk], hm⟩
  | .const n us, m, h, hm, hd => by
    obtain ⟨nh, ush, hv, -, -, hn, hus⟩ := decodeE_const_inv hd
    have hk : st.mkConst nh ush = some (h, st) := intern_hitN hwf (node?_of_viewE hv)
    exact ⟨m, by simp only [internExprGo, internNameT_hit hwf n hn, internLsT_hit hwf hus, hk], hm⟩
  | .lit (.natVal v), m, h, hm, hd => by
    have hv := decodeE_natLit_inv hd
    have hk : st.mkNatLit v = some (h, st) := intern_hitN hwf (node?_of_viewE hv)
    exact ⟨m, by simp only [internExprGo, hk], hm⟩
  | .lit (.strVal x), m, h, hm, hd => by
    obtain ⟨sh, hv, -, hs⟩ := decodeE_strLit_inv hd
    have hs' : st.internS x = some (sh, st) := intern_hitN hwf (node?_of_viewS hs)
    have hk : st.mkStrLit sh = some (h, st) := intern_hitN hwf (node?_of_viewE hv)
    exact ⟨m, by simp only [internExprGo, hs', hk], hm⟩
  | .lit (.byteArrayVal x), m, h, hm, hd => by
    obtain ⟨w, hv, hm', -, hs⟩ := decodeE_byteLit_inv hd
    obtain ⟨sh, rfl⟩ : ∃ sh, w = sh + byteMark := ⟨w - byteMark, (Nat.sub_add_cancel hm').symm⟩
    rw [litKid_add] at hs
    have hs' : st.internB x = some (sh, st) := intern_hitN hwf (node?_of_viewB hwf hs)
    have hk : st.mkByteLit sh = some (h, st) := intern_hitN hwf (node?_of_viewE hv)
    exact ⟨m, by simp only [internExprGo, hs', hk], hm⟩
  | .app f a, m, h, hm, hd => by
    cases hmh : m[Expr.app f a]? with
    | some h' =>
      have e' : h' = h := decodeE_inj hwf (hm _ _ hmh) hd
      subst e'
      exact ⟨m, by simp only [internExprGo, hmh], hm⟩
    | none =>
      obtain ⟨fh, ah, hv, -, -, hf, ha⟩ := decodeE_app_inv hd
      obtain ⟨m₁, h₁, hm₁⟩ := internExprGo_hit hwf f hm hf
      obtain ⟨m₂, h₂, hm₂⟩ := internExprGo_hit hwf a hm₁ ha
      have hk : st.mkApp fh ah = some (h, st) := intern_hitN hwf (node?_of_viewE hv)
      exact ⟨m₂.insert (Expr.app f a) h, by simp only [internExprGo, hmh, h₁, h₂, hk], hm₂.insert hd⟩
  | .lam ty b, m, h, hm, hd => by
    cases hmh : m[Expr.lam ty b]? with
    | some h' =>
      have e' : h' = h := decodeE_inj hwf (hm _ _ hmh) hd
      subst e'
      exact ⟨m, by simp only [internExprGo, hmh], hm⟩
    | none =>
      obtain ⟨th, bh, hv, -, -, ht, hb⟩ := decodeE_lam_inv hd
      obtain ⟨m₁, h₁, hm₁⟩ := internExprGo_hit hwf ty hm ht
      obtain ⟨m₂, h₂, hm₂⟩ := internExprGo_hit hwf b hm₁ hb
      have hk : st.mkLam th bh = some (h, st) := intern_hitN hwf (node?_of_viewE hv)
      exact ⟨m₂.insert (Expr.lam ty b) h, by simp only [internExprGo, hmh, h₁, h₂, hk], hm₂.insert hd⟩
  | .forallE ty b, m, h, hm, hd => by
    cases hmh : m[Expr.forallE ty b]? with
    | some h' =>
      have e' : h' = h := decodeE_inj hwf (hm _ _ hmh) hd
      subst e'
      exact ⟨m, by simp only [internExprGo, hmh], hm⟩
    | none =>
      obtain ⟨th, bh, hv, -, -, ht, hb⟩ := decodeE_forallE_inv hd
      obtain ⟨m₁, h₁, hm₁⟩ := internExprGo_hit hwf ty hm ht
      obtain ⟨m₂, h₂, hm₂⟩ := internExprGo_hit hwf b hm₁ hb
      have hk : st.mkForallE th bh = some (h, st) := intern_hitN hwf (node?_of_viewE hv)
      exact ⟨m₂.insert (Expr.forallE ty b) h, by simp only [internExprGo, hmh, h₁, h₂, hk],
        hm₂.insert hd⟩
  | .letE ty v b, m, h, hm, hd => by
    cases hmh : m[Expr.letE ty v b]? with
    | some h' =>
      have e' : h' = h := decodeE_inj hwf (hm _ _ hmh) hd
      subst e'
      exact ⟨m, by simp only [internExprGo, hmh], hm⟩
    | none =>
      obtain ⟨th, vh, bh, hv, -, -, -, ht, hvv, hb⟩ := decodeE_letE_inv hd
      obtain ⟨m₁, h₁, hm₁⟩ := internExprGo_hit hwf ty hm ht
      obtain ⟨m₂, h₂, hm₂⟩ := internExprGo_hit hwf v hm₁ hvv
      obtain ⟨m₃, h₃, hm₃⟩ := internExprGo_hit hwf b hm₂ hb
      have hk : st.mkLetE th vh bh = some (h, st) := intern_hitN hwf (node?_of_viewE hv)
      exact ⟨m₃.insert (Expr.letE ty v b) h, by simp only [internExprGo, hmh, h₁, h₂, h₃, hk],
        hm₃.insert hd⟩
  | .proj sn i x, m, h, hm, hd => by
    cases hmh : m[Expr.proj sn i x]? with
    | some h' =>
      have e' : h' = h := decodeE_inj hwf (hm _ _ hmh) hd
      subst e'
      exact ⟨m, by simp only [internExprGo, hmh], hm⟩
    | none =>
      obtain ⟨snh, xh, hv, -, -, hsn, hx⟩ := decodeE_proj_inv hd
      obtain ⟨m₁, h₁, hm₁⟩ := internExprGo_hit hwf x hm hx
      have hk : st.mkProj snh i xh = some (h, st) := intern_hitN hwf (node?_of_viewE hv)
      exact ⟨m₁.insert (Expr.proj sn i x) h,
        by simp only [internExprGo, hmh, internNameT_hit hwf sn hsn, h₁, hk], hm₁.insert hd⟩

/-- **The term intern hits** (a fresh memo). -/
theorem internExprT_hit (hwf : st.WF) {T : Expr} {h : Handle} (hd : st.decodeE h = some T) :
    internExprT T st = some (h, st) := by
  obtain ⟨m', h₁, -⟩ := internExprGo_hit hwf T (EMemoOK.empty st) hd
  simp only [internExprT, h₁]

/-- **The terms intern hits** (one memo threaded through; a sound memo comes back). -/
theorem internExprsGo_hit (hwf : st.WF) : ∀ (hs : List Handle) {Ts : List Expr} {m : EMemo}, EMemoOK st m →
    st.decEs hs = some Ts → ∃ m', internExprsGo Ts st m = some (hs, st, m') ∧ EMemoOK st m'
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
        exact ⟨m₂, by simp only [internExprsGo, g₁, g₂], hm₂⟩

/-- **The terms intern hits** (a fresh memo). -/
theorem internExprsT_hit (hwf : st.WF) {hs : List Handle} {Ts : List Expr} (hd : st.decEs hs = some Ts) :
    internExprsT Ts st = some (hs, st) := by
  obtain ⟨m', h₁, -⟩ := internExprsGo_hit hwf hs (EMemoOK.empty st) hd
  simp only [internExprsT, h₁]

/-- **M4a's name intern of the well-known names hits**. -/
theorem internName_hit (hwf : st.WF) : ∀ (N : Name) {h : Handle}, st.decodeN h = some N →
    internName st N = some (h, st)
  | .anonymous, h, hd => by
    have hv : st.viewN? h = some .anonymous := decodeN_inv hd
    simp only [internName]
    exact intern_hitN hwf (node?_of_viewN hv)
  | .str p x, h, hd => by
    obtain ⟨ph, xh, hv, -, -, hp, hx⟩ := decodeN_inv hd
    have hs : st.internS x = some (xh, st) := intern_hitN hwf (node?_of_viewS hx)
    simp only [internName, internName_hit hwf p hp, hs]
    exact intern_hitN hwf (node?_of_viewN hv)
  | .num p k, h, hd => by
    obtain ⟨ph, hv, -, hp⟩ := decodeN_inv hd
    simp only [internName, internName_hit hwf p hp]
    exact intern_hitN hwf (node?_of_viewN hv)

end Hits

end ConLecheX86.Prove.F9.PinsC
