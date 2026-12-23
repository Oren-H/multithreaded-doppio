module

public import ConLecheX86.F2.Models.Head.LinkWalk
public import ConLecheX86.F2.Models.Head.LinkCore
public import ConLecheX86.F2.Models.Head.Counts
public import ConLecheX86.F2.Models.Head.UnfoldLink
public import ConLecheX86.F2.Models.Head.Bodies14
public import ConLecheX86.Hand.Model.SeenBy
public import ConLecheX86.Hand.Link.ProjLazy

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Link.M3c
open ConLecheX86.Hand.Model.SeenBy

variable {P env : Env} {fe : EnvV}

/-! ## The head machine's own words -/

theorem KOK.hm {s : RState} (h : KOK P env fe s) (q : HmSt) : KOK P env fe { s with hm := q } where
  wf := h.wf
  base := h.base
  view := h.view
  res := h.res
  plain := h.plain
  eagerM := h.eagerM
  constTy := h.constTy
  constVal := h.constVal
  ruleBody := h.ruleBody
  lsimp := h.lsimp
  lnz := h.lnz
  eqv := h.eqv
  inst := h.inst
  tabP := h.tabP
  tabC := h.tabC

/-- **The head machine's words say nothing of the environment.** -/
theorem KOKL.hm {s : RState} (h : KOKL P env fe s) (q : HmSt) : KOKL P env fe { s with hm := q } :=
  h.frame (KOK.hm h.toKOK q) rfl rfl (Store.Ext.refl _)

/-- **The table of the counts.** -/
theorem askRawM_ok : AskOK P env fe askRawM := by
  intro s c hs r s' hr
  have key : ∀ (q : HmSt) (b : Bool), (r, s') = (b, { s with hm := q }) → KOKL P env fe s' ∧ s.store.Ext s'.store ∧ True := by
    intro q b h
    cases h
    exact ⟨KOKL.hm hs q, Store.Ext.refl _, trivial⟩
  unfold askRawM at hr
  rw [runBind (show (get : RM RState) s = .ok (s, s) from rfl)] at hr
  dsimp only at hr
  split at hr
  · split at hr
    · exact key _ _ (Except.ok.inj hr).symm
    · exact key s.hm _ (Except.ok.inj hr).symm
  · exact key _ _ (Except.ok.inj hr).symm

/-! ## The mark of the first asker -/

theorem getU_xPut_mark (m : Nat) (s : RState) (pe : Handle) (e : Bool) (sl : ConLecheX86.Model.Slot) (key : Handle) :
    (s.xPut pe fun x => { x with seen := m }).getU e sl key = s.getU e sl key := by
  have hb : ∀ p : XRec → Option Handle, (∀ x, p { x with seen := m } = p x) → p { seen := m } = none →
      ((s.xPut pe fun x => { x with seen := m }).xrec[key]?).bind p = (s.xrec[key]?).bind p := by
    intro p hp h0
    unfold RState.xPut
    split
    · rename_i x hx
      simp only [Std.HashMap.getElem?_insert]
      split
      · rename_i hk
        rw [← eq_of_beq hk, hx]
        simpa using hp x
      · rfl
    · rename_i hx
      split
      · simp only [Std.HashMap.getElem?_insert]
        split
        · rename_i hk
          rw [← eq_of_beq hk, hx]
          simpa using h0
        · rfl
      · rfl
  cases e <;> cases sl <;> simp only [RState.getU, RState.xPut_t1, RState.xPut_t2] <;>
    exact hb _ (fun _ => rfl) rfl

/-- A mark's write keeps both memo sets. -/
theorem memos_xPut_mark (m : Nat) (s : RState) (pe : Handle) (e : Bool) :
    (s.xPut pe fun x => { x with seen := m }).memos e = s.memos e := by
  have h1 : ∀ sl, (s.xPut pe fun x => { x with seen := m }).getU e sl = s.getU e sl := fun sl => funext (getU_xPut_mark m s pe e sl)
  have h2 : (s.xPut pe fun x => { x with seen := m }).getB e = s.getB e := by rw [RState.xPut_eq]; rfl
  simp only [RState.memos, h1, h2]

theorem KOK.xPut_mark (m : Nat) {s : RState} (h : KOK P env fe s) (pe : Handle) : KOK P env fe (s.xPut pe fun x => { x with seen := m }) :=
  ConLecheX86.Link.KOK.tables h (by rw [RState.xPut_t1, RState.xPut_t2, RState.xPut_pair]; exact RState.xPut_eq s pe _)
    (by rw [RState.plain, memos_xPut_mark, ← RState.plain]; exact h.plain)
    (by rw [RState.eagerM, memos_xPut_mark, ← RState.eagerM]; exact h.eagerM)

/-- **A mark keeps the invariant.** -/
theorem KOKL.xPut_mark (m : Nat) {s : RState} (h : KOKL P env fe s) (pe : Handle) : KOKL P env fe (s.xPut pe fun x => { x with seen := m }) :=
  h.frame (KOK.xPut_mark m h.toKOK pe) (by rw [RState.xPut_eq]) (by rw [RState.xPut_eq])
    (by rw [RState.xPut_store]; exact Store.Ext.refl _) (RState.xPut_pair ..)

/-- **Who asks first.** -/
theorem xSeenByH_ok {s : RState} (hs : KOKL P env fe s) (pe : Handle) (i : Nat) : Runs P env fe s (xSeenByH pe i) (fun _ _ => True) := by
  intro r s' hr
  rw [xSeenByH_run] at hr
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj hr)
  unfold seenByPut
  split
  · exact ⟨KOKL.xPut_mark _ hs pe, by rw [RState.xPut_store]; exact Store.Ext.refl _, trivial⟩
  · exact ⟨hs, Store.Ext.refl _, trivial⟩

/-! ## `wm_core` -/

theorem coreOK_of {eager : Bool} {k : KnotH} {C : EnvV → Bool → KnotH → WmFns} (h : ∀ d, FnsLink P env (wmPm C fe eager k d)) : CoreOK P env fe eager k C := by
  intro s₀ d lim t L args i T T' As hs ht hL ha _ hi hg hgA h0
  refine wmCoreH_link (w := wmPc C fe eager k d lim) ((h d).ranked (limWord lim)) hs rfl (fun x hx => ?_) ht hL ha hi hg hgA h0
  obtain ⟨K, us, cv, v, hint, xs, h1, h2, h3, h4, h5, h6⟩ := hx
  obtain ⟨r, h7, h8⟩ := limWord_lt h6
  exact ⟨r, K, us, cv, v, hint, xs, h7, h1, h2, h3, h4, h5, h8⟩

end ConLecheX86.Link.Head
