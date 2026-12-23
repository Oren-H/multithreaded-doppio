-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Models.AliasInd
import ConLecheX86.F2.Store.GenHit2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.Prove.F11.DmatchLvls

open Kraken.X64

set_option linter.unusedSimpArgs false

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11

open ConLecheX86.Prove.F11 (ParamLvlsAt ParamLvlsAt.ext)

namespace Dmatch

section Tier

variable (T : TierI)

/-- **An intern that finds its node** leaves the state as it was (H2: the tier's intern is `Store.intern2`). -/
theorem intern_hit {s : RState} {v : Node} {h : Handle} (hwf : s.store.WF) (hn : s.store.node? h = some v) :
    @internF2 RState T.I v s = .ok (h, s) := by
  have hi : s.store.intern2 v = some (h, s.store) := ConLecheX86.Prove.Store.intern2_hit hwf hn
  rw [tier_intern]
  simp only [Red.runW, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hi, set, StateT.set,
    pure, StateT.pure, Except.pure, Except.bind]

/-- The copy `paramLevels.goF2` is a structural recursion through its `_fF2` (no equation lemmas of its own): its
two equations, by `rfl`. -/
theorem goF2_nil : @paramLevels.goF2 RState T.I [] = pure [] := rfl

theorem goF2_cons (n : Handle) (ns : List Handle) :
    @paramLevels.goF2 RState T.I (n :: ns) =
      (do let u ← @internLNodeF2 RState T.I (.param n); let rest ← @paramLevels.goF2 RState T.I ns; pure (u :: rest)) :=
  rfl

theorem paramLevels_go_hit {s : RState} (hwf : s.store.WF) :
    ∀ (lps us : List Handle), us.length = lps.length →
      (∀ q ∈ lps.zip us, s.store.node? q.2 = some (.l (.param q.1))) →
      @paramLevels.goF2 RState T.I lps s = .ok (us, s)
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | n :: ns, u :: us, hl, hz => by
    have h1 : s.store.node? u = some (.l (.param n)) := hz (n, u) (by simp)
    have h2 := paramLevels_go_hit hwf ns us (by simpa using hl)
      (fun q hq => hz q (by simp [hq]))
    have hu : @internF2 RState T.I (.l (.param n)) s = .ok (u, s) := intern_hit T hwf h1
    rw [goF2_cons]
    exact (ConLecheX86.Prove.F7.RM.bind_ok hu).trans ((ConLecheX86.Prove.F7.RM.bind_ok h2).trans rfl)

/-- **The deviation's lemma** at the plain copy (slot-read callers): SHAPE's `SH_LVLS` is the value, and the
model's re-intern is a run that leaves the state. -/
theorem paramLevels_hit {s : RState} {lps : List Handle} {lv : Handle} (hwf : s.store.WF)
    (hp : ParamLvlsAt s.store lps lv) : @paramLevelsF2 RState T.I lps s = .ok (lv, s) := by
  obtain ⟨us, hl, hz, hlv⟩ := hp
  have hg := paramLevels_go_hit T hwf lps us hl hz
  have hi : @internF2 RState T.I (.ls us) s = .ok (lv, s) := intern_hit T hwf hlv
  unfold paramLevelsF2
  exact (ConLecheX86.Prove.F7.RM.bind_ok hg).trans hi

/-! ## The run that made the nodes (the maker form) -/

private theorem bind_ok_inv {α β : Type} {x : RM α} {f : α → RM β} {s s' : RState} {r : β}
    (h : (x >>= f) s = .ok (r, s')) : ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (r, s') := by
  simp only [bind, StateT.bind] at h
  cases hx : x s with
  | error e => rw [hx] at h; cases h
  | ok p => rw [hx] at h; exact ⟨p.1, p.2, rfl, h⟩

/-- A run of the tier's intern is `Store.intern2` on the state's store. -/
theorem intern_run {s s' : RState} {v : Node} {h : Handle} (hr : @internF2 RState T.I v s = .ok (h, s')) :
    s.store.intern2 v = some (h, s'.store) := by
  rw [tier_intern] at hr
  unfold Red.runW at hr
  cases hi : s.store.intern2 v with
  | none =>
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hi, throw, throwThe,
      MonadExceptOf.throw, StateT.lift, Except.bind, pure, Except.pure] at hr
    cases hr
  | some p =>
    obtain ⟨a, st'⟩ := p
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hi, set, StateT.set,
      MonadStateOf.set, pure, StateT.pure, Except.pure, Except.bind] at hr
    cases hr
    rfl

/-- A run of the tier's maker intern is `Store.internC2` on the state's store. -/
theorem internMk_run {s s' : RState} {v : Node} {h : Handle} (hr : @internMkF2 RState T.I v s = .ok (h, s')) :
    s.store.internC2 v = some (h, s'.store) := by
  rw [tier_internMk] at hr
  unfold Red.runW at hr
  cases hi : s.store.internC2 v with
  | none =>
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hi, throw, throwThe,
      MonadExceptOf.throw, StateT.lift, Except.bind, pure, Except.pure] at hr
    cases hr
  | some p =>
    obtain ⟨a, st'⟩ := p
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hi, set, StateT.set,
      MonadStateOf.set, pure, StateT.pure, Except.pure, Except.bind] at hr
    cases hr
    rfl

theorem paramLevels_go_made :
    ∀ (lps : List Handle) {s s' : RState} {us : List Handle}, s.store.WF →
      (∀ n ∈ lps, (s.store.decodeN n).isSome) → @paramLevels.goF2 RState T.I lps s = .ok (us, s') →
      s'.store.WF ∧ s.store.Ext s'.store ∧ us.length = lps.length ∧
        ∀ q ∈ lps.zip us, s'.store.node? q.2 = some (.l (.param q.1))
  | [], s, s', us, _, _, hr => by
    rw [goF2_nil] at hr
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨‹_›, Store.Ext.refl _, rfl, by simp⟩
  | n :: ns, s, s', us, hwf, hn, hr => by
    rw [goF2_cons] at hr
    obtain ⟨u, s1, hu, hr1⟩ := bind_ok_inv hr
    obtain ⟨rest, s2, hg, hr2⟩ := bind_ok_inv hr1
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr2
    obtain ⟨rfl, rfl⟩ := hr2
    have hk : s.store.KidsOK (.l (.param n)) := hn n (by simp)
    obtain ⟨hwf1, hx1, hnode1, -⟩ := ConLecheX86.Link.intern2_spec hwf hk (intern_run T hu)
    have hn1 : ∀ m ∈ ns, (s1.store.decodeN m).isSome := fun m hm =>
      ConLecheX86.Link.isSome_decodeN_ext hx1 (hn m (by simp [hm]))
    obtain ⟨hwf2, hx2, hl2, hz2⟩ := paramLevels_go_made ns hwf1 hn1 hg
    refine ⟨hwf2, hx1.trans hx2, by simp [hl2], ?_⟩
    intro q hq
    simp only [List.zip_cons_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact hx2.node? hnode1
    · exact hz2 q hq

theorem paramLevels_made {lps : List Handle} {s s' : RState} {lv : Handle} (hwf : s.store.WF)
    (hn : ∀ n ∈ lps, (s.store.decodeN n).isSome) (hr : @paramLevelsMkF2 RState T.I lps s = .ok (lv, s')) :
    s'.store.WF ∧ s.store.Ext s'.store ∧ ParamLvlsAt s'.store lps lv := by
  unfold paramLevelsMkF2 at hr
  obtain ⟨us, s1, hg, hi⟩ := bind_ok_inv hr
  obtain ⟨hwf1, hx1, hl1, hz1⟩ := paramLevels_go_made T lps hwf hn hg
  have hk : s1.store.KidsOK (.ls us) := by
    intro u hu
    obtain ⟨q, hq, rfl⟩ : ∃ q ∈ lps.zip us, q.2 = u := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      exact ⟨(lps[i]'(by omega), us[i]), List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩, rfl⟩
    have hv : s1.store.viewL? q.2 = some (.param q.1) := by
      simp only [Store.viewL?, hz1 q hq]
    exact ConLecheX86.Link.decodeL_isSome_of_view hwf1 hv
  obtain ⟨hwf2, hx2, hnode2, -⟩ := ConLecheX86.Link.internC2_spec hwf1 hk (internMk_run T hi)
  exact ⟨hwf2, hx1.trans hx2, ⟨us, hl1, fun q hq => hx2.node? (hz1 q hq), hnode2⟩⟩

/-! ## The `WF2` twins -/

end Tier

end Dmatch

end ConLecheX86.F2.Prove.F11
