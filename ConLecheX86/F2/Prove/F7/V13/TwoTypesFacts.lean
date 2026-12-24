import ConLecheX86.F2.Prove.F7.V13.DefeqLazyWalk

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC
open ConLeche

namespace ConLecheX86.F2.Prove.F7.V13.DefeqLazy
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F7.DefeqLazy (IndApp PairInd)
open ConLecheX86.Prove.Env (CRecOK KindAt)

theorem link_some {st : Store} {E : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg} {n : Handle} {v : NodeN}
    (hr : ConLecheX86.F2.Prove.Env.EnvRep st E img e) (hn : st.node? n = some (.n v)) (hw : ConLecheX86.F2.Prove.Env.nw img.us n ≠ 0) :
    ∃ c, E.base.findH st n = some c ∧ E.findV st n = some c ∧ CRecOK e.ews e.et (ConLecheX86.F2.Prove.Env.nw img.us n) c := by
  obtain ⟨hiff, hk⟩ := hr.word n v hn
  have hd : st.declOf n ≠ 0 := fun h => hw (hiff.mp h)
  obtain ⟨c, hc, hrec⟩ := ConLecheX86.F2.Prove.Env.findV_P hr hn hw
  refine ⟨c, ?_, hc, hrec⟩
  have hovl : E.ovl.find? (fun c => c.cv.name == n) = none := by
    apply ConLecheX86.Prove.Env.find?_none_of_rev
    intro j c' hc'
    have hjn := ConLecheX86.F2.Prove.Env.ovl_idx_lt hr hc'
    have hname := ConLecheX86.F2.Prove.Env.ovl_name hr hc'
    have hfr := (hr.fresh j hjn).2.1
    simp only [beq_eq_false_iff_ne]
    intro he
    rw [hname] at he
    rw [he] at hfr
    exact hw hfr
  unfold EnvV.findV at hc
  rw [hovl] at hc
  exact hc

theorem link_none {st : Store} {E : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg} {n : Handle} {v : NodeN}
    (hr : ConLecheX86.F2.Prove.Env.EnvRep st E img e) (hn : st.node? n = some (.n v)) (hw : ConLecheX86.F2.Prove.Env.nw img.us n = 0) :
    E.base.findH st n = none := by
  obtain ⟨hiff, -⟩ := hr.word n v hn
  have hd : st.declOf n = 0 := hiff.mpr hw
  unfold EnvT.findH
  rw [hd]

/-! ## The kind byte -/

theorem ind_of_kind {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c) (hk : BitVec.setWidth 8 (ws.getD o 0) = 4#8) :
    ∃ cv caps, c = .indInfo cv caps := by
  obtain ⟨-, -, -, -, hK⟩ := hc
  have h4 : ConLecheX86.Prove.Store.fld (ws.getD o 0) 0 8 = 4 := by
    have := congrArg BitVec.toNat hk
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    simp only [ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one]
    exact this
  cases c with
  | indInfo cv caps => exact ⟨cv, caps, rfl⟩
  | axiomInfo _ => exact absurd (h4.symm.trans hK) (by decide)
  | defnInfo _ _ _ => exact absurd (h4.symm.trans hK.1) (by decide)
  | thmInfo _ => exact absurd (h4.symm.trans hK) (by decide)
  | ctorInfo _ _ _ _ => exact absurd (h4.symm.trans hK.1) (by decide)
  | recInfo _ _ _ _ _ => exact absurd (h4.symm.trans hK.1) (by decide)

theorem not_ind_of_kind {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c) (hk : BitVec.setWidth 8 (ws.getD o 0) ≠ 4#8) :
    ∀ cv caps, c ≠ .indInfo cv caps := by
  rintro cv caps rfl
  obtain ⟨-, -, -, -, hK, -⟩ := hc
  refine hk (BitVec.eq_of_toNat_eq ?_)
  simp only [ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one] at hK
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact hK

theorem kind_lt4 {w : BitVec 8} (h : w.ult 4#8 = true) : w.toNat < 4 := by
  simpa [BitVec.ult] using h

theorem kind_ne6 {w : BitVec 8} (h : w.toNat < 4) : (w == 6#8) = false := by
  refine beq_eq_false_iff_ne.mpr fun e => ?_
  rw [e] at h; exact absurd h (by decide)

theorem kind_ne4 {w : BitVec 8} (h : w.toNat < 4) : w ≠ 4#8 := fun e => by
  rw [e] at h; exact absurd h (by decide)

section No

variable {fe : EnvV} {σ : RState} {a h n us : Handle}

/-- The head is no constant. -/
theorem notInd_tag {v : NodeE} (hf : Red.appFnS σ.store a = some h) (hv : σ.store.viewE? h = some v) (ht : tagOf (.e v) ≠ 4) : ¬ IndApp fe σ a := by
  rintro ⟨f', x', h', n', us', cv, caps, -, h1, h2, -⟩
  obtain rfl := Option.some.inj (hf.symm.trans h1)
  obtain rfl := Option.some.inj (hv.symm.trans h2)
  exact ht rfl

theorem notInd_rec (hf : Red.appFnS σ.store a = some h) (hv : σ.store.viewE? h = some (.const n us))
    (hc : ∀ cv caps, fe.base.findH σ.store n ≠ some (.indInfo cv caps)) : ¬ IndApp fe σ a := by
  rintro ⟨f', x', h', n', us', cv, caps, -, h1, h2, h3⟩
  obtain rfl := Option.some.inj (hf.symm.trans h1)
  obtain ⟨rfl, rfl⟩ := NodeE.const.inj (Option.some.inj (hv.symm.trans h2))
  exact hc cv caps h3

theorem notInd_far (hf : Red.appFnS σ.store a = some h) (hv : σ.store.viewE? h = some (.const n us)) (hc : fe.base.findH σ.store n = none) :
    ¬ IndApp fe σ a := notInd_rec hf hv fun _ _ he => by rw [hc] at he; exact nomatch he

theorem notInd_kind {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hf : Red.appFnS σ.store a = some h) (hv : σ.store.viewE? h = some (.const n us))
    (hc : fe.base.findH σ.store n = some c) (hr : CRecOK ws lim o c) (hk : BitVec.setWidth 8 (ws.getD o 0) ≠ 4#8) : ¬ IndApp fe σ a :=
  notInd_rec hf hv fun cv caps he => not_ind_of_kind hr hk cv caps (Option.some.inj (hc.symm.trans he))

theorem ind_yes {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (ha : IsApp σ a) (hf : Red.appFnS σ.store a = some h)
    (hv : σ.store.viewE? h = some (.const n us)) (hc : fe.base.findH σ.store n = some c) (hr : CRecOK ws lim o c)
    (hk : BitVec.setWidth 8 (ws.getD o 0) = 4#8) : IndApp fe σ a := by
  obtain ⟨f, x, hx⟩ := ha
  obtain ⟨cv, caps, rfl⟩ := ind_of_kind hr hk
  exact ⟨f, x, h, n, us, cv, caps, hx, hf, hv, hc⟩

theorem notPair_app {b : Handle} (h : ¬ (IsApp σ a ∧ IsApp σ b)) : ¬ PairInd fe σ a b := by
  rintro ⟨⟨f, x, _, _, _, _, _, h1, _⟩, ⟨g, y, _, _, _, _, _, h2, _⟩⟩
  exact h ⟨⟨f, x, h1⟩, ⟨g, y, h2⟩⟩

end No

theorem IsApp.back {σ σ' : RState} {h : Handle} (hx : σ.store.Ext σ'.store) (hl : LiveE σ.store h) (hh : IsApp σ' h) : IsApp σ h := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  obtain ⟨f, a, h1⟩ := hh
  exact ⟨f, a, hv.trans ((hx.viewE? hv).symm.trans h1)⟩

theorem noApps_ext {σ σ' : RState} {a b : Handle} (hx : σ.store.Ext σ'.store) (ha : LiveE σ.store a) (hb : LiveE σ.store b)
    (h : ¬ (IsApp σ a ∧ IsApp σ b)) : ¬ (IsApp σ' a ∧ IsApp σ' b) :=
  fun ⟨h1, h2⟩ => h ⟨h1.back hx ha, h2.back hx hb⟩

end ConLecheX86.F2.Prove.F7.V13.DefeqLazy
