-- Holds text of con-agua (https://github.com/leanprover/con-agua, commit 1dece27ea7fc; Apache License 2.0: LICENSES/con-agua-LICENSE), changed.
module
public import ConLecheX86.M6.BiGhost
public import ConLecheX86.M6.BuiltinLink
public import ConLecheX86.M2.ResOK
import all ConLecheX86.M6.BuiltinLink

public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Builtin

/-! ## A handle and a ghost value agree -/

/-- **A handle decodes to a ghost value** (a raw slot: the number itself). -/
def Dec (st : Store) (h : Handle) : BV → Prop
  | .s x => st.decodeS h = some x
  | .n x => st.decodeN h = some x
  | .l x => st.decodeL h = some x
  | .ls x => st.decodeLs h = some x
  | .e x => st.decodeE h = some x
  | .r x => h = x

/-- **The slots agree**: every slot the ghost defines holds a handle that decodes to the ghost value. -/
def Rel (st : Store) (H : Nat → Option Handle) (G : Nat → Option BV) : Prop :=
  ∀ i v, G i = some v → ∃ h, H i = some h ∧ Dec st h v

/-- **The FLAG lists agree**: entry by entry, the node decodes to the name and the bytes are equal. -/
def FRel (st : Store) : List (Handle × Nat) → List (Name × Nat) → Prop
  | [], [] => True
  | p :: ps, q :: qs => (st.decodeN p.1 = some q.1 ∧ p.2 = q.2) ∧ FRel st ps qs
  | _, _ => False

theorem dec_ext {st st' : Store} (hx : Ext st st') {h : Handle} {v : BV} (hd : Dec st h v) :
    Dec st' h v := by
  cases v with
  | s x => exact decodeS_ext hx hd
  | n x => exact decodeN_ext hx hd
  | l x => exact decodeL_ext hx hd
  | ls x => exact decodeLs_ext hx hd
  | e x => exact decodeE_ext hx hd
  | r x => exact hd

theorem rel_ext {st st' : Store} (hx : Ext st st') {H : Nat → Option Handle} {G : Nat → Option BV}
    (hR : Rel st H G) : Rel st' H G := by
  intro i v hv
  obtain ⟨h, hH, hd⟩ := hR i v hv
  exact ⟨h, hH, dec_ext hx hd⟩

theorem frel_ext {st st' : Store} (hx : Ext st st') {fs : List (Handle × Nat)} {gs : List (Name × Nat)}
    (hF : FRel st fs gs) : FRel st' fs gs := by
  induction fs generalizing gs with
  | nil =>
    cases gs with
    | nil => trivial
    | cons q qs => exact hF.elim
  | cons p ps ih =>
    cases gs with
    | nil => exact hF.elim
    | cons q qs =>
      obtain ⟨⟨hd, hb⟩, hF'⟩ := hF
      exact ⟨⟨decodeN_ext hx hd, hb⟩, ih hF'⟩

theorem rel_empty (st : Store) : Rel st emptyH emptyG := by
  intro i v h; simp [emptyG] at h

/-! ### Helpers of the step -/

/-- A slot read on the ghost side gives the model's handle at the same slot, decoding to the value. -/
theorem rel_rd {st : Store} {H : Nat → Option Handle} {G : Nat → Option BV} (hR : Rel st H G)
    {i : Nat} {v : BV} (hv : rdS G i = some v) : ∃ h, rdS H i = some h ∧ Dec st h v := by
  unfold rdS at hv ⊢
  by_cases hi : i < cBIH
  · simp only [hi, ↓reduceIte] at hv ⊢
    exact hR i v hv
  · simp only [hi, ↓reduceIte] at hv
    cases hv

theorem rel_gS {st : Store} {H : Nat → Option Handle} {G : Nat → Option BV} (hR : Rel st H G)
    {i : Nat} {x : String} (hv : gS G i = some x) : ∃ h, rdS H i = some h ∧ st.decodeS h = some x := by
  unfold gS at hv
  split at hv
  · rename_i y hy
    cases hv
    exact rel_rd hR hy
  · cases hv

theorem rel_gN {st : Store} {H : Nat → Option Handle} {G : Nat → Option BV} (hR : Rel st H G)
    {i : Nat} {x : Name} (hv : gN G i = some x) : ∃ h, rdS H i = some h ∧ st.decodeN h = some x := by
  unfold gN at hv
  split at hv
  · rename_i y hy
    cases hv
    exact rel_rd hR hy
  · cases hv

theorem rel_gL {st : Store} {H : Nat → Option Handle} {G : Nat → Option BV} (hR : Rel st H G)
    {i : Nat} {x : Level} (hv : gL G i = some x) : ∃ h, rdS H i = some h ∧ st.decodeL h = some x := by
  unfold gL at hv
  split at hv
  · rename_i y hy
    cases hv
    exact rel_rd hR hy
  · cases hv

theorem rel_gLs {st : Store} {H : Nat → Option Handle} {G : Nat → Option BV} (hR : Rel st H G)
    {i : Nat} {x : List Level} (hv : gLs G i = some x) :
    ∃ h, rdS H i = some h ∧ st.decodeLs h = some x := by
  unfold gLs at hv
  split at hv
  · rename_i y hy
    cases hv
    exact rel_rd hR hy
  · cases hv

theorem rel_gE {st : Store} {H : Nat → Option Handle} {G : Nat → Option BV} (hR : Rel st H G)
    {i : Nat} {x : Expr} (hv : gE G i = some x) : ∃ h, rdS H i = some h ∧ st.decodeE h = some x := by
  unfold gE at hv
  split at hv
  · rename_i y hy
    cases hv
    exact rel_rd hR hy
  · cases hv

/-- The level slots of a list of indices: the model's handles decode, as a list, to the ghost levels. -/
theorem rel_gLlist {st : Store} {H : Nat → Option Handle} {G : Nat → Option BV} (hR : Rel st H G)
    (f : Nat → Nat) : ∀ (l : List Nat) {us : List Level}, (l.mapM fun j => gL G (f j)) = some us →
      ∃ hs, (l.mapM fun j => rdS H (f j)) = some hs ∧ st.decodeLList hs = some us
  | [], us, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, rfl⟩
  | j :: l, us, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨u, hu, us', hus', rfl⟩ := h
    obtain ⟨hj, hj1, hj2⟩ := rel_gL hR hu
    obtain ⟨hs, hs1, hs2⟩ := rel_gLlist hR f l hus'
    refine ⟨hj :: hs, ?_, ?_⟩
    · simp only [List.mapM_cons, hj1, hs1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    · simp only [decodeLList, hj2, hs2, opt2]

/-- Writing a pair that agrees into slot `dst` of both sides keeps the agreement. -/
theorem upd_rel {st : Store} {H : Nat → Option Handle} {G : Nat → Option BV} (hR : Rel st H G)
    {dst : Nat} {h : Handle} {v : BV} (hd : Dec st h v) : Rel st (upd H dst h) (upd G dst v) := by
  intro i w hw
  unfold upd at hw ⊢
  by_cases hi : i = dst
  · simp only [hi, ↓reduceIte, Option.some.injEq] at hw ⊢
    subst hw
    exact ⟨h, rfl, hd⟩
  · simp only [hi, ↓reduceIte] at hw ⊢
    exact hR i w hw

theorem put_ok {r : BiSt} {g : BG} {dst : Nat} {st' : Store} {h : Handle} {v : BV}
    (hR : Rel r.st r.H g.H) (hF : FRel r.st r.flags g.flags)
    (hwf' : st'.WF) (hG : Kept.Grows r.st st') (hd : Dec st' h v) :
    st'.WF ∧ Kept.Grows r.st st' ∧ Rel st' (upd r.H dst h) (upd g.H dst v) ∧
      FRel st' r.flags g.flags :=
  ⟨hwf', hG, upd_rel (rel_ext hG.ext hR) hd, frel_ext hG.ext hF⟩

/-- **One step**: the model step and the ghost step, both successful, keep the agreement; the store grows. -/
theorem stepH_spec {strs : List UInt8} {r r' : BiSt} {g g' : BG} {s : BiStep}
    (hC : r.st.ctx = []) (hwf : r.st.WF) (hR : Rel r.st r.H g.H) (hF : FRel r.st r.flags g.flags)
    (hm : stepH strs r s = some r') (hg : stepG strs g s = some g') :
    r'.st.WF ∧ Kept.Grows r.st r'.st ∧ Rel r'.st r'.H g'.H ∧ FRel r'.st r'.flags g'.flags := by
  obtain ⟨op, dst, a, b⟩ := s
  unfold stepH at hm
  unfold stepG at hg
  dsimp only at hm hg
  split at hm
  · cases hm
  rename_i hdst
  simp only [hdst, ↓reduceIte] at hg
  split at hm
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨x, hx, hg⟩ := hg
    cases hg
    simp only [hx, Option.bind_eq_bind, Option.bind_some, Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    obtain ⟨hwf', -, hd⟩ := internS_spec hwf hmk
    exact put_ok hR hF hwf' (Kept.intern_grows (v := .s x) hwf trivial hmk) hd
  ·
    simp only at hg
    cases hg
    simp only [Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    obtain ⟨hwf', -, hd⟩ := mkNAnon_spec hwf hmk
    exact put_ok hR hF hwf' (Kept.intern_grows (v := .n .anonymous) hwf trivial hmk) hd
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨p, hp, x, hx, hg⟩ := hg
    cases hg
    obtain ⟨ph, hph, hdp⟩ := rel_gN hR hp
    obtain ⟨xh, hxh, hdx⟩ := rel_gS hR hx
    simp only [hph, hxh, Option.bind_eq_bind, Option.bind_some, Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    obtain ⟨hwf', -, hd⟩ := mkNStr_spec hwf hdp hdx hmk
    exact put_ok hR hF hwf' (Kept.intern_grows (v := .n (.str ph xh)) hwf
      (by simp only [KidsOK, hdp, hdx, Option.isSome_some, and_self]) hmk) hd
  ·
    simp only at hg
    cases hg
    simp only [Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    obtain ⟨hwf', -, hd⟩ := mkLZero_spec hwf hmk
    exact put_ok hR hF hwf' (Kept.intern_grows (v := .l .zero) hwf trivial hmk) hd
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨u, hu, hg⟩ := hg
    cases hg
    obtain ⟨uh, huh, hdu⟩ := rel_gL hR hu
    simp only [huh, Option.bind_eq_bind, Option.bind_some, Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    obtain ⟨hwf', -, hd⟩ := mkLSucc_spec hwf hdu hmk
    exact put_ok hR hF hwf' (Kept.intern_grows (v := .l (.succ uh)) hwf
      (by simp only [KidsOK, hdu, Option.isSome_some]) hmk) hd
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨u, hu, v, hv, hg⟩ := hg
    cases hg
    obtain ⟨uh, huh, hdu⟩ := rel_gL hR hu
    obtain ⟨vh, hvh, hdv⟩ := rel_gL hR hv
    simp only [huh, hvh, Option.bind_eq_bind, Option.bind_some, Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    obtain ⟨hwf', -, hd⟩ := mkLMax_spec hwf hdu hdv hmk
    exact put_ok hR hF hwf' (Kept.intern_grows (v := .l (.max uh vh)) hwf
      (by simp only [KidsOK, hdu, hdv, Option.isSome_some, and_self]) hmk) hd
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨n, hn, hg⟩ := hg
    cases hg
    obtain ⟨nh, hnh, hdn⟩ := rel_gN hR hn
    simp only [hnh, Option.bind_eq_bind, Option.bind_some, Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    obtain ⟨hwf', -, hd⟩ := mkLParam_spec hwf hdn hmk
    exact put_ok hR hF hwf' (Kept.intern_grows (v := .l (.param nh)) hwf
      (by simp only [KidsOK, hdn, Option.isSome_some]) hmk) hd
  ·
    by_cases hab : a + b ≤ cBIH
    · simp only [hab, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
      obtain ⟨us, hus, hg⟩ := hg
      cases hg
      obtain ⟨hs, hhs, hdl⟩ := rel_gLlist hR (a + ·) (List.range b) hus
      simp only [hab, ↓reduceIte, rdList, hhs, Option.bind_eq_bind, Option.bind_some,
        Option.map_eq_some_iff] at hm
      obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
      obtain ⟨hwf', -, hd⟩ := internLs_spec hwf hdl hmk
      have hk : r.st.KidsOK (.ls hs) := by
        have h0 := decodeLList_isSome r.st hs
        rw [hdl] at h0
        exact List.all_eq_true.mp h0.symm
      exact put_ok hR hF hwf' (Kept.intern_grows (v := .ls hs) hwf hk hmk) hd
    · simp only [hab, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
      simp at hg
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨u, hu, hg⟩ := hg
    cases hg
    obtain ⟨uh, huh, hdu⟩ := rel_gL hR hu
    simp only [huh, Option.bind_eq_bind, Option.bind_some, Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    obtain ⟨hwf', -, hd⟩ := mkSort_spec hwf hdu hmk
    exact put_ok hR hF hwf' (Kept.intern_grows (v := .e (.sort uh)) hwf
      (by simp only [KidsOK, hdu, Option.isSome_some]) hmk) hd
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨n, hn, us, hus, hg⟩ := hg
    cases hg
    obtain ⟨nh, hnh, hdn⟩ := rel_gN hR hn
    obtain ⟨ush, hush, hdus⟩ := rel_gLs hR hus
    simp only [hnh, hush, Option.bind_eq_bind, Option.bind_some, Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    obtain ⟨hwf', -, hd⟩ := mkConst_spec hwf hdn hdus hmk
    exact put_ok hR hF hwf' (Kept.intern_grows (v := .e (.const nh ush)) hwf
      (by simp only [KidsOK, hdn, hdus, Option.isSome_some, and_self]) hmk) hd
  ·
    simp only at hg
    cases hg
    simp only [Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    obtain ⟨hwf', -, hd⟩ := mkBVar_spec hwf hmk
    exact put_ok hR hF hwf' (Kept.intern_grows (v := .e (.bvar a)) hwf trivial hmk) hd
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨t, ht, hg⟩ := hg
    cases hg
    obtain ⟨th, hth, hdt⟩ := rel_gE hR ht
    simp only [hth, Option.bind_eq_bind, Option.bind_some, Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    obtain ⟨hwf', -, hd⟩ := mkFVar_spec hC hwf hdt hmk
    exact put_ok hR hF hwf' (Kept.intern_grows (v := .e (.fvar a th)) hwf
      (by simp only [KidsOK, hdt, Option.isSome_some]) (mkFVar_ok hmk).2) hd
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨f, hf, x, hx, hg⟩ := hg
    cases hg
    obtain ⟨fh, hfh, hdf⟩ := rel_gE hR hf
    obtain ⟨xh, hxh, hdx⟩ := rel_gE hR hx
    simp only [hfh, hxh, Option.bind_eq_bind, Option.bind_some, Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    obtain ⟨hwf', -, hd⟩ := mkApp_spec hwf hdf hdx hmk
    exact put_ok hR hF hwf' (Kept.intern_grows (v := .e (.app fh xh)) hwf
      (by simp only [KidsOK, hdf, hdx, Option.isSome_some, and_self]) hmk) hd
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨t, ht, x, hx, hg⟩ := hg
    cases hg
    obtain ⟨th, hth, hdt⟩ := rel_gE hR ht
    obtain ⟨xh, hxh, hdx⟩ := rel_gE hR hx
    simp only [hth, hxh, Option.bind_eq_bind, Option.bind_some, Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    obtain ⟨hwf', -, hd⟩ := mkLam_spec hwf hdt hdx hmk
    exact put_ok hR hF hwf' (Kept.intern_grows (v := .e (.lam th xh)) hwf
      (by simp only [KidsOK, hdt, hdx, Option.isSome_some, and_self]) hmk) hd
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨t, ht, x, hx, hg⟩ := hg
    cases hg
    obtain ⟨th, hth, hdt⟩ := rel_gE hR ht
    obtain ⟨xh, hxh, hdx⟩ := rel_gE hR hx
    simp only [hth, hxh, Option.bind_eq_bind, Option.bind_some, Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    obtain ⟨hwf', -, hd⟩ := mkForallE_spec hwf hdt hdx hmk
    exact put_ok hR hF hwf' (Kept.intern_grows (v := .e (.forallE th xh)) hwf
      (by simp only [KidsOK, hdt, hdx, Option.isSome_some, and_self]) hmk) hd
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨v, hv, hg⟩ := hg
    cases hg
    obtain ⟨vh, hvh, hdv⟩ := rel_rd hR hv
    simp only [hvh, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hm
    subst hm
    exact ⟨hwf, Kept.Grows.refl _, upd_rel hR hdv, hF⟩
  ·
    simp only at hg
    cases hg
    cases hm
    exact ⟨hwf, Kept.Grows.refl _, upd_rel hR (v := .r a) rfl, hF⟩
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨n, hn, hg⟩ := hg
    obtain ⟨nh, hnh, hdn⟩ := rel_gN hR hn
    by_cases hb : b ≤ 255
    · simp only [hb, ↓reduceIte] at hg
      cases hg
      simp only [hnh, hb, ↓reduceIte, Option.bind_eq_bind, Option.bind_some,
        Option.some.injEq] at hm
      subst hm
      exact ⟨hwf, Kept.Grows.refl _, hR, ⟨hdn, rfl⟩, hF⟩
    · simp only [hb, ↓reduceIte] at hg
      cases hg
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨n, hn, e, he, hg⟩ := hg
    cases hg
    obtain ⟨nh, hnh, hdn⟩ := rel_gN hR hn
    obtain ⟨eh, heh, hde⟩ := rel_gE hR he
    simp only [hnh, heh, Option.bind_eq_bind, Option.bind_some, Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    obtain ⟨hwf', -, hd⟩ := mkProj_spec hwf hdn hde hmk
    exact put_ok hR hF hwf' (Kept.intern_grows (v := .e (.proj nh 0 eh)) hwf
      (by simp only [KidsOK, hdn, hde, Option.isSome_some, and_self]) hmk) hd
  ·
    simp only at hg
    cases hg
    simp only [Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    obtain ⟨hwf', -, hd⟩ := mkNatLit_spec hwf hmk
    exact put_ok hR hF hwf' (Kept.intern_grows (v := .e (.natLit (a + b))) hwf trivial hmk) hd
  ·
    cases hm

/-- **The run** (any word list, any string table). -/
theorem runSteps_spec {strs : List UInt8} :
    ∀ {ws : List Nat} {r r' : BiSt} {g g' : BG}, r.st.ctx = [] → r.st.WF → Rel r.st r.H g.H → FRel r.st r.flags g.flags →
      runSteps strs ws r = some r' → runG strs ws g = some g' →
      r'.st.WF ∧ Kept.Grows r.st r'.st ∧ Rel r'.st r'.H g'.H ∧ FRel r'.st r'.flags g'.flags := by
  intro ws
  induction ws with
  | nil =>
    intro r r' g g' hC hwf hR hF hm hg
    simp only [runSteps, Option.some.injEq] at hm
    simp only [runG, Option.some.injEq] at hg
    subst hm hg
    exact ⟨hwf, Kept.Grows.refl _, hR, hF⟩
  | cons w ws ih =>
    intro r r' g g' hC hwf hR hF hm hg
    simp only [runSteps, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
    simp only [runG, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨r1, hm1, hm2⟩ := hm
    obtain ⟨g1, hg1, hg2⟩ := hg
    obtain ⟨hwf1, hG1, hR1, hF1⟩ := stepH_spec hC hwf hR hF hm1 hg1
    obtain ⟨hwf2, hG2, hR2, hF2⟩ := ih (hG1.ext.ctx.trans hC) hwf1 hR1 hF1 hm2 hg2
    exact ⟨hwf2, hG1.trans hG2, hR2, hF2⟩

/-! ## The views agree -/

/-! ### One lemma per reader: a ghost read that succeeds is a model read whose handles decode to it -/

theorem rdS_rel {st : Store} {H : Nat → Option Handle} {G : Nat → Option BV} (hR : Rel st H G)
    {i : Nat} {v : BV} (h : rdS G i = some v) : ∃ x, rdS H i = some x ∧ Dec st x v := by
  unfold rdS at h ⊢
  by_cases hi : i < cBIH
  · simp only [hi, ite_true] at h ⊢; exact hR i v h
  · simp [hi] at h

theorem gN_rel {st : Store} {H : Nat → Option Handle} {G : Nat → Option BV} (hR : Rel st H G)
    {i : Nat} {n : Name} (h : gN G i = some n) : ∃ x, rdS H i = some x ∧ st.decodeN x = some n := by
  unfold gN at h
  split at h
  · rename_i x hx
    obtain ⟨y, hy, hd⟩ := rdS_rel hR hx
    simp only [Option.some.injEq] at h; subst h
    exact ⟨y, hy, hd⟩
  · simp at h

theorem gR_rel {st : Store} {H : Nat → Option Handle} {G : Nat → Option BV} (hR : Rel st H G)
    {i : Nat} {n : Nat} (h : gR G i = some n) : rdS H i = some n := by
  unfold gR at h
  split at h
  · rename_i x hx
    obtain ⟨y, hy, hd⟩ := rdS_rel hR hx
    simp only [Option.some.injEq] at h; subst h
    have : y = x := hd
    subst this; exact hy
  · simp at h

theorem gL_rel {st : Store} {H : Nat → Option Handle} {G : Nat → Option BV} (hR : Rel st H G)
    {i : Nat} {u : Level} (h : gL G i = some u) : ∃ x, rdS H i = some x ∧ st.decodeL x = some u := by
  unfold gL at h
  split at h
  · rename_i x hx
    obtain ⟨y, hy, hd⟩ := rdS_rel hR hx
    simp only [Option.some.injEq] at h; subst h
    exact ⟨y, hy, hd⟩
  · simp at h

theorem gE_rel {st : Store} {H : Nat → Option Handle} {G : Nat → Option BV} (hR : Rel st H G)
    {i : Nat} {e : Expr} (h : gE G i = some e) : ∃ x, rdS H i = some x ∧ st.decodeE x = some e := by
  unfold gE at h
  split at h
  · rename_i x hx
    obtain ⟨y, hy, hd⟩ := rdS_rel hR hx
    simp only [Option.some.injEq] at h; subst h
    exact ⟨y, hy, hd⟩
  · simp at h

theorem mapM_rel {α γ β : Type} {f : α → Option γ} {g : α → Option β} {d : γ → Option β}
    (hfg : ∀ a b, g a = some b → ∃ c, f a = some c ∧ d c = some b) :
    ∀ {l : List α} {bs : List β}, l.mapM g = some bs → ∃ cs, l.mapM f = some cs ∧ cs.mapM d = some bs
  | [], bs, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact ⟨[], rfl, rfl⟩
  | a :: l, bs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs', hbs', rfl⟩ := h
    obtain ⟨c, hc, hdc⟩ := hfg a b hb
    obtain ⟨cs, hcs, hdcs⟩ := mapM_rel hfg hbs'
    exact ⟨c :: cs, by simp [List.mapM_cons, hc, hcs], by simp [List.mapM_cons, hdc, hdcs]⟩

theorem rdList_relN {st : Store} {H : Nat → Option Handle} {G : Nat → Option BV} (hR : Rel st H G)
    {a k : Nat} {ns : List Name} (h : (List.range k).mapM (fun j => gN G (a + j)) = some ns) :
    ∃ hs, rdList H a k = some hs ∧ hs.mapM st.decodeN = some ns :=
  mapM_rel (f := fun j => rdS H (a + j)) (fun _ _ hb => gN_rel hR hb) h

theorem rdList_relL {st : Store} {H : Nat → Option Handle} {G : Nat → Option BV} (hR : Rel st H G)
    {a k : Nat} {us : List Level} (h : (List.range k).mapM (fun j => gL G (a + j)) = some us) :
    ∃ hs, rdList H a k = some hs ∧ hs.mapM st.decodeL = some us :=
  mapM_rel (f := fun j => rdS H (a + j)) (fun _ _ hb => gL_rel hR hb) h

theorem ruleH_rel {st : Store} {H : Nat → Option Handle} {G : Nat → Option BV} (hR : Rel st H G)
    {q : Nat} {rr : RecRule} (h : ruleG G q = some rr) :
    ∃ r, ruleH H q = some r ∧ st.decRule r = some rr := by
  unfold ruleG at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨c, hc, nf, hnf, fc, hfc, nl, hnl, h⟩ := h
  obtain ⟨c', hc', dc⟩ := gN_rel hR hc
  have hnf' := gR_rel hR hnf
  have hfc' := gR_rel hR hfc
  have hnl' := gR_rel hR hnl
  by_cases hle : nl ≤ 1
  case neg => rw [ite_eq_right hle] at h; simp at h
  rw [ite_eq_left hle] at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨lv, hlv, rhs, hrhs, h⟩ := h
  obtain ⟨lv', hlv', dlv⟩ := rdList_relL hR hlv
  obtain ⟨rhs', hrhs', drhs⟩ := gE_rel hR hrhs
  by_cases h0 : fc = 0
  · rw [ite_eq_left h0, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    subst h
    refine ⟨⟨c', nf, .plain, rhs'⟩, ?_, ?_⟩
    · simp [ruleH, hc', hnf', hfc', hnl', hle, hlv', hrhs', h0]
    · simp [decRule, dc, decFire, drhs]
  by_cases h2 : fc = 2
  · rw [ite_eq_right h0, ite_eq_left h2, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    subst h
    refine ⟨⟨c', nf, .levels lv', rhs'⟩, ?_, ?_⟩
    · simp [ruleH, hc', hnf', hfc', hnl', hle, hlv', hrhs', h2]
    · simp [decRule, dc, decFire, decLs, dlv, drhs]
  · rw [ite_eq_right h0, ite_eq_right h2] at h; simp at h

theorem recH_rel {st : Store} {H : Nat → Option Handle} {G : Nat → Option BV} (hR : Rel st H G)
    {b : Nat} {ci : ConstantInfo} (h : recG G b = some ci) :
    ∃ c, recH H b = some c ∧ st.decCI c = some ci := by
  unfold recG at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨kind, hk, nm, hnm, ty, hty, p, hp, h⟩ := h
  have hk' := gR_rel hR hk
  obtain ⟨nm', hnm', dnm⟩ := gN_rel hR hnm
  obtain ⟨ty', hty', dty⟩ := gE_rel hR hty
  have hp' := gR_rel hR hp
  by_cases hle : p ≤ 2
  case neg => rw [ite_eq_right hle] at h; simp at h
  rw [ite_eq_left hle] at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨lps, hlps, h⟩ := h
  obtain ⟨lps', hlps', dlps⟩ := rdList_relN hR hlps
  have dcv : st.decCV ⟨nm', lps', ty'⟩ = some ⟨nm, lps, ty⟩ := by
    simp [decCV, decNs, dnm, dlps, dty]
  by_cases h1 : kind = 1
  · rw [ite_eq_left h1] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨np, hnp, ni, hni, eta, heta, nz, hnz, fl, hfl, na, hna, h⟩ := h
    by_cases hna1 : na ≤ 1
    case neg => rw [ite_eq_right hna1] at h; simp at h
    rw [ite_eq_left hna1] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨all, hall, nc, hnc, h⟩ := h
    by_cases hnc1 : nc ≤ 1
    case neg => rw [ite_eq_right hnc1] at h; simp at h
    rw [ite_eq_left hnc1] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨ctors, hctors, h⟩ := h
    by_cases hc : eta ≤ 1 ∧ nz ≤ 1 ∧ fl = 0
    case neg => rw [ite_eq_right hc] at h; simp at h
    rw [ite_eq_left hc, Option.some.injEq] at h
    subst h
    obtain ⟨all', hall', dall⟩ := rdList_relN hR hall
    obtain ⟨ctors', hctors', dctors⟩ := rdList_relN hR hctors
    refine ⟨.indInfo ⟨nm', lps', ty'⟩ ⟨eta == 1, all', np, ni, ctors', nz == 1, none⟩, ?_, ?_⟩
    · simp [recH, hk', hnm', hty', hp', hle, hlps', h1, gR_rel hR hnp, gR_rel hR hni, gR_rel hR heta,
        gR_rel hR hnz, gR_rel hR hfl, gR_rel hR hna, hna1, hall', gR_rel hR hnc, hnc1, hctors', hc]
    · simp [decCI, dcv, decCaps, decNs, dall, dctors]
  by_cases h2 : kind = 2
  · rw [ite_eq_right h1, ite_eq_left h2] at h
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨np, hnp, nf, hnf, ind, hind, h⟩ := h
    subst h
    obtain ⟨ind', hind', dind⟩ := gN_rel hR hind
    refine ⟨.ctorInfo ⟨nm', lps', ty'⟩ np nf ind', ?_, ?_⟩
    · simp [recH, hk', hnm', hty', hp', hle, hlps', h2, gR_rel hR hnp, gR_rel hR hnf, hind']
    · simp [decCI, dcv, dind]
  by_cases h3 : kind = 3
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨mi, hmi, rp, hrp, k, hk3, nr, hnr, h⟩ := h
    by_cases hnr2 : nr ≤ 2
    case neg => rw [ite_eq_right hnr2] at h; simp at h
    rw [ite_eq_left hnr2] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨rules, hrules, h⟩ := h
    by_cases hk1 : k ≤ 1
    case neg => rw [ite_eq_right hk1] at h; simp at h
    rw [ite_eq_left hk1, Option.some.injEq] at h
    subst h
    obtain ⟨rules', hrules', drules⟩ :=
      mapM_rel (f := fun j => ruleH H (b + 10 + 8 * j)) (fun _ _ hb => ruleH_rel hR hb) hrules
    refine ⟨.recInfo ⟨nm', lps', ty'⟩ mi rp (k == 1) rules', ?_, ?_⟩
    · simp [recH, hk', hnm', hty', hp', hle, hlps', h3, gR_rel hR hmi, gR_rel hR hrp,
        gR_rel hR hk3, gR_rel hR hnr, hnr2, hrules', hk1]
    · simp [decCI, dcv, drules]
  by_cases h4 : kind = 4
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4, Option.some.injEq] at h
    subst h
    refine ⟨.axiomInfo ⟨nm', lps', ty'⟩, ?_, ?_⟩
    · simp [recH, hk', hnm', hty', hp', hle, hlps', h4]
    · simp [decCI, dcv]
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4] at h; simp at h

theorem certH_rel {st : Store} {H : Nat → Option Handle} {G : Nat → Option BV} (hR : Rel st H G)
    {b : Nat} {cs : List (List Expr × Expr)} (h : certG G b = some cs) :
    ∃ c, certH H b = some c ∧ c.mapM (decStmt st) = some cs := by
  unfold certG at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨n, hn, h⟩ := h
  have hn' := gR_rel hR hn
  by_cases h3 : n ≤ 3
  case neg => rw [ite_eq_right h3] at h; simp at h
  rw [ite_eq_left h3] at h
  unfold certH
  simp only [Option.bind_eq_bind, hn', Option.bind_some, ite_eq_left h3]
  refine mapM_rel ?_ h
  intro s p hp
  simp only [Option.bind_eq_some_iff] at hp
  obtain ⟨nh, hnh, h1, hh1, hp⟩ := hp
  have hnh' := gR_rel hR hnh
  obtain ⟨h1', hh1', dh1⟩ := gE_rel hR hh1
  by_cases e1 : nh = 1
  · rw [ite_eq_left e1] at hp
    simp only [Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hp
    obtain ⟨e, he, rfl⟩ := hp
    obtain ⟨e', he', de⟩ := gE_rel hR he
    refine ⟨([h1'], e'), ?_, ?_⟩
    · simp [hnh', hh1', e1, he']
    · simp [decStmt, opt2, dh1, de]
  by_cases e2 : nh = 2
  · rw [ite_eq_right e1, ite_eq_left e2] at hp
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.bind_some, Option.some.injEq] at hp
    obtain ⟨h2, hh2, e, he, rfl⟩ := hp
    obtain ⟨h2', hh2', dh2⟩ := gE_rel hR hh2
    obtain ⟨e', he', de⟩ := gE_rel hR he
    refine ⟨([h1', h2'], e'), ?_, ?_⟩
    · simp [hnh', hh1', e2, hh2', he']
    · simp [decStmt, opt2, dh1, dh2, de]
  · rw [ite_eq_right e1, ite_eq_right e2] at hp; simp at hp

theorem recsH_rel {st : Store} {H : Nat → Option Handle} {G : Nat → Option BV} (hR : Rel st H G)
    {r n : Nat} {l : List ConstantInfo} (h : recsG G r n = some l) :
    ∃ cs, recsH H r n = some cs ∧ cs.mapM st.decCI = some l :=
  mapM_rel (f := fun j => recH H (recBase (r + j))) (fun _ _ hb => recH_rel hR hb) h

theorem blocksH_rel {st : Store} {H : Nat → Option Handle} {G : Nat → Option BV} (hR : Rel st H G) :
    ∀ {r : Nat} {ns : List Nat} {bs : List (List ConstantInfo)}, blocksG G r ns = some bs →
      ∃ cs, blocksH H r ns = some cs ∧ cs.mapM (·.mapM st.decCI) = some bs
  | r, [], bs, h => by
    simp only [blocksG, Option.some.injEq] at h
    subst h; exact ⟨[], by simp [blocksH], rfl⟩
  | r, n :: ns, bs, h => by
    simp only [blocksG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs', hbs', rfl⟩ := h
    obtain ⟨c, hc, dc⟩ := recsH_rel hR hb
    obtain ⟨cs, hcs, dcs⟩ := blocksH_rel hR hbs'
    exact ⟨c :: cs, by simp [blocksH, hc, hcs], by simp [List.mapM_cons, dc, dcs]⟩

/-- **A well-known name's handle is its slot**: `namesH` reads `k` at `k.idx`. -/
theorem namesH_get {H : Nat → Option Handle} {k : WkN} {h : Handle} (hs : H k.idx = some h) :
    (⟨namesH H⟩ : Wk).get k = h := by
  have hk : k.idx < WkN.idxBound := wkN_idx_lt k
  simp only [Wk.get, namesH, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_range hk, hs, Option.map_some, Option.getD_some]

/-- A slot that a bounded read gives is written, and lies in the table. -/
theorem rdS_some {α : Type} {H : Nat → Option α} {i : Nat} {v : α} (h : rdS H i = some v) :
    i < cBIH ∧ H i = some v := by
  unfold rdS at h
  by_cases hi : i < cBIH
  · rw [ite_eq_left hi] at h; exact ⟨hi, h⟩
  · rw [ite_eq_right hi] at h; cases h

/-- A `mapM` in `Option` that succeeds gives a value at every member. -/
theorem mapM_value_of_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ a ∈ l, ∃ b, f a = some b
  | [], _, _, _, ha => by cases ha
  | x :: l, r, h, a, ha => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, r', hr, -⟩ := h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨b, hb⟩
    · exact mapM_value_of_mem hr a ha

/-- **`wkOfH` reads every well-known name from its slot**: the slot `k.idx` of H holds the name's handle. -/
theorem wkOfH_slot {H : Nat → Option Handle} {wk : WK} (h : wkOfH H = some wk) (k : WkN) :
    k.idx < cBIH ∧ H k.idx = some (wk.names.get k) := by
  unfold wkOfH at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨names, hn, -, -, -, -, -, -, -, -, -, -, rfl⟩ := h
  obtain ⟨b, hb⟩ := mapM_value_of_mem hn k (wkN_mem_all k)
  obtain ⟨hk, hs⟩ := rdS_some hb
  exact ⟨hk, by rw [hs]; exact congrArg some (namesH_get hs).symm⟩

/-- A `mapM` in `Option` that gives `l.map g` gives `g a` at every member `a`. -/
theorem mapM_map_mem {α β : Type} {f : α → Option β} {g : α → β} :
    ∀ {l : List α}, l.mapM f = some (l.map g) → ∀ a ∈ l, f a = some (g a)
  | [], _, _, ha => by cases ha
  | x :: l, h, a, ha => by
    simp only [List.mapM_cons, List.map_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, List.cons.injEq] at h
    obtain ⟨b, hb, r', hr, rfl, rfl⟩ := h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hb
    · exact mapM_map_mem hr a ha

/-- **The names part of the view gives M4a's `WkOK`**: every slot `k.idx` decodes to `k.name`. -/
theorem wkOK_namesH {st : Store} {H : Nat → Option Handle} {G : Nat → Option BV} (hR : Rel st H G)
    (hG : (WkN.all.mapM fun k => gN G k.idx) = some (WkN.all.map (·.name))) : WkOK st ⟨namesH H⟩ := by
  intro k
  obtain ⟨h, hh, hd⟩ := gN_rel hR (mapM_map_mem hG k (wkN_mem_all k))
  rw [namesH_get (rdS_some hh).2]
  exact hd

/-- **The `WK` view**: where the ghost view is defined, the model's view is, and decodes to it. -/
theorem wkOfH_spec {st : Store} {H : Nat → Option Handle} {G : Nat → Option BV} {v : WKV}
    (hR : Rel st H G) (hv : wkG G = some v) (hn : v.names = WkN.all.map (·.name)) :
    ∃ wk, wkOfH H = some wk ∧ WkOK st wk.names ∧
      st.decodeN wk.nAnon = some v.anon ∧ st.decodeL wk.lZero = some v.lzero ∧
      wk.basis.mapM (·.mapM st.decCI) = some v.basis ∧ wk.quotLifted.mapM st.decCI = some v.quotLifted ∧
      wk.certs.mapM (·.mapM (decStmt st)) = some v.certs := by
  unfold wkG at hv
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
  obtain ⟨names, hnames, nA, hnA, lZ, hlZ, bs, hbs, ql, hql, cs, hcs, rfl⟩ := hv
  obtain ⟨names', hnames', -⟩ :=
    mapM_rel (f := fun k : WkN => rdS H k.idx) (d := st.decodeN) (fun _ _ hb => gN_rel hR hb) hnames
  obtain ⟨nA', hnA', dnA⟩ := gN_rel hR hnA
  obtain ⟨lZ', hlZ', dlZ⟩ := gL_rel hR hlZ
  obtain ⟨bs', hbs', dbs⟩ := blocksH_rel hR hbs
  obtain ⟨ql', hql', dql⟩ := recsH_rel hR hql
  obtain ⟨cs', hcs', dcs⟩ :=
    mapM_rel (f := fun c => certH H (certBase c)) (fun _ _ hb => certH_rel hR hb) hcs
  refine ⟨⟨⟨namesH H⟩, nA', lZ', bs', ql', cs'⟩, ?_, ?_, dnA, dlZ, dbs, dql, dcs⟩
  · simp [wkOfH, hnames', hnA', hlZ', hbs', hql', hcs']
  · exact wkOK_namesH hR (hnames.trans (congrArg some hn))

/-! ## Flags -/

/-- **The FLAG lists answer the same**: the newest entry on a node and on its name. -/
theorem flagT_spec {st : Store} (hwf : st.WF) {fs : List (Handle × Nat)} {gs : List (Name × Nat)}
    (hF : FRel st fs gs) {h : Handle} {n : Name} (hn : st.decodeN h = some n) :
    flagT fs h = flagG gs n := by
  induction fs generalizing gs with
  | nil =>
    cases gs with
    | nil => rfl
    | cons q qs => exact hF.elim
  | cons p ps ih =>
    cases gs with
    | nil => exact hF.elim
    | cons q qs =>
      obtain ⟨⟨hd, hb⟩, hF'⟩ := hF
      have key : (p.1 == h) = (q.1 == n) := by
        by_cases hp : p.1 = h
        · have hq : q.1 = n := by
            rw [hp, hn] at hd
            exact (Option.some.inj hd).symm
          simp [hp, hq]
        · have hq : q.1 ≠ n := fun hq => hp (decodeN_inj hwf (hq ▸ hd) hn)
          rw [beq_false_of_ne hp, beq_false_of_ne hq]
      unfold flagT flagG
      rw [List.find?_cons, List.find?_cons, key]
      cases hc : (q.1 == n)
      · exact ih hF'
      · exact hb

/-- The ghost flags' facts give con-leche's flag for every name. -/
theorem flagG_eq {gs : List (Name × Nat)} (hf : flagFacts gs = true) (n : Name) :
    flagG gs n = flagOfW n := by
  unfold flagFacts at hf
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true, List.any_eq_true] at hf
  obtain ⟨h1, h2⟩ := hf
  cases hfind : gs.find? (·.1 == n) with
  | some p =>
    have hp := List.mem_of_find?_eq_some hfind
    have hpn : p.1 = n := by simpa using List.find?_some hfind
    have := h1 p hp
    rw [hpn] at this; exact this
  | none =>
    simp only [flagG, hfind]
    unfold flagOfW
    cases hk : WkN.all.find? (fun k => k.name == n) with
    | none => rfl
    | some k =>
      have hkm := List.mem_of_find?_eq_some hk
      have hkn : k.name = n := by simpa using List.find?_some hk
      rcases h2 k hkm with h0 | ⟨q, hq, hqn⟩
      · simp [h0]
      · exfalso
        have := List.find?_eq_none.1 hfind q hq
        simp_all

/-- `flagOfW` is M6's `nameFlag` at a handle of the name. -/
theorem nameFlag_eq_flagOfW {st : Store} (hwf : st.WF) {wk : WK} (hk : WkOK st wk.names) {h : Handle}
    {n : Name} (hn : st.decodeN h = some n) : (nameFlag wk h).toNat = flagOfW n := by
  unfold nameFlag flagOfW
  rw [find?_wk_get_eq hwf hk hn WkN.all]
  cases WkN.all.find? (fun k => k.name == n) <;> rfl

/-- A `mapM` in `Option`, read at an index. -/
theorem mapM_getElem? {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β} {i : Nat} {a : α}, l.mapM f = some r → l[i]? = some a →
      ∃ b, f a = some b ∧ r[i]? = some b
  | [], r, i, a, _, hi => by simp at hi
  | x :: l, r, i, a, h, hi => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, r', hr, rfl⟩ := h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact ⟨b, hb, rfl⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi ⊢
      exact mapM_getElem? hr hi

/-! ## THE LINK -/

theorem biInitT_spec {st st' : Store} {o : BiOut} (hctx : st.ctx = []) (hwf : st.WF) (h : biInitT st = some (o, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ WKOK st' o.wk ∧
      ∀ {hn : Handle} {n : Name}, st'.decodeN hn = some n →
        flagT o.flags hn = (nameFlag o.wk hn).toNat ∧ nameFlag o.wk hn = flagOf n := by
  unfold biInitT at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨r, hr, wk, hwk, rfl, rfl⟩ := h
  have hT := biTable_ok
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hT
  obtain ⟨g, hg, v, hv, rfl, hff⟩ := hT
  obtain ⟨w1, x1, hR, hF⟩ := runSteps_spec (r := ⟨st, emptyH, []⟩) (g := ⟨emptyG, []⟩) hctx hwf (rel_empty st) (by simp [FRel]) hr hg
  obtain ⟨wk', hwk', hn, ha, hl, hb, hq, hc⟩ := wkOfH_spec hR hv rfl
  rw [hwk] at hwk'
  cases hwk'
  have hok : WKOK r.st wk := ⟨hn, ha, hl, x1.ext.ctx.trans hctx, hb, hq, hc⟩
  refine ⟨w1, x1, hok, fun {hn n} hdn => ⟨?_, nameFlag_spec w1 hok hdn⟩⟩
  rw [flagT_spec w1 hF hdn, flagG_eq hff, nameFlag_eq_flagOfW w1 hok.names hdn]

end ConLecheX86.Link
