import ConLecheX86.F2.Prove.F7.SlcModel
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.M1.Link

namespace ConLecheX86.F2.Prove.F7.Slc

open ConLecheX86.Model

open ConLeche ConLecheX86.Model.Store ConLecheX86.Link

/-! ## Intern hits on the store -/

/-- Under `WF`, interning (find first, `intern2`) a node that is already in the store returns its handle, store
unchanged. -/
theorem intern_hit {st : Store} (hwf : st.WF) {h : Handle} {v : Node} (hn : st.node? h = some v) :
    st.intern2 v = some (h, st) := by
  unfold Store.intern2
  rw [(hwf.index v h).mpr hn]

/-- Interning a name that decodes at `h` returns `h`, store unchanged. -/
theorem internName_hit {st : Store} (hwf : st.WF) :
    ∀ {n : Name} {h : Handle}, st.decodeN h = some n → Red.internNameF2 st n = some (h, st) := by
  intro n
  induction n with
  | anonymous =>
    intro h hd
    have hv : st.viewN? h = some .anonymous := decodeN_inv hd
    exact intern_hit hwf (node?_of_viewN hv)
  | str p x ih =>
    intro h hd
    obtain ⟨ph, xh, hv, -, -, hp, hx⟩ := decodeN_inv hd
    have hxs : st.internS2 x = some (xh, st) := intern_hit hwf (node?_of_viewS hx)
    have hns : st.mkNStr2 ph xh = some (h, st) := intern_hit hwf (node?_of_viewN hv)
    simp [Red.internNameF2, Red.internName._fF2, ih hp, hxs, hns]
  | num p k ih =>
    intro h hd
    obtain ⟨ph, hv, -, hp⟩ := decodeN_inv hd
    have hns : st.mkNNum2 ph k = some (h, st) := intern_hit hwf (node?_of_viewN hv)
    simp [Red.internNameF2, Red.internName._fF2, ih hp, hns]

/-- A level-list decode to `[]` is the empty list of handles. -/
theorem decodeLList_eq_nil {st : Store} {hs : List Handle} (hd : st.decodeLList hs = some []) :
    hs = [] := by
  cases hs with
  | nil => rfl
  | cons u t => simp [Store.decodeLList, opt2_eq_some] at hd

/-- A level-list decode to `[u]` is one handle that decodes to `u`. -/
theorem decodeLList_eq_single {st : Store} {hs : List Handle} {u : Level}
    (hd : st.decodeLList hs = some [u]) : ∃ z, st.decodeL z = some u ∧ hs = [z] := by
  cases hs with
  | nil => simp [Store.decodeLList] at hd
  | cons z t =>
    simp only [Store.decodeLList, opt2_eq_some] at hd
    obtain ⟨x, y, hx, hy, hc⟩ := hd
    simp only [List.cons.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨z, hx, by rw [decodeLList_eq_nil hy]⟩

/-! ## The monad -/

theorem run_bind_eq {α β : Type} {x : RM α} {f : α → RM β} {s s' : RState} {a : α}
    {r : Except Stop (β × RState)} (hx : x.run s = .ok (a, s')) (hr : (f a).run s' = r) :
    (x >>= f).run s = r := by
  rw [StateT.run_bind, hx]
  exact hr

theorem runW_run {α : Type} {f : Store → Option (α × Store)} {s : RState} {a : α} {st' : Store}
    (hf : f s.store = some (a, st')) : (Red.runW f).run s = .ok (a, { s with store := st' }) := by
  unfold Red.runW
  simp [StateT.run, hf, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.pure, Except.pure, Except.bind, set, StateT.set, MonadStateOf.set]

theorem runW_hit {α : Type} {f : Store → Option (α × Store)} {s : RState} {a : α}
    (hf : f s.store = some (a, s.store)) : (Red.runW f).run s = .ok (a, s) :=
  runW_run hf

/-! ## Hits in the monad -/

theorem mkE_hit {s : RState} (hwf : s.store.WF) {v : NodeE} {h : Handle}
    (hn : s.store.node? h = some (.e v)) : (Red.mkEF2 v).run s = .ok (h, s) :=
  runW_hit (f := fun st => st.internE2 v) (intern_hit hwf hn)

theorem mkApp_hit {s : RState} (hwf : s.store.WF) {f a h : Handle} {ef ea : Expr}
    (hf : s.store.decodeE f = some ef) (ha : s.store.decodeE a = some ea)
    (hh : s.store.decodeE h = some (.app ef ea)) : (Red.mkAppF2 f a).run s = .ok (h, s) := by
  obtain ⟨f', a', hv, -, -, hf', ha'⟩ := decodeE_app_inv hh
  have e1 : f' = f := decodeE_inj hwf hf' hf
  have e2 : a' = a := decodeE_inj hwf ha' ha
  subst e1 e2
  exact mkE_hit hwf (node?_of_viewE hv)

/-- **`nameH_hit`:** in a reducer state whose store is `WF`, `Red.nameHF2 nm` at a name that decodes
at `h` returns `h` and leaves the state unchanged. -/
theorem nameH_hit (s : RState) (nm : ConLeche.Name) (h : Handle) (hwf : s.store.WF)
    (hd : s.store.decodeN h = some nm) : StateT.run (Red.nameHF2 nm) s = Except.ok (h, s) :=
  runW_hit (f := fun st => Red.internNameF2 st nm) (internName_hit hwf hd)

theorem nameH_hit' {s : RState} (hwf : s.store.WF) {n : Name} {h : Handle}
    (hd : s.store.decodeN h = some n) : (Red.nameHF2 n).run s = .ok (h, s) :=
  nameH_hit s n h hwf hd

theorem mkLs_hit {s : RState} (hwf : s.store.WF) {us : List Handle} {h : Handle}
    (hv : s.store.viewLs? h = some us) : (Red.mkLsF2 us).run s = .ok (h, s) :=
  runW_hit (f := fun st => st.internLs2 us) (intern_hit hwf (node?_of_viewLs hv))

theorem const0_hit {s : RState} (hwf : s.store.WF) {n : Name} {h : Handle}
    (hd : s.store.decodeE h = some (.const n [])) : (Red.const0F2 n).run s = .ok (h, s) := by
  obtain ⟨nh, ush, hv, -, -, hn, hus⟩ := decodeE_const_inv hd
  obtain ⟨hs, hvs, -, hdl⟩ := decodeLs_inv hus
  have e0 : hs = [] := decodeLList_eq_nil hdl
  subst e0
  unfold Red.const0F2 Red.lsNilF2
  refine run_bind_eq (nameH_hit' hwf hn) ?_
  refine run_bind_eq (mkLs_hit hwf hvs) ?_
  exact mkE_hit hwf (node?_of_viewE hv)

theorem constZ_hit {s : RState} (hwf : s.store.WF) {n : Name} {h : Handle}
    (hd : s.store.decodeE h = some (.const n [.zero])) : (Red.constZF2 n).run s = .ok (h, s) := by
  obtain ⟨nh, ush, hv, -, -, hn, hus⟩ := decodeE_const_inv hd
  obtain ⟨hs, hvs, -, hdl⟩ := decodeLs_inv hus
  obtain ⟨z, hz, e0⟩ := decodeLList_eq_single hdl
  subst e0
  have hzv : s.store.viewL? z = some .zero := decodeL_inv hz
  unfold Red.constZF2
  refine run_bind_eq (runW_hit (f := fun st => st.mkLZero2) (intern_hit hwf (node?_of_viewL hzv))) ?_
  refine run_bind_eq (nameH_hit' hwf hn) ?_
  refine run_bind_eq (mkLs_hit hwf hvs) ?_
  exact mkE_hit hwf (node?_of_viewE hv)

/-! ## The fold -/

/-- A code point's literal is not a chunk: the chunk maker's store function is the find-first intern. -/
theorem mkNatLitC2_char (st : Store) (c : Char) :
    st.mkNatLitC2 c.toNat = st.internE2 (.natLit c.toNat) := by
  have hc : c.toNat < 2 ^ 64 := by
    have := c.val.toNat_lt
    simp only [Char.toNat] at *
    omega
  unfold Store.mkNatLitC2 Store.internEC2 Store.internE2
  exact internC2_fixed (by simp [Node.chunk2]; omega)

/-- `foldS` keeps `WF`, only grows the store, and ends on a handle that decodes. -/
theorem foldS_grows {ofNat consCh : Handle} :
    ∀ (l : List Char) {e e' : Handle} {st st' : Store} {Eo Ec E : Expr}, st.WF →
      st.decodeE ofNat = some Eo → st.decodeE consCh = some Ec → st.decodeE e = some E →
      foldS ofNat consCh l e st = some (e', st') →
      st'.WF ∧ Ext st st' ∧ ∃ E', st'.decodeE e' = some E' := by
  intro l
  induction l with
  | nil =>
    intro e e' st st' Eo Ec E hwf _ _ he h
    simp only [foldS, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hwf, Ext.refl _, E, he⟩
  | cons c l ih =>
    intro e e' st st' Eo Ec E hwf hof hcc he h
    simp only [foldS] at h
    split at h
    · cases h
    · rename_i e1 st1 h1
      obtain ⟨hwf1, hx1, E1, he1⟩ := ih hwf hof hcc he h1
      unfold stepS at h
      split at h
      · cases h
      rename_i l st2 h2
      obtain ⟨hwf2, hx2, hl⟩ := mkNatLitC2_spec hwf1 h2
      split at h
      · cases h
      rename_i xh st3 h3
      obtain ⟨hwf3, hx3, hxd⟩ := mkApp2_spec hwf2 (decodeE_ext hx2 (decodeE_ext hx1 hof)) hl h3
      split at h
      · cases h
      rename_i ah st4 h4
      obtain ⟨hwf4, hx4, had⟩ :=
        mkApp2_spec hwf3 (decodeE_ext hx3 (decodeE_ext hx2 (decodeE_ext hx1 hcc))) hxd h4
      obtain ⟨hwf5, hx5, hed⟩ :=
        mkApp2_spec hwf4 had (decodeE_ext hx4 (decodeE_ext hx3 (decodeE_ext hx2 he1))) h
      exact ⟨hwf5, hx1.trans (hx2.trans (hx3.trans (hx4.trans hx5))), _, hed⟩

/-- The model's fold over the characters runs as `foldS` on the store (no other field changes). -/
theorem fold_run (ofNat consCh nilE : Handle) (s : RState) :
    ∀ (l : List Char) {e : Handle} {st' : Store},
      foldS ofNat consCh l nilE s.store = some (e, st') →
      (l.foldrM (init := nilE) fun (c : Char) (e : Handle) => do
          let l ← Red.mkEF2 (.natLit c.toNat)
          let x ← Red.mkAppF2 ofNat l
          let a ← Red.mkAppF2 consCh x
          Red.mkAppF2 a e).run s = .ok (e, { s with store := st' }) := by
  intro l
  induction l with
  | nil =>
    intro e st' h
    simp only [foldS, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [List.foldrM_nil]
    rfl
  | cons c l ih =>
    intro e st' h
    simp only [foldS] at h
    split at h
    · cases h
    · rename_i e1 st1 h1
      rw [List.foldrM_cons]
      refine run_bind_eq (ih h1) ?_
      unfold stepS at h
      split at h
      · cases h
      rename_i lh st2 h2
      rw [mkNatLitC2_char] at h2
      split at h
      · cases h
      rename_i xh st3 h3
      split at h
      · cases h
      rename_i ah st4 h4
      refine run_bind_eq (runW_run (f := fun st => st.internE2 (.natLit c.toNat)) h2) ?_
      refine run_bind_eq (runW_run (f := fun st => st.internE2 (.app ofNat lh)) h3) ?_
      refine run_bind_eq (runW_run (f := fun st => st.internE2 (.app consCh xh)) h4) ?_
      exact runW_run (f := fun st => st.internE2 (.app ah e1)) h

/-! ## The bridge -/

/-- **`strLitS` is the model's `Red.strLitToCtorF2`**: from a `WF` store in which the four constants decode, the
store-level run and the model's run return the same handle and the same store. -/
theorem strLitToCtor_eq {s : RState} {x : String} {ofNat consCh nilE ofList h : Handle} {st' : Store}
    (hwf : s.store.WF)
    (hof : s.store.decodeE ofNat = some (.const charOfNatName []))
    (hcc : s.store.decodeE consCh = some (.app (.const listConsName [.zero]) (.const charName [])))
    (hnil : s.store.decodeE nilE = some (.app (.const listNilName [.zero]) (.const charName [])))
    (hol : s.store.decodeE ofList = some (.const stringOfListName []))
    (hs : strLitS ofNat consCh nilE ofList x s.store = some (h, st')) :
    (Red.strLitToCtorF2 x).run s = .ok (h, { s with store := st' }) := by
  obtain ⟨fc, ac, -, -, -, hfc, hac⟩ := decodeE_app_inv hcc
  obtain ⟨fn, an, -, -, -, hfn, han⟩ := decodeE_app_inv hnil
  unfold strLitS at hs
  split at hs
  · cases hs
  rename_i e st1 hfold
  obtain ⟨hwf1, hx1, -⟩ := foldS_grows x.toList hwf hof hcc hnil hfold
  unfold Red.strLitToCtorF2
  refine run_bind_eq (constZ_hit hwf hfc) ?_
  refine run_bind_eq (const0_hit hwf hac) ?_
  refine run_bind_eq (const0_hit hwf hof) ?_
  refine run_bind_eq (constZ_hit hwf hfn) ?_
  refine run_bind_eq (mkApp_hit hwf hfn hac hnil) ?_
  refine run_bind_eq (mkApp_hit hwf hfc hac hcc) ?_
  refine run_bind_eq (fold_run ofNat consCh nilE s x.toList hfold) ?_
  refine run_bind_eq (const0_hit (s := { s with store := st1 }) hwf1 (decodeE_ext hx1 hol)) ?_
  exact runW_run (f := fun st => st.internE2 (.app ofList e)) hs

end ConLecheX86.F2.Prove.F7.Slc
