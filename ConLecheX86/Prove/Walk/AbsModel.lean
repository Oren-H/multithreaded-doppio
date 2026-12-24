import ConLecheX86.Prove.Walk.LiftModel
import ConLecheX86.M3a.Abstract
import ConLecheX86.M3k.ContextRen

namespace ConLecheX86.Prove.Walk

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

/-! ## The fvar cutoff is kept by a larger store -/

theorem hasFV_ext {st st' : Store} (hx : Ext st st') {x : Handle} {v : NodeE} (hv : st.viewE? x = some v) :
    st'.hasFV x = st.hasFV x := by
  simp only [Store.hasFV]; rw [hdrD_ext hx hv]

theorem fvCut_ext {st st' : Store} (hx : Ext st st') {x : Handle} {v : NodeE} (hv : st.viewE? x = some v) :
    fvCut st' x = fvCut st x := by
  simp only [fvCut, hasFV_ext hx hv]

theorem absCut_ext {st st' : Store} (hwf : st.WF) (hx : Ext st st') {x : Handle} {v : NodeE} (hv : st.viewE? x = some v)
    (hd : (st.decodeE x).isSome) (d : Nat) : absCut st' d x = absCut st d x := by
  obtain ⟨E₀, hE₀⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨E, hE⟩ := ConLecheX86.Link.decodeE_some (G := st.ctx) hwf hE₀ []
  have hE' := decodeE_ext (hx.withCtx []) hE
  simp only [Store.withCtx] at hE hE'
  have hf : fvrOf st' x = fvrOf st x := by unfold fvrOf; simp only [hE, hE']
  simp only [absCut, hf, fvCut_ext hx hv]

/-! ## Stable memos, for any memo-free walk -/

/-- A memo-free walk on stores with its fixed parameters applied: handle, cursor, store. -/
abbrev SWalk := Handle → Nat → Store → Option (Handle × Store)

/-- A memo entry `(h, c) ↦ r` is STABLE at `st` for the walk `W`: `W` from `st` returns `r` and leaves `st`. -/
def StableW (W : SWalk) (st : Store) (h : Handle) (c : Nat) (r : Handle) : Prop :=
  W h c st = some (r, st)

/-- Every entry of a walk state's memo is stable at its store. -/
def MValidW (W : SWalk) (s : WS) : Prop :=
  ∀ h c r, s.memo[(h, c)]? = some r → StableW W s.st h c r

/-- The step `o` gives `W`'s answer `l`, and its memo stays stable. -/
def PolOKW (W : SWalk) (o : Option (Handle × WS)) (l : Option (Handle × Store)) : Prop :=
  hsOf o = l ∧ ∀ r s', o = some (r, s') → MValidW W s'

/-- The run facts of a memo-free walk that the memo argument uses. -/
structure WalkFacts (W : SWalk) : Prop where
  /-- A run keeps `WF`, grows the store, and its result decodes. -/
  grows : ∀ (h : Handle) (c : Nat) (st : Store) (r : Handle) (st1 : Store),
    st.WF → (st.decodeE h).isSome → W h c st = some (r, st1) → GrowsTo st r st1
  /-- A run that succeeded succeeds again, unchanged, on every larger well-formed store. -/
  rewalk : ∀ (h : Handle) (c : Nat) (st : Store) (r : Handle) (st1 : Store),
    st.WF → (st.decodeE h).isSome → W h c st = some (r, st1) →
    ∀ st2 : Store, Ext st1 st2 → st2.WF → W h c st2 = some (r, st2)
  /-- A run that succeeded starts at a node. -/
  start : ∀ (h : Handle) (c : Nat) (st : Store) (p : Handle × Store),
    st.WF → W h c st = some p → (st.decodeE h).isSome

/-- A run's own result is stable at every well-formed store at least as large as its final store. -/
theorem StableW.of_run {W : SWalk} (F : WalkFacts W) {h : Handle} {c : Nat} {st : Store} {r : Handle}
    {st1 : Store} (hwf : st.WF) (hd : (st.decodeE h).isSome) (hrun : W h c st = some (r, st1))
    {st2 : Store} (hx : Ext st1 st2) (hwf2 : st2.WF) : StableW W st2 h c r :=
  F.rewalk h c st r st1 hwf hd hrun st2 hx hwf2

/-- A stable entry stays stable as the store grows. -/
theorem StableW.mono {W : SWalk} (F : WalkFacts W) {st : Store} {h : Handle} {c : Nat} {r : Handle}
    (hs : StableW W st h c r) (hwf : st.WF) {st2 : Store} (hx : Ext st st2) (hwf2 : st2.WF) :
    StableW W st2 h c r :=
  F.rewalk h c st r st hwf (F.start h c st (r, st) hwf hs) hs st2 hx hwf2

theorem MValidW.mono {W : SWalk} (F : WalkFacts W) {s : WS} (hm : MValidW W s) (hwf : s.st.WF) {st2 : Store}
    (hx : Ext s.st st2) (hwf2 : st2.WF) : MValidW W { s with st := st2 } :=
  fun h c r he => StableW.mono F (hm h c r he) hwf hx hwf2

theorem MValidW.empty (W : SWalk) (st : Store) : MValidW W { st := st } := by
  intro h c r he; simp at he

theorem PolOKW.none_iff {W : SWalk} {o : Option (Handle × WS)} {l : Option (Handle × Store)}
    (h : PolOKW W o l) : o = none → l = none := by
  intro ho; rw [← h.1, ho]; rfl

theorem PolOKW.some_eq {W : SWalk} {o : Option (Handle × WS)} {l : Option (Handle × Store)}
    (h : PolOKW W o l) {r : Handle} {s' : WS} (ho : o = some (r, s')) : l = some (r, s'.st) ∧ MValidW W s' :=
  ⟨by rw [← h.1, ho]; rfl, h.2 r s' ho⟩

/-- The memo step: a hit is stable, a miss records a stable entry. -/
theorem withMemo_polW {W : SWalk} (F : WalkFacts W) {p : MemoPolicy} {h : Handle} {c : Nat} {s : WS}
    {body : WS → Option (Handle × WS)} (hwf : s.st.WF) (hd : (s.st.decodeE h).isSome) (hm : MValidW W s)
    (hb : PolOKW W (body s) (W h c s.st)) :
    PolOKW W (withMemo p h c s body) (W h c s.st) := by
  unfold withMemo
  split
  · cases hmem : s.memo[(h, c)]? with
    | some r =>
      simp only
      exact ⟨by rw [hm h c r hmem]; rfl, fun r' s' he => by cases he; exact hm⟩
    | none =>
      simp only
      cases hbody : body s with
      | none => exact ⟨by rw [← hb.1, hbody], fun _ _ he => nomatch he⟩
      | some q =>
        obtain ⟨r, s'⟩ := q
        simp only
        obtain ⟨hl, hm'⟩ := PolOKW.some_eq hb hbody
        refine ⟨by rw [hl]; rfl, fun r' s'' he => ?_⟩
        cases he
        have hg := F.grows h c s.st r s'.st hwf hd hl
        intro h' c' r' hk
        simp only [WS.record, Std.HashMap.getElem?_insert] at hk ⊢
        split at hk
        · rename_i heq
          simp only [beq_iff_eq, Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          cases hk
          exact StableW.of_run F hwf hd hl (Ext.refl _) hg.1
        · exact hm' h' c' r' hk
  · exact hb

/-! ## `abstract1`: the memo-free walk -/

/-! ### `aw1` keeps `WF`, grows the store, and its result decodes -/

/-! ### The top: `abs1W` does not depend on the memo policy -/

/-! ## `abstractRange`: the memo-free walk -/

/-! ### The top: `absRangeW` does not depend on the memo policy -/

end ConLecheX86.Prove.Walk
