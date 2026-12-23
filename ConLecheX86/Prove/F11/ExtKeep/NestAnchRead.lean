import ConLecheX86.Prove.F11.ExtKeep.Replace
import ConLecheX86.Prove.F11.ExtKeep.NestWalk
import ConLecheX86.Prove.F11.Blk.IndRuleCtorSrc

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.ExtKeep.NestAnchRead

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.ExtKeep
open ConLecheX86.Prove.F11.ExtKeep.DKA
open scoped ConLecheX86.Prove.F11.ExtKeep.DKA
open ConLecheX86.Prove.F11.ExtKeep.Replace
open scoped ConLecheX86.Prove.F11.ExtKeep.Replace
open ConLecheX86.Prove.F11.ExtKeep.NestWalk
open scoped ConLecheX86.Prove.F11.ExtKeep.NestWalk

variable (T : TierI)

/-! ## 0. `LiveE`, and the two ways to get it -/

/-- A live handle stays live in every later store. -/
theorem liveE_ext {st st' : Store} (hx : Store.Ext st st') {h : Handle}
    (hl : LiveE st h) : LiveE st' h := by
  unfold LiveE Store.viewE? at hl ⊢
  cases hn : st.node? h with
  | none => rw [hn] at hl; simp at hl
  | some w =>
    rw [hn] at hl
    cases w with
    | e x => rw [hx.node? hn]; exact hl
    | l _ => simp at hl
    | ls _ => simp at hl
    | n _ => simp at hl
    | s _ => simp at hl
    | bs _ => simp at hl

/-- A live handle stays live along one step of the relation layer 1 carries. -/
theorem liveE_extTop {st st' : Store} (hx : ExtTop st st') (hok : StOK st) {h : Handle}
    (hl : LiveE st h) : LiveE st' h :=
  liveE_ext (hx hok).2 hl

/-- A handle the store VIEWS is live. -/
theorem liveE_of_view {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    LiveE st h := by
  unfold LiveE; rw [hv]; rfl

/-- A handle whose node is an expression node is live. -/
theorem liveE_of_node {st : Store} {h : Handle} {v : NodeE} (hn : st.node? h = some (.e v)) :
    LiveE st h := liveE_of_view (by unfold Store.viewE?; rw [hn])

/-! ## 1. The two runs that make a node: the view and the intern -/

/-- **An intern, as a run of the tier's monad**: it extends the store, and its answer HOLDS the node interned
(`intern_node`, which needs `StOK` and not `Store.WF`). -/
theorem internX_node {v : Node} {σ σ' : RState} {r : Handle} (hok : StOK σ.store)
    (hrun : (@Ind.intern RState T.I v) σ = .ok (r, σ')) :
    ExtTop σ.store σ'.store ∧ σ'.store.node? r = some v := by
  unfold Ind.intern at hrun
  obtain ⟨st, σ1, h1, h2⟩ := dkA_bind_ok hrun
  obtain ⟨e1, e2⟩ := dkA_getStore_ok T h1
  subst e1; subst σ1
  revert h2
  cases hfs : σ.store.intern v with
  | none => intro h2; exact nomatch h2
  | some q =>
    obtain ⟨a, st'⟩ := q
    intro h2
    obtain ⟨u, σ2, h3, h4⟩ := dkA_bind_ok h2
    have e3 := dkA_setStore_ok T h3
    obtain ⟨rfl, e4⟩ := dkA_pure_ok h4
    subst e4; subst e3
    exact ⟨intern_extTop hfs, intern_node hok hfs⟩

/-! ## 2. `mkAppN`'s answer is live -/

/-! ## 3. The read-back of the holes: every answer is live -/

/-! ## 4. The memo, and the walk -/

/-- **The memo's invariant**: every value it holds is live. It is what the memo-hit case of `replaceFVarsGo`
answers from, and it is written only with answers this file has just proved live. -/
def MemoLive (st : Store) (memo : Std.HashMap Handle Handle) : Prop :=
  ∀ (h r : Handle), memo[h]? = some r → LiveE st r

theorem MemoLive.ext {st st' : Store} (hx : Store.Ext st st') {memo : Std.HashMap Handle Handle}
    (hm : MemoLive st memo) : MemoLive st' memo :=
  fun h r hr => liveE_ext hx (hm h r hr)

theorem MemoLive.extTop {st st' : Store} (hx : ExtTop st st') (hok : StOK st)
    {memo : Std.HashMap Handle Handle} (hm : MemoLive st memo) : MemoLive st' memo :=
  MemoLive.ext (hx hok).2 hm

theorem MemoLive.insert {st : Store} {memo : Std.HashMap Handle Handle} {h r : Handle}
    (hm : MemoLive st memo) (hr : LiveE st r) : MemoLive st (memo.insert h r) := by
  intro k v hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rw [← Option.some.inj hk]; exact hr
  · exact hm k v hk

theorem MemoLive.empty {st : Store} : MemoLive st (∅ : Std.HashMap Handle Handle) := by
  intro k v hk
  simp at hk

section PartB

open ConLecheX86.Prove.F11.Drv.CheckBlock
open ConLecheX86.Prove.F11.Blk.IndInstPremises (ViewEntry)
open ConLecheX86.Prove.F11.Blk.IndRuleCtorSrc (nestContainer_post)

/-- A `mapM` that answers tells every element's own option was `some`. -/
theorem mem_isSome_of_mapM {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ x ∈ xs, (f x).isSome = true
  | [], _, _, _, hx => absurd hx List.not_mem_nil
  | a :: as, ys, h, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, hb, rest, hrest, -⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hb]; rfl
    · exact mem_isSome_of_mapM hrest x hx

/-- A constant that decodes has common data that decodes (every arm of `Store.decCI` binds `decCV` first). -/
theorem decCV_isSome_of_decCI {st : Store} {ci : CInfoH} (h : (st.decCI ci).isSome = true) :
    (st.decCV ci.cv).isSome = true := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
  cases ci <;> dsimp only [CInfoH.cv] <;>
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc <;>
    (first
      | (obtain ⟨a, ha, -⟩ := hc; rw [ha]; rfl)
      | (obtain ⟨a, ha, -, -, -⟩ := hc; rw [ha]; rfl))

/-- Common data that decodes has a NAME that decodes (`Store.decCV` binds `decodeN cv.name` first). -/
theorem liveNm_of_decCV {st : Store} {cv : CValH} (h : (st.decCV cv).isSome = true) :
    Leaf.LiveNm st cv.name := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
  simp only [Store.decCV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hc
  obtain ⟨a, ha, -⟩ := hc
  unfold Leaf.LiveNm
  rw [ha]
  rfl

/-- A name that decodes keeps decoding in every later store. -/
theorem liveNm_ext {st st' : Store} (hx : Store.Ext st st') {h : Handle}
    (hl : Leaf.LiveNm st h) : Leaf.LiveNm st' h := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hl
  unfold Leaf.LiveNm
  rw [ConLecheX86.Link.decodeN_ext hx hn]
  rfl

/-- **An entry of the view has a name that decodes**: the overlay's constants decode (`OvlDec`) and the table's
do (`EnvDec`, through `EnvT.decode`'s `mapM`). -/
theorem liveNm_of_viewEntry {st : Store} {fe : EnvV} {ci : CInfoH}
    (hov : OvlDec st fe) (hbd : EnvDec st fe) (hv : ViewEntry fe ci) :
    Leaf.LiveNm st ci.cv.name := by
  refine liveNm_of_decCV (decCV_isSome_of_decCI ?_)
  rcases hv with hm | ⟨k, hk⟩
  · exact hov ci hm
  · obtain ⟨env, he⟩ := Option.isSome_iff_exists.mp hbd
    simp only [ConLecheX86.Model.EnvT.decode, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at he
    obtain ⟨cs, hcs, rest⟩ := he
    refine mem_isSome_of_mapM hcs ci ?_
    obtain ⟨hlt, he'⟩ := Array.getElem?_eq_some_iff.mp hk
    exact he' ▸ Array.getElem_mem_toList hlt

/-- **Where `nestGroupCtors`' answers come from**, store-free: each is an entry of the view, or came in with
the accumulator. By induction on the container list, on `nestContainer_post`. -/
theorem nestGroupCtors_post {σ : Type} [IndCtx σ] (fe : EnvV) (nPc : Nat) :
    ∀ (cs : List Handle) (out : List (CValH × Nat)),
      cbPost (nestGroupCtors fe nPc cs out : AM σ (List (CValH × Nat)))
        (fun r => ∀ c ∈ r, (∃ nPc' nF T, ViewEntry fe (.ctorInfo c.1 nPc' nF T)) ∨ c ∈ out) := by
  intro cs
  induction cs with
  | nil =>
    intro out
    unfold nestGroupCtors
    exact cbPost_pure (fun c hc => Or.inr hc)
  | cons c cs ih =>
    intro out
    unfold nestGroupCtors
    refine cbPost_bind (nestContainer_post fe c) fun o ho => ?_
    cases o with
    | none => exact cbPost_fail _ _
    | some q =>
      obtain ⟨nPc2, ctors⟩ := q
      dsimp only
      split
      · exact cbPost_fail _ _
      · refine cbPost_mono (ih (out ++ ctors)) fun r hr x hx => ?_
        rcases hr x hx with hv | hmem
        · exact Or.inl hv
        · rcases List.mem_append.mp hmem with h1 | h2
          · exact Or.inr h1
          · exact Or.inl (ho nPc2 ctors rfl x h2)

end PartB

end ConLecheX86.Prove.F11.ExtKeep.NestAnchRead
