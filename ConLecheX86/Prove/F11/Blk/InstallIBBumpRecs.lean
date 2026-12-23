import ConLecheX86.M4b.Proof.Rerun
import ConLecheX86.Prove.F11.Blk.InstallIBModel
import ConLecheX86.Prove.F11.Tier

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Link.Rerun

namespace ConLecheX86.Prove.F11.Blk.IIns

section Bump

variable {σ : Type} [IndCtx σ]

/-- **A run commutes with one generation bump.** Stated as an equation on `Except`, so that it reads in
both directions: forwards it bumps a known run, backwards it takes a run at the bumped state apart. -/
def GB {α : Type} (c : AM σ α) : Prop :=
  ∀ s : σ, c (IndCtx.bumpGen s) = (c s).map (fun r => (r.1, IndCtx.bumpGen r.2))

/-- **A run hands its state back untouched.** No store law is needed for it and there is no `setStore`
combinator: a command that writes the store does not have this property. -/
def SK {α : Type} (c : AM σ α) : Prop :=
  ∀ (s s' : σ) (a : α), c s = .ok (a, s') → s' = s

/-! ### The combinators of `SK` (four: no `setStore`) -/

theorem SK.pure {α : Type} (a : α) : SK (Pure.pure a : AM σ α) := by
  intro s s' b h
  exact (amPure_ok h).2

theorem SK.fail {α : Type} (e : Ind.CheckError) : SK (Ind.fail e : AM σ α) := by
  intro s s' b h
  exact absurd h (fun hc => fail_ok' hc)

theorem SK.bind {α β : Type} {x : AM σ α} {f : α → AM σ β} (hx : SK x) (hf : ∀ a, SK (f a)) :
    SK (x >>= f) := by
  intro s s₂ b h
  obtain ⟨a, s₁, h1, h2⟩ := amBind_ok h
  exact (hf a s₁ s₂ b h2).trans (hx s s₁ a h1)

theorem SK.getStore {α : Type} {k : Store → AM σ α} (hk : ∀ st, SK (k st)) :
    SK ((Ind.getStore : AM σ Store) >>= k) := by
  intro s s' a h
  rw [getStore_bind] at h
  exact hk _ s s' a h

theorem SK.failDanglingE {α : Type} : SK (failDanglingE : AM σ α) := SK.fail _
theorem SK.failDanglingLs {α : Type} : SK (failDanglingLs : AM σ α) := SK.fail _

/-! ### The read leaves under `SK` (no store law is used) -/

theorem tagOf_SK (h : Handle) : SK (tagOf (σ := σ) h) := by
  unfold tagOf
  refine SK.getStore (fun st => ?_)
  split <;> first | exact SK.pure _ | exact SK.failDanglingE

theorem viewApp_SK (h : Handle) : SK (viewApp (σ := σ) h) := by
  unfold viewApp
  refine SK.getStore (fun st => ?_)
  split <;> exact SK.pure _

theorem viewBind_SK (h : Handle) : SK (viewBind (σ := σ) h) := by
  unfold viewBind
  refine SK.getStore (fun st => ?_)
  split <;> exact SK.pure _

theorem viewConst_SK (h : Handle) : SK (viewConst (σ := σ) h) := by
  unfold viewConst
  refine SK.getStore (fun st => ?_)
  split <;> exact SK.pure _

theorem viewLs_SK (h : Handle) : SK (viewLs (σ := σ) h) := by
  unfold viewLs
  refine SK.getStore (fun st => ?_)
  split <;> first | exact SK.pure _ | exact SK.failDanglingLs

theorem view_SK (h : Handle) : SK (view (σ := σ) h) := by
  unfold view
  refine SK.getStore (fun st => ?_)
  split <;> first | exact SK.pure _ | exact SK.fail _

theorem unwrapOr_SK {α : Type} (o : Option α) (e : Ind.CheckError) :
    SK (unwrapOr (σ := σ) o e) := by
  cases o with
  | none => exact SK.fail _
  | some a => exact SK.pure _

theorem getAppFn_SK : ∀ (fuel : Nat) (h : Handle), SK (getAppFn (σ := σ) fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro h; rw [getAppFn]; exact SK.fail _
  | succ fuel ih =>
    intro h
    rw [getAppFn]
    refine SK.bind (tagOf_SK h) (fun t => ?_)
    split
    · refine SK.bind (viewApp_SK h) (fun o => ?_)
      rcases o with _ | ⟨f, a⟩
      · exact SK.failDanglingE
      · exact ih f
    · exact SK.pure _

theorem getAppArgs_SK : ∀ (fuel : Nat) (h : Handle), SK (getAppArgs (σ := σ) fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro h; rw [getAppArgs]; exact SK.fail _
  | succ fuel ih =>
    intro h
    rw [getAppArgs]
    refine SK.bind (tagOf_SK h) (fun t => ?_)
    split
    · refine SK.bind (viewApp_SK h) (fun o => ?_)
      rcases o with _ | ⟨f, a⟩
      · exact SK.failDanglingE
      · exact SK.bind (ih f) (fun _ => SK.pure _)
    · exact SK.pure _

theorem mapM_SK {α β : Type} (f : α → AM σ β) (hf : ∀ a, SK (f a)) :
    ∀ as : List α, SK (as.mapM f) := by
  intro as
  induction as with
  | nil => rw [List.mapM_nil]; exact SK.pure _
  | cons a as ih =>
    rw [List.mapM_cons]
    exact SK.bind (hf a) (fun _ => SK.bind ih (fun _ => SK.pure _))

/-! ### The combinators of `GB` (five, as `SO` has) -/

variable (L : StLaws σ)
include L

theorem GB.pure {α : Type} (a : α) : GB (Pure.pure a : AM σ α) := by
  intro s
  rfl

theorem GB.fail {α : Type} (e : Ind.CheckError) : GB (Ind.fail e : AM σ α) := by
  intro s
  rfl

theorem GB.bind {α β : Type} {x : AM σ α} {f : α → AM σ β} (hx : GB x) (hf : ∀ a, GB (f a)) :
    GB (x >>= f) := by
  intro s
  rw [amBind_apply, amBind_apply, hx s]
  cases hxs : x s with
  | error e => rfl
  | ok q =>
    obtain ⟨a, s₁⟩ := q
    exact hf a s₁

/-- `getStore` at a bumped state reads the SAME store (`StLaws.store_bump`) and carries the bumped state
on, so the continuation's own law finishes it. -/
theorem GB.getStore {α : Type} {k : Store → AM σ α} (hk : ∀ st, GB (k st)) :
    GB ((Ind.getStore : AM σ Store) >>= k) := by
  intro s
  rw [getStore_bind, getStore_bind, L.store_bump s]
  exact hk _ s

/-- A write at a bumped state is the bump of the write (`StLaws.bump_setStore`), so the continuation runs
at the bumped image of the state the unbumped run reaches. -/
theorem GB.setStore {α : Type} (st : Store) {k : Unit → AM σ α} (hk : GB (k ())) :
    GB ((Ind.setStore st : AM σ Unit) >>= k) := by
  intro s
  rw [setStore_bind, setStore_bind, ← L.bump_setStore s st]
  exact hk (IndCtx.setStore s st)

theorem GB.failDanglingE {α : Type} : GB (failDanglingE : AM σ α) := GB.fail L _
theorem GB.failDanglingLs {α : Type} : GB (failDanglingLs : AM σ α) := GB.fail L _

theorem tagOf_GB (h : Handle) : GB (tagOf (σ := σ) h) := by
  unfold tagOf
  refine GB.getStore L (fun st => ?_)
  split <;> first | exact GB.pure L _ | exact GB.failDanglingE L

theorem viewApp_GB (h : Handle) : GB (viewApp (σ := σ) h) := by
  unfold viewApp
  refine GB.getStore L (fun st => ?_)
  split <;> exact GB.pure L _

theorem viewBind_GB (h : Handle) : GB (viewBind (σ := σ) h) := by
  unfold viewBind
  refine GB.getStore L (fun st => ?_)
  split <;> exact GB.pure L _

theorem viewConst_GB (h : Handle) : GB (viewConst (σ := σ) h) := by
  unfold viewConst
  refine GB.getStore L (fun st => ?_)
  split <;> exact GB.pure L _

theorem viewLs_GB (h : Handle) : GB (viewLs (σ := σ) h) := by
  unfold viewLs
  refine GB.getStore L (fun st => ?_)
  split <;> first | exact GB.pure L _ | exact GB.failDanglingLs L

theorem view_GB (h : Handle) : GB (view (σ := σ) h) := by
  unfold view
  refine GB.getStore L (fun st => ?_)
  split <;> first | exact GB.pure L _ | exact GB.fail L _

theorem unwrapOr_GB {α : Type} (o : Option α) (e : Ind.CheckError) :
    GB (unwrapOr (σ := σ) o e) := by
  cases o with
  | none => exact GB.fail L _
  | some a => exact GB.pure L _

/-- `intern` writes, so it has `GB` and NOT `SK`. -/
theorem intern_GB (v : Node) : GB (Ind.intern (σ := σ) v) := by
  unfold Ind.intern
  refine GB.getStore L (fun st => ?_)
  split
  · exact GB.setStore L _ (GB.pure L _)
  · exact GB.fail L _

/-- `runStoreW` writes, so it has `GB` and NOT `SK`. -/
theorem runStoreW_GB {α : Type} (f : Store → Option (α × Store)) :
    GB (runStoreW (σ := σ) f) := by
  unfold runStoreW
  refine GB.getStore L (fun st => ?_)
  split
  · exact GB.setStore L _ (GB.pure L _)
  · exact GB.fail L _

theorem getAppFn_GB : ∀ (fuel : Nat) (h : Handle), GB (getAppFn (σ := σ) fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro h; rw [getAppFn]; exact GB.fail L _
  | succ fuel ih =>
    intro h
    rw [getAppFn]
    refine GB.bind L (tagOf_GB L h) (fun t => ?_)
    split
    · refine GB.bind L (viewApp_GB L h) (fun o => ?_)
      rcases o with _ | ⟨f, a⟩
      · exact GB.failDanglingE L
      · exact ih f
    · exact GB.pure L _

theorem getAppArgs_GB : ∀ (fuel : Nat) (h : Handle), GB (getAppArgs (σ := σ) fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro h; rw [getAppArgs]; exact GB.fail L _
  | succ fuel ih =>
    intro h
    rw [getAppArgs]
    refine GB.bind L (tagOf_GB L h) (fun t => ?_)
    split
    · refine GB.bind L (viewApp_GB L h) (fun o => ?_)
      rcases o with _ | ⟨f, a⟩
      · exact GB.failDanglingE L
      · exact GB.bind L (ih f) (fun _ => GB.pure L _)
    · exact GB.pure L _

theorem mapM_GB {α β : Type} (f : α → AM σ β) (hf : ∀ a, GB (f a)) :
    ∀ as : List α, GB (as.mapM f) := by
  intro as
  induction as with
  | nil => rw [List.mapM_nil]; exact GB.pure L _
  | cons a as ih =>
    rw [List.mapM_cons]
    exact GB.bind L (hf a) (fun _ => GB.bind L ih (fun _ => GB.pure L _))

theorem stripPis_GB : ∀ (k : Nat) (h : Handle), GB (stripPis (σ := σ) k h) := by
  intro k
  induction k with
  | zero => intro h; rw [stripPis]; exact GB.pure L _
  | succ k ih =>
    intro h
    rw [stripPis]
    refine GB.bind L (tagOf_GB L h) (fun t => ?_)
    split
    · refine GB.bind L (viewBind_GB L h) (fun o => ?_)
      rcases o with _ | ⟨ty, b⟩
      · exact GB.failDanglingE L
      · refine GB.bind L (ih b) (fun o2 => ?_)
        rcases o2 with _ | q
        · exact GB.pure L _
        · exact GB.pure L _
    · exact GB.pure L _

theorem exprDropVars_GB : ∀ (n : Nat) (e : Handle), GB (exprDropVars (σ := σ) n e) := by
  intro n
  induction n with
  | zero => intro e; rw [exprDropVars]; exact GB.pure L _
  | succ n ih =>
    intro e
    rw [exprDropVars]
    refine GB.bind L (intern_GB L _) (fun z => ?_)
    refine GB.bind L (intern_GB L _) (fun s0 => ?_)
    refine GB.bind L (runStoreW_GB L _) (fun e' => ?_)
    exact ih e'

theorem recFire_GB (p : Ind.BlockShape) (rc : Ind.RecShape) :
    GB (Ind.recFire (σ := σ) p rc) := by
  unfold Ind.recFire
  split
  · exact GB.pure L _
  refine GB.bind L (stripPis_GB L _ _) (fun o => ?_)
  rcases o with _ | q
  · exact GB.pure L _
  refine GB.bind L (tagOf_GB L _) (fun t => ?_)
  split
  · refine GB.bind L (viewBind_GB L _) (fun o2 => ?_)
    rcases o2 with _ | ⟨dom, b⟩
    · exact GB.failDanglingE L
    refine GB.bind L (getAppFn_GB L _ _) (fun hd => ?_)
    refine GB.bind L (tagOf_GB L _) (fun t2 => ?_)
    split
    · refine GB.bind L (viewConst_GB L _) (fun o3 => ?_)
      rcases o3 with _ | ⟨n, us⟩
      · exact GB.failDanglingE L
      refine GB.bind L (viewLs_GB L _) (fun lvls => ?_)
      refine GB.bind L (getAppArgs_GB L _ _) (fun args => ?_)
      refine GB.bind L (mapM_GB L _ (fun x => exprDropVars_GB L _ x) _) (fun ps => ?_)
      exact GB.pure L _
    · exact GB.pure L _
  · exact GB.pure L _

theorem blockRecs_GB (p : Ind.BlockShape) : ∀ rcs : List Ind.RecShape,
    GB (Ind.blockRecs (σ := σ) p rcs) := by
  intro rcs
  induction rcs with
  | nil => rw [Ind.blockRecs]; exact GB.pure L _
  | cons rc rest ih =>
    rw [Ind.blockRecs]
    exact GB.bind L (recFire_GB L p rc) (fun _ => GB.bind L ih (fun _ => GB.pure L _))

omit L in
theorem repeatSucc (f : σ → σ) (n : Nat) (s : σ) :
    Nat.repeat f (n + 1) s = f (Nat.repeat f n s) := rfl

/-- `n` generation bumps leave the store word for word. -/
theorem store_bumpN : ∀ (n : Nat) (s : σ),
    IndCtx.store (Nat.repeat (@IndCtx.bumpGen σ _) n s) = IndCtx.store s := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    rw [repeatSucc, L.store_bump, ih]

/-- **The law at `n` bumps.** By induction on `n` from `GB`. -/
theorem GB.repeatN {α : Type} {c : AM σ α} (h : GB c) : ∀ (n : Nat) (s : σ),
    c (Nat.repeat (@IndCtx.bumpGen σ _) n s)
      = (c s).map (fun r => (r.1, Nat.repeat (@IndCtx.bumpGen σ _) n r.2)) := by
  intro n
  induction n with
  | zero =>
    intro s
    show c s = _
    cases hcs : c s with
    | error e => rfl
    | ok q => obtain ⟨a, s'⟩ := q; rfl
  | succ n ih =>
    intro s
    rw [repeatSucc, h (Nat.repeat (@IndCtx.bumpGen σ _) n s), ih s]
    cases hcs : c s with
    | error e => rfl
    | ok q => obtain ⟨a, s'⟩ := q; rfl

/-- **A run at `n` bumps, taken apart.** The form the loop bodies use: a successful run from the bumped
state is the bumped image of a successful run from the unbumped one, with the same answer. -/
theorem GB.of_repeatN {α : Type} {c : AM σ α} (h : GB c) {n : Nat} {s t : σ} {a : α}
    (hr : c (Nat.repeat (@IndCtx.bumpGen σ _) n s) = .ok (a, t)) :
    ∃ s', t = Nat.repeat (@IndCtx.bumpGen σ _) n s' ∧ c s = .ok (a, s') := by
  rw [GB.repeatN L h n s] at hr
  revert hr
  cases hcs : c s with
  | error e => intro hr; exact nomatch hr
  | ok q =>
    obtain ⟨a', s'⟩ := q
    intro hr
    have he : (a', Nat.repeat (@IndCtx.bumpGen σ _) n s') = (a, t) := by
      simpa using Except.ok.inj hr
    have ha : a' = a := congrArg Prod.fst he
    have ht : Nat.repeat (@IndCtx.bumpGen σ _) n s' = t := congrArg Prod.snd he
    exact ⟨s', ht.symm, by rw [ha]⟩

end Bump

theorem tierStLaws (T : TierI) : @ConLecheX86.Link.Rerun.StLaws RState T.I :=
  letI : IndCtx RState := T.I
  { set_get := fun s st => by rw [T.setStore_eq, T.store_eq]
    get_set := fun s => by rw [T.setStore_eq, T.store_eq]
    set_set := fun s a b => by rw [T.setStore_eq, T.setStore_eq, T.setStore_eq]
    store_bump := T.store_bumpGen
    bump_setStore := T.bumpGen_setStore }

end ConLecheX86.Prove.F11.Blk.IIns
