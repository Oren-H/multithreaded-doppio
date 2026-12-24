-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.F2.Prove.Lvl.LeqModel
import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.F2.Prove.Lvl.LeqFacts
import ConLecheX86.F2.Store.Link2
import ConLecheX86.M1.LinkRestrict
import ConLecheX86.F2.Prove.Lvl.EquivRun

open Kraken.X64

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.F2.Prove.Lvl.LeqModel (rm_bind_ok rm_pure rm_get_bind leqCore_zero leqCore_succ)
open ConLecheX86.Prove.Lvl.LvlC (lo32 hi32 ocode IsL)

namespace ConLecheX86.Hand.LlqReplay

/-! ## The order and the start condition -/

/-- The handle decodes as a level. -/
def LvL (st : Store) (h : Handle) : Prop := (st.decodeL h).isSome = true

/-- **The nodes of `st` are nodes of `st'`** (the top and the capacity are free). -/
def NodesLe (st st' : Store) : Prop :=
  ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → st'.nodes[h]? = some ent

theorem NodesLe.refl (st : Store) : NodesLe st st := fun _ _ h => h

theorem NodesLe.trans {a b c : Store} (h₁ : NodesLe a b) (h₂ : NodesLe b c) : NodesLe a c :=
  fun h e he => h₂ h e (h₁ h e he)

theorem NodesLe.node? {st st' : Store} (hx : NodesLe st st') {h : Handle} {v : Node} (hv : st.node? h = some v) :
    st'.node? h = some v := by
  simp only [Store.node?, Option.map_eq_some_iff] at hv ⊢
  obtain ⟨ent, he, rfl⟩ := hv
  exact ⟨ent, hx h ent he, rfl⟩

theorem NodesLe.viewL? {st st' : Store} (hx : NodesLe st st') {h : Handle} {v : NodeL}
    (hv : st.viewL? h = some v) : st'.viewL? h = some v := by
  unfold Store.viewL? at hv ⊢; split at hv
  · rename_i w hn; rw [hx.node? hn]; exact hv
  · cases hv

theorem NodesLe.viewN? {st st' : Store} (hx : NodesLe st st') {h : Handle} {v : NodeN}
    (hv : st.viewN? h = some v) : st'.viewN? h = some v := by
  unfold Store.viewN? at hv ⊢; split at hv
  · rename_i w hn; rw [hx.node? hn]; exact hv
  · cases hv

theorem NodesLe.viewS? {st st' : Store} (hx : NodesLe st st') {h : Handle} {v : String}
    (hv : st.viewS? h = some v) : st'.viewS? h = some v := by
  unfold Store.viewS? at hv ⊢; split at hv
  · rename_i w hn; rw [hx.node? hn]; exact hv
  · cases hv

theorem NodesLe.decodeN {st st' : Store} (hx : NodesLe st st') {h : Handle} {n : Name}
    (hd : st.decodeN h = some n) : st'.decodeN h = some n := by
  induction n generalizing h with
  | anonymous => exact (decodeN_intro (v := .anonymous) (hx.viewN? (decodeN_inv hd)))
  | str p x ih =>
    obtain ⟨ph, xh, hv, h1, h2, hp, hs⟩ := decodeN_inv hd
    exact decodeN_intro (hx.viewN? hv) h1 h2 (ih hp) (hx.viewS? hs)
  | num p k ih =>
    obtain ⟨ph, hv, h1, hp⟩ := decodeN_inv hd
    exact decodeN_intro (hx.viewN? hv) h1 (ih hp)

theorem NodesLe.decodeL {st st' : Store} (hx : NodesLe st st') {h : Handle} {u : Level}
    (hd : st.decodeL h = some u) : st'.decodeL h = some u := by
  induction u generalizing h with
  | zero => exact (decodeL_intro (v := .zero) (hx.viewL? (decodeL_inv hd)))
  | succ u ih =>
    obtain ⟨a, hv, h1, ha⟩ := decodeL_inv hd
    exact decodeL_intro (hx.viewL? hv) h1 (ih ha)
  | max u w ihu ihw =>
    obtain ⟨a, b, hv, h1, h2, ha, hb⟩ := decodeL_inv hd
    exact decodeL_intro (hx.viewL? hv) h1 h2 (ihu ha) (ihw hb)
  | imax u w ihu ihw =>
    obtain ⟨a, b, hv, h1, h2, ha, hb⟩ := decodeL_inv hd
    exact decodeL_intro (hx.viewL? hv) h1 h2 (ihu ha) (ihw hb)
  | param n =>
    obtain ⟨nh, hv, h1, hn⟩ := decodeL_inv hd
    exact decodeL_intro (hx.viewL? hv) h1 (hx.decodeN hn)

/-- A restriction that keeps every handle holding a node keeps every node (whatever its top and capacity). -/
theorem nodesLe_restrict {st : Store} {K : Handle → Bool} (hK : ∀ h ent, st.nodes[h]? = some ent → K h = true)
    (t c : Nat) : NodesLe st (st.restrict K t c) := by
  intro h ent he
  rw [restrict_nodes, ite_eq_left (hK h ent he)]
  exact he

theorem LvL.ext {st st' : Store} (hx : NodesLe st st') {h : Handle} (hl : LvL st h) : LvL st' h := by
  unfold LvL at *
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hl
  rw [hx.decodeL hu]; rfl

/-- **The start condition of a level run**: the store is `WF`; every `lsimp` answer decodes as a level. -/
structure LvInv (s : RState) : Prop where
  wf : s.store.WF
  back : ∀ u v, s.lsimp.get? u = some v → LvL s.store v

/-- **`σ` is above `s`**: every node of `s`'s store is a node of `σ`'s (top and capacity free), every `lsimp`
answer of `s` is one of `σ`. -/
structure LvAbove (s σ : RState) : Prop where
  ext : NodesLe s.store σ.store
  ls : ∀ u v, s.lsimp.get? u = some v → σ.lsimp.get? u = some v

theorem LvAbove.refl (s : RState) : LvAbove s s := ⟨NodesLe.refl _, fun _ _ h => h⟩

theorem LvAbove.trans {a b c : RState} (h₁ : LvAbove a b) (h₂ : LvAbove b c) : LvAbove a c :=
  ⟨h₁.ext.trans h₂.ext, fun u v h => h₂.ls u v (h₁.ls u v h)⟩

/-! ## Facts of the store -/

theorem lvL_of_view {st : Store} (hwf : st.WF) {h : Handle} {v : NodeL} (hv : st.viewL? h = some v) : LvL st h :=
  decodeL_isSome_of_view hwf hv

theorem kid_max {st : Store} (hwf : st.WF) {h a b : Handle} (hv : st.viewL? h = some (.max a b)) :
    LvL st a ∧ LvL st b := by
  obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp (lvL_of_view hwf hv)
  have hi := decodeL_inv hU
  cases U with
  | max U₁ U₂ =>
    obtain ⟨a', b', hv', -, -, ha, hb⟩ := hi
    rw [hv] at hv'; cases hv'
    unfold LvL; rw [ha, hb]; exact ⟨rfl, rfl⟩
  | zero => rw [hv] at hi; cases hi
  | succ _ => obtain ⟨_, h', -⟩ := hi; rw [hv] at h'; cases h'
  | imax _ _ => obtain ⟨_, _, h', -⟩ := hi; rw [hv] at h'; cases h'
  | param _ => obtain ⟨_, h', -⟩ := hi; rw [hv] at h'; cases h'

theorem kid_imax {st : Store} (hwf : st.WF) {h a b : Handle} (hv : st.viewL? h = some (.imax a b)) :
    LvL st a ∧ LvL st b := by
  obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp (lvL_of_view hwf hv)
  have hi := decodeL_inv hU
  cases U with
  | imax U₁ U₂ =>
    obtain ⟨a', b', hv', -, -, ha, hb⟩ := hi
    rw [hv] at hv'; cases hv'
    unfold LvL; rw [ha, hb]; exact ⟨rfl, rfl⟩
  | zero => rw [hv] at hi; cases hi
  | succ _ => obtain ⟨_, h', -⟩ := hi; rw [hv] at h'; cases h'
  | max _ _ => obtain ⟨_, _, h', -⟩ := hi; rw [hv] at h'; cases h'
  | param _ => obtain ⟨_, h', -⟩ := hi; rw [hv] at h'; cases h'

theorem kid_param {st : Store} (hwf : st.WF) {h p : Handle} (hv : st.viewL? h = some (.param p)) :
    (st.decodeN p).isSome = true := by
  obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp (lvL_of_view hwf hv)
  have hi := decodeL_inv hU
  cases U with
  | param n =>
    obtain ⟨p', hv', -, hn⟩ := hi
    rw [hv] at hv'; cases hv'
    rw [hn]; rfl
  | zero => rw [hv] at hi; cases hi
  | succ _ => obtain ⟨_, h', -⟩ := hi; rw [hv] at h'; cases h'
  | max _ _ => obtain ⟨_, _, h', -⟩ := hi; rw [hv] at h'; cases h'
  | imax _ _ => obtain ⟨_, _, h', -⟩ := hi; rw [hv] at h'; cases h'

theorem viewL_of_node {st : Store} {h : Handle} {v : NodeL} (hn : st.node? h = some (.l v)) :
    st.viewL? h = some v := by
  unfold Store.viewL?; rw [hn]

/-- A `WF` store finds a node it holds. -/
theorem intern2_found {st : Store} (hwf : st.WF) {v : Node} {h : Handle} (hn : st.node? h = some v) :
    st.intern2 v = some (h, st) := by
  have hi : st.index[v]? = some h := (hwf.index v h).mpr hn
  unfold Store.intern2; rw [hi]

/-! ## The memo -/

theorem memo_put_self {t : Memo Handle Handle} {k v : Handle} : (t.put k v).get? k = some v := by
  simp [Memo.put, Memo.get?]

theorem memo_put_ne {t : Memo Handle Handle} {k k' v : Handle} (hk : k ≠ k') : (t.put k v).get? k' = t.get? k' := by
  simp [Memo.put, Memo.get?, Std.HashMap.getElem?_insert, hk]

/-! ## Replay at a start state -/

def RepAt {α : Type} (m : RM α) (s₀ : RState) (Q : α → RState → Prop) : Prop :=
  ∀ v s₁, m s₀ = .ok (v, s₁) →
    LvInv s₁ ∧ Q v s₁ ∧ LvAbove s₀ s₁ ∧ ∀ σ : RState, σ.store.WF → LvAbove s₁ σ → m σ = .ok (v, σ)

theorem bind_ok {α β : Type} {x : RM α} {g : α → RM β} {s s' : RState} {v : β}
    (h : (x >>= g) s = .ok (v, s')) : ∃ a s₁, x s = .ok (a, s₁) ∧ g a s₁ = .ok (v, s') := by
  simp only [bind, StateT.bind] at h
  cases hx : x s with
  | error e => rw [hx] at h; cases h
  | ok p => rw [hx] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem RepAt.pure {α : Type} {a : α} {s₀ : RState} {Q : α → RState → Prop} (hinv : LvInv s₀) (hq : Q a s₀) :
    RepAt (Pure.pure a : RM α) s₀ Q := by
  intro v s₁ h
  rw [rm_pure] at h
  cases h
  exact ⟨hinv, hq, LvAbove.refl _, fun σ _ _ => rm_pure _ _⟩

theorem RepAt.throw {α : Type} {e : Stop} {s₀ : RState} {Q : α → RState → Prop} :
    RepAt (MonadExcept.throw e : RM α) s₀ Q := by
  intro v s₁ h; cases h

theorem RepAt.bind {α β : Type} {x : RM α} {g : α → RM β} {s₀ : RState} {Q₁ : α → RState → Prop}
    {Q : β → RState → Prop} (hx : RepAt x s₀ Q₁)
    (hg : ∀ a s₁, x s₀ = .ok (a, s₁) → LvInv s₁ → Q₁ a s₁ → LvAbove s₀ s₁ → RepAt (g a) s₁ Q) :
    RepAt (x >>= g) s₀ Q := by
  intro v s₂ h
  obtain ⟨a, s₁, h1, h2⟩ := bind_ok h
  obtain ⟨hi1, hq1, hab1, hr1⟩ := hx a s₁ h1
  obtain ⟨hi2, hq2, hab2, hr2⟩ := hg a s₁ h1 hi1 hq1 hab1 v s₂ h2
  refine ⟨hi2, hq2, hab1.trans hab2, fun σ hσ hab => ?_⟩
  rw [rm_bind_ok (hr1 σ hσ (hab2.trans hab))]
  exact hr2 σ hσ hab

theorem RepAt.weaken {α : Type} {m : RM α} {s₀ : RState} {Q Q' : α → RState → Prop} (h : RepAt m s₀ Q)
    (hq : ∀ v s, Q v s → Q' v s) : RepAt m s₀ Q' := by
  intro v s₁ hr
  obtain ⟨a, b, c, d⟩ := h v s₁ hr
  exact ⟨a, hq _ _ b, c, d⟩

/-- **The read rule**: a run that reads the state at its start replays if the branch it takes at `s₀` replays
and every state above `s₀` takes the same branch. -/
theorem RepAt.of_eq {α : Type} {m X : RM α} {s₀ : RState} {Q : α → RState → Prop} (hX : RepAt X s₀ Q)
    (h0 : m s₀ = X s₀) (heq : ∀ σ : RState, σ.store.WF → LvAbove s₀ σ → m σ = X σ) : RepAt m s₀ Q := by
  intro v s₁ hr
  rw [h0] at hr
  obtain ⟨a, b, c, d⟩ := hX v s₁ hr
  exact ⟨a, b, c, fun σ hσ hab => by rw [heq σ hσ (c.trans hab)]; exact d σ hσ hab⟩

/-! ## The leaves -/

/-- `internLHF2 v` (children of `v` decoding): the node at the handle; at a state above, found. -/
theorem internLH_rep (v : NodeL) (s₀ : RState) (hinv : LvInv s₀) (hk : s₀.store.KidsOK (.l v)) :
    RepAt (internLHF2 v) s₀ (fun h s => LvL s.store h ∧ s.store.node? h = some (.l v)) := by
  intro h s₁ hrun
  unfold internLHF2 at hrun
  cases hi : s₀.store.intern2 (.l v) with
  | none =>
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hi, throw, throwThe,
      MonadExceptOf.throw, Except.bind, Pure.pure, Except.pure] at hrun
    cases hrun
  | some p =>
    obtain ⟨a, st'⟩ := p
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hi, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, Pure.pure, StateT.pure, Except.pure, Except.bind] at hrun
    cases hrun
    obtain ⟨hwf', hx, hn, -⟩ := intern2_spec hinv.wf hk hi
    refine ⟨⟨hwf', fun u w hw => (hinv.back u w hw).ext hx.nodes⟩, ⟨lvL_of_view hwf' (viewL_of_node hn), hn⟩,
      ⟨hx.nodes, fun _ _ h => h⟩, fun σ hσ hab => ?_⟩
    have hh := intern2_found hσ (hab.ext.node? hn)
    unfold internLHF2
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hh, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, Pure.pure, StateT.pure, Except.pure, Except.bind]

theorem kidsOK_succ {st : Store} {a : Handle} (ha : LvL st a) : st.KidsOK (.l (.succ a)) := by
  simp only [Store.KidsOK]; exact ha

theorem kidsOK_max {st : Store} {a b : Handle} (ha : LvL st a) (hb : LvL st b) : st.KidsOK (.l (.max a b)) := by
  simp only [Store.KidsOK]; exact ⟨ha, hb⟩

theorem kidsOK_imax {st : Store} {a b : Handle} (ha : LvL st a) (hb : LvL st b) :
    st.KidsOK (.l (.imax a b)) := by
  simp only [Store.KidsOK]; exact ⟨ha, hb⟩

theorem kidsOK_zero {st : Store} : st.KidsOK (.l .zero) := by
  simp only [Store.KidsOK]

/-- `internLHF2` with the handle's liveness as the only post. -/
theorem internLH_rep' (v : NodeL) (s₀ : RState) (hinv : LvInv s₀) (hk : s₀.store.KidsOK (.l v)) :
    RepAt (internLHF2 v) s₀ (fun h s => LvL s.store h) :=
  (internLH_rep v s₀ hinv hk).weaken (fun _ _ h => h.1)

/-- **The read rule for `get`**. -/
theorem RepAt.getBind {α : Type} {g : RState → RM α} {s₀ : RState} {Q : α → RState → Prop}
    (hX : RepAt (g s₀) s₀ Q) (heq : ∀ σ : RState, σ.store.WF → LvAbove s₀ σ → g σ = g s₀) :
    RepAt ((get : RM RState) >>= g) s₀ Q :=
  RepAt.of_eq (X := g s₀) hX (rm_get_bind g s₀) (fun σ hσ hab => by rw [rm_get_bind, heq σ hσ hab])

/-! ## `combiningLHF2` -/

theorem combining_rep : ∀ (la : Level) (a b : Handle) (s₀ : RState), LvInv s₀ →
    RepAt (combiningLHF2 la a b) s₀ (fun h s => LvL s.store h) := by
  intro la
  induction la with
  | succ la' ih =>
    intro a b s₀ hinv
    rw [combiningLHF2]
    cases ha : s₀.store.viewL? a with
    | none =>
      intro v s₁ hr; rw [rm_get_bind] at hr; simp only [ha] at hr; cases hr
    | some wa =>
      cases hb : s₀.store.viewL? b with
      | none =>
        intro v s₁ hr; rw [rm_get_bind] at hr; simp only [ha, hb] at hr; cases wa <;> cases hr
      | some wb =>
        refine RepAt.getBind ?_ (fun σ _ hab => by
          simp only [ha, hb, hab.ext.viewL? ha, hab.ext.viewL? hb])
        simp only [ha, hb]
        have hla := lvL_of_view hinv.wf ha
        have hlb := lvL_of_view hinv.wf hb
        cases wa <;> cases wb
        all_goals first
          | exact RepAt.pure hinv hlb
          | exact RepAt.pure hinv hla
          | exact internLH_rep' _ s₀ hinv (kidsOK_max hla hlb)
          | skip
        rename_i x y
        exact RepAt.bind (ih x y s₀ hinv) (fun c s₁ _ hinv₁ hc _ => internLH_rep' _ s₁ hinv₁ (kidsOK_succ hc))
  | _ =>
    intro a b s₀ hinv
    rw [combiningLHF2]
    cases ha : s₀.store.viewL? a with
    | none =>
      intro v s₁ hr; rw [rm_get_bind] at hr; simp only [ha] at hr; cases hr
    | some wa =>
      cases hb : s₀.store.viewL? b with
      | none =>
        intro v s₁ hr; rw [rm_get_bind] at hr; simp only [ha, hb] at hr; cases wa <;> cases hr
      | some wb =>
        refine RepAt.getBind ?_ (fun σ _ hab => by
          simp only [ha, hb, hab.ext.viewL? ha, hab.ext.viewL? hb])
        simp only [ha, hb]
        have hla := lvL_of_view hinv.wf ha
        have hlb := lvL_of_view hinv.wf hb
        cases wa <;> cases wb
        all_goals first
          | exact RepAt.pure hinv hlb
          | exact RepAt.pure hinv hla
          | exact internLH_rep' _ s₀ hinv (kidsOK_max hla hlb)
          | exact RepAt.throw

/-! ## `simpWalkLHF2` / `simpCallLHF2` / `simplifyLHF2` -/

theorem simpCall_of_walk (l : Level) (u : Handle) (s₀ : RState) (hinv : LvInv s₀)
    (hw : RepAt (simpWalkLHF2 l u) s₀ (fun h s => LvL s.store h)) :
    RepAt (simpCallLHF2 l u) s₀ (fun h s => LvL s.store h) := by
  rw [simpCallLHF2.eq_def]
  cases hm : s₀.lsimp.get? u with
  | some r =>
    refine RepAt.getBind ?_ (fun σ _ hab => by simp only [hm, hab.ls u r hm])
    simp only [hm]
    exact RepAt.pure hinv (hinv.back u r hm)
  | none =>
    intro v s₂ hr
    rw [rm_get_bind] at hr
    simp only [hm] at hr
    obtain ⟨r, s₁, h1, h2⟩ := bind_ok hr
    obtain ⟨hi1, hq1, hab1, -⟩ := hw r s₁ h1
    simp only [bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, Pure.pure,
      StateT.pure, Except.pure, Except.bind] at h2
    cases h2
    have hput : ∀ k w, (s₁.lsimp.put u v).get? k = some w → (k = u ∧ w = v) ∨ s₁.lsimp.get? k = some w :=
      fun k w h => by
        rcases Memo.get?_put h with ⟨h1, h2⟩ | h1
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr h1
    refine ⟨⟨hi1.wf, fun k w hk => ?_⟩, hq1, ⟨hab1.ext, fun k w hk => ?_⟩, fun σ hσ hab => ?_⟩
    · rcases hput k w hk with ⟨-, rfl⟩ | h
      · exact hq1
      · exact hi1.back k w h
    · have h1 := hab1.ls k w hk
      have hne : u ≠ k := by
        rintro rfl; rw [hm] at hk; cases hk
      show (s₁.lsimp.put u v).get? k = some w
      rw [memo_put_ne hne]; exact h1
    · have hσm : σ.lsimp.get? u = some v := hab.ls u v memo_put_self
      rw [rm_get_bind]
      simp only [hσm]
      rfl

theorem simp_rep : ∀ (l : Level) (u : Handle) (s₀ : RState), LvInv s₀ →
    RepAt (simpWalkLHF2 l u) s₀ (fun h s => LvL s.store h) ∧
    RepAt (simpCallLHF2 l u) s₀ (fun h s => LvL s.store h) := by
  intro l
  induction l with
  | zero =>
    intro u s₀ hinv
    have hw : RepAt (simpWalkLHF2 .zero u) s₀ (fun h s => LvL s.store h) := by
      rw [simpWalkLHF2.eq_def]
      cases hv : s₀.store.viewL? u with
      | none => intro v s₁ hr; rw [rm_get_bind] at hr; simp only [hv] at hr; cases hr
      | some w =>
        refine RepAt.getBind ?_ (fun σ _ hab => by simp only [hv, hab.ext.viewL? hv])
        simp only [hv]
        cases w <;> first | exact RepAt.pure hinv (lvL_of_view hinv.wf hv) | exact RepAt.throw
    exact ⟨hw, simpCall_of_walk _ _ _ hinv hw⟩
  | param n =>
    intro u s₀ hinv
    have hw : RepAt (simpWalkLHF2 (.param n) u) s₀ (fun h s => LvL s.store h) := by
      rw [simpWalkLHF2.eq_def]
      cases hv : s₀.store.viewL? u with
      | none => intro v s₁ hr; rw [rm_get_bind] at hr; simp only [hv] at hr; cases hr
      | some w =>
        refine RepAt.getBind ?_ (fun σ _ hab => by simp only [hv, hab.ext.viewL? hv])
        simp only [hv]
        cases w <;> first | exact RepAt.pure hinv (lvL_of_view hinv.wf hv) | exact RepAt.throw
    exact ⟨hw, simpCall_of_walk _ _ _ hinv hw⟩
  | succ l' ih =>
    intro u s₀ hinv
    have hw : RepAt (simpWalkLHF2 (.succ l') u) s₀ (fun h s => LvL s.store h) := by
      rw [simpWalkLHF2.eq_def]
      cases hv : s₀.store.viewL? u with
      | none => intro v s₁ hr; rw [rm_get_bind] at hr; simp only [hv] at hr; cases hr
      | some w =>
        refine RepAt.getBind ?_ (fun σ _ hab => by simp only [hv, hab.ext.viewL? hv])
        simp only [hv]
        cases w
        all_goals first | exact RepAt.throw | skip
        rename_i c
        exact RepAt.bind ((ih c s₀ hinv).1) (fun r s₁ _ hinv₁ hr _ => internLH_rep' _ s₁ hinv₁ (kidsOK_succ hr))
    exact ⟨hw, simpCall_of_walk _ _ _ hinv hw⟩
  | max la lb iha ihb =>
    intro u s₀ hinv
    have hw : RepAt (simpWalkLHF2 (.max la lb) u) s₀ (fun h s => LvL s.store h) := by
      rw [simpWalkLHF2.eq_def]
      cases hv : s₀.store.viewL? u with
      | none => intro v s₁ hr; rw [rm_get_bind] at hr; simp only [hv] at hr; cases hr
      | some w =>
        refine RepAt.getBind ?_ (fun σ _ hab => by simp only [hv, hab.ext.viewL? hv])
        simp only [hv]
        cases w
        all_goals first | exact RepAt.throw | skip
        rename_i a b
        exact RepAt.bind ((iha a s₀ hinv).2) (fun sa s₁ _ hinv₁ _ _ =>
          RepAt.bind ((ihb b s₁ hinv₁).2) (fun sb s₂ _ hinv₂ _ _ => combining_rep _ sa sb s₂ hinv₂))
    exact ⟨hw, simpCall_of_walk _ _ _ hinv hw⟩
  | imax la lb iha ihb =>
    intro u s₀ hinv
    have hw : RepAt (simpWalkLHF2 (.imax la lb) u) s₀ (fun h s => LvL s.store h) := by
      rw [simpWalkLHF2.eq_def]
      cases hv : s₀.store.viewL? u with
      | none => intro v s₁ hr; rw [rm_get_bind] at hr; simp only [hv] at hr; cases hr
      | some w =>
        refine RepAt.getBind ?_ (fun σ _ hab => by simp only [hv, hab.ext.viewL? hv])
        simp only [hv]
        cases w
        all_goals first | exact RepAt.throw | skip
        rename_i a b
        refine RepAt.bind ((iha a s₀ hinv).2) (fun sa s₁ _ hinv₁ hsa _ =>
          RepAt.bind ((ihb b s₁ hinv₁).2) (fun sb s₂ _ hinv₂ hsb hab₂ => ?_))
        split
        · exact RepAt.pure hinv₂ hsb
        · split
          · exact RepAt.pure hinv₂ hsb
          · exact combining_rep _ sa sb s₂ hinv₂
          · exact internLH_rep' _ s₂ hinv₂ (kidsOK_imax (hsa.ext hab₂.ext) hsb)
    exact ⟨hw, simpCall_of_walk _ _ _ hinv hw⟩

theorem simplify_rep (u : Handle) (s₀ : RState) (hinv : LvInv s₀) :
    RepAt (simplifyLHF2 u) s₀ (fun h s => LvL s.store h) := by
  rw [simplifyLHF2]
  cases hd : s₀.store.decodeL u with
  | none => intro v s₁ hr; rw [rm_get_bind] at hr; simp only [hd] at hr; cases hr
  | some l =>
    refine RepAt.getBind ?_ (fun σ _ hab => by simp only [hd, hab.ext.decodeL hd])
    simp only [hd]
    exact (simp_rep l u s₀ hinv).2

/-! ## `substLWF2` (a store walk) replays -/

theorem hzl {st : Store} {z : Handle} {Z : Level} (h : st.decodeL z = some Z) : st.decodeLList [z] = some [Z] := by
  show opt2 List.cons (st.decodeL z) (some []) = some [Z]
  rw [h]; rfl

theorem hasLP_ext {st st' : Store} (hx : NodesLe st st') {h : Handle} {v : Node} (hn : st.node? h = some v) :
    st'.hasLP h = st.hasLP h := by
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, -⟩ := hn
  unfold Store.hasLP Store.hdrD Store.hdr?
  rw [hx h ent he, he]

theorem view_of_lvL {st : Store} {h : Handle} (hl : LvL st h) : ∃ w, st.viewL? h = some w := by
  obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hl
  have hi := decodeL_inv hU
  cases U with
  | zero => exact ⟨_, hi⟩
  | succ _ => obtain ⟨_, h', -⟩ := hi; exact ⟨_, h'⟩
  | max _ _ => obtain ⟨_, _, h', -⟩ := hi; exact ⟨_, h'⟩
  | imax _ _ => obtain ⟨_, _, h', -⟩ := hi; exact ⟨_, h'⟩
  | param _ => obtain ⟨_, h', -⟩ := hi; exact ⟨_, h'⟩

/-- **`substLWF2` replays**: a successful walk from `st` ending in `st'`, run again on a `WF` store above `st'`,
gives the same handle and changes nothing. -/
theorem substLW_replay {p z : Handle} {P : Name} {Z : Level} :
    ∀ (U : Level) (u : Handle) (st : Store) (r : Handle) (st' : Store),
    st.WF → st.decodeN p = some P → st.decodeL z = some Z → st.decodeL u = some U →
    substLWF2 st [p] [z] u = some (r, st') →
    ∀ st₂ : Store, st₂.WF → NodesLe st' st₂ → substLWF2 st₂ [p] [z] u = some (r, st₂) := by
  intro U
  induction U with
  | zero =>
    intro u st r st' hwf hp hz hu hrun st₂ hwf₂ hx₂
    obtain ⟨-, hx, -⟩ := substLW_spec_extF2 _ u st r st' hwf (.cons hp .nil) (hzl hz) hu hrun
    have hx₀ := NodesLe.trans hx.nodes hx₂
    have hva : st.viewL? u = some .zero := decodeL_inv hu
    have hlp := hasLP_ext hx₀ (node?_of_viewL hva)
    rw [substLWF2] at hrun ⊢
    rw [hlp]
    split at hrun
    · rename_i hc; cases hrun; rw [ite_eq_left hc]
    · rename_i hc
      rw [ite_eq_right hc, hx₀.viewL? hva]
      simp only [hva] at hrun
      cases hrun; rfl
  | param n =>
    intro u st r st' hwf hp hz hu hrun st₂ hwf₂ hx₂
    obtain ⟨-, hx, -⟩ := substLW_spec_extF2 _ u st r st' hwf (.cons hp .nil) (hzl hz) hu hrun
    have hx₀ := NodesLe.trans hx.nodes hx₂
    obtain ⟨nh, hva, -, -⟩ := decodeL_inv hu
    have hlp := hasLP_ext hx₀ (node?_of_viewL hva)
    rw [substLWF2] at hrun ⊢
    rw [hlp]
    split at hrun
    · rename_i hc; cases hrun; rw [ite_eq_left hc]
    · rename_i hc
      rw [ite_eq_right hc, hx₀.viewL? hva]
      simp only [hva] at hrun
      cases hrun; rfl
  | succ U' ih =>
    intro u st r st' hwf hp hz hu hrun st₂ hwf₂ hx₂
    obtain ⟨-, hx, -⟩ := substLW_spec_extF2 _ u st r st' hwf (.cons hp .nil) (hzl hz) hu hrun
    have hx₀ := NodesLe.trans hx.nodes hx₂
    obtain ⟨a, hva, halt, hda⟩ := decodeL_inv hu
    have hlp := hasLP_ext hx₀ (node?_of_viewL hva)
    rw [substLWF2] at hrun ⊢
    rw [hlp]
    split at hrun
    · rename_i hc; cases hrun; rw [ite_eq_left hc]
    · rename_i hc
      rw [ite_eq_right hc, hx₀.viewL? hva]
      simp only [hva, dite_eq_left halt] at hrun ⊢
      cases hs : substLWF2 st [p] [z] a with
      | none => rw [hs] at hrun; cases hrun
      | some q =>
        obtain ⟨a', st₁⟩ := q
        simp only [hs] at hrun
        obtain ⟨hwf₁, -, hd₁⟩ := substLW_spec_extF2 U' a st a' st₁ hwf (.cons hp .nil) (hzl hz) hda hs
        obtain ⟨-, hx₁', hn, -⟩ := intern2_spec hwf₁ (kidsOK_succ (by unfold LvL; rw [hd₁]; rfl)) hrun
        rw [ih a st a' st₁ hwf hp hz hda hs st₂ hwf₂ (NodesLe.trans hx₁'.nodes hx₂)]
        exact intern2_found hwf₂ (hx₂.node? hn)
  | max U₁ U₂ ih₁ ih₂ =>
    intro u st r st' hwf hp hz hu hrun st₂ hwf₂ hx₂
    obtain ⟨-, hx, -⟩ := substLW_spec_extF2 _ u st r st' hwf (.cons hp .nil) (hzl hz) hu hrun
    have hx₀ := NodesLe.trans hx.nodes hx₂
    obtain ⟨a, b, hva, halt, hblt, hda, hdb⟩ := decodeL_inv hu
    have hlp := hasLP_ext hx₀ (node?_of_viewL hva)
    rw [substLWF2] at hrun ⊢
    rw [hlp]
    split at hrun
    · rename_i hc; cases hrun; rw [ite_eq_left hc]
    · rename_i hc
      rw [ite_eq_right hc, hx₀.viewL? hva]
      simp only [hva, dite_eq_left halt, dite_eq_left hblt] at hrun ⊢
      cases hs : substLWF2 st [p] [z] a with
      | none => rw [hs] at hrun; cases hrun
      | some q =>
        obtain ⟨a', st₁⟩ := q
        simp only [hs] at hrun
        obtain ⟨hwf₁, hx₁, hd₁⟩ := substLW_spec_extF2 U₁ a st a' st₁ hwf (.cons hp .nil) (hzl hz) hda hs
        cases hs' : substLWF2 st₁ [p] [z] b with
        | none => rw [hs'] at hrun; cases hrun
        | some q' =>
          obtain ⟨b', st₃⟩ := q'
          simp only [hs'] at hrun
          obtain ⟨hwf₃, hx₃, hd₃⟩ := substLW_spec_extF2 U₂ b st₁ b' st₃ hwf₁ (.cons (decodeN_ext hx₁ hp) .nil)
            (hzl (decodeL_ext hx₁ hz)) (decodeL_ext hx₁ hdb) hs'
          obtain ⟨-, hx₃', hn, -⟩ := intern2_spec hwf₃
            (kidsOK_max (by unfold LvL; rw [decodeL_ext hx₃ hd₁]; rfl) (by unfold LvL; rw [hd₃]; rfl)) hrun
          rw [ih₁ a st a' st₁ hwf hp hz hda hs st₂ hwf₂ (NodesLe.trans hx₃.nodes (NodesLe.trans hx₃'.nodes hx₂))]
          simp only []
          rw [ih₂ b st₁ b' st₃ hwf₁ (decodeN_ext hx₁ hp) (decodeL_ext hx₁ hz) (decodeL_ext hx₁ hdb) hs' st₂ hwf₂
            (NodesLe.trans hx₃'.nodes hx₂)]
          exact intern2_found hwf₂ (hx₂.node? hn)
  | imax U₁ U₂ ih₁ ih₂ =>
    intro u st r st' hwf hp hz hu hrun st₂ hwf₂ hx₂
    obtain ⟨-, hx, -⟩ := substLW_spec_extF2 _ u st r st' hwf (.cons hp .nil) (hzl hz) hu hrun
    have hx₀ := NodesLe.trans hx.nodes hx₂
    obtain ⟨a, b, hva, halt, hblt, hda, hdb⟩ := decodeL_inv hu
    have hlp := hasLP_ext hx₀ (node?_of_viewL hva)
    rw [substLWF2] at hrun ⊢
    rw [hlp]
    split at hrun
    · rename_i hc; cases hrun; rw [ite_eq_left hc]
    · rename_i hc
      rw [ite_eq_right hc, hx₀.viewL? hva]
      simp only [hva, dite_eq_left halt, dite_eq_left hblt] at hrun ⊢
      cases hs : substLWF2 st [p] [z] a with
      | none => rw [hs] at hrun; cases hrun
      | some q =>
        obtain ⟨a', st₁⟩ := q
        simp only [hs] at hrun
        obtain ⟨hwf₁, hx₁, hd₁⟩ := substLW_spec_extF2 U₁ a st a' st₁ hwf (.cons hp .nil) (hzl hz) hda hs
        cases hs' : substLWF2 st₁ [p] [z] b with
        | none => rw [hs'] at hrun; cases hrun
        | some q' =>
          obtain ⟨b', st₃⟩ := q'
          simp only [hs'] at hrun
          obtain ⟨hwf₃, hx₃, hd₃⟩ := substLW_spec_extF2 U₂ b st₁ b' st₃ hwf₁ (.cons (decodeN_ext hx₁ hp) .nil)
            (hzl (decodeL_ext hx₁ hz)) (decodeL_ext hx₁ hdb) hs'
          obtain ⟨-, hx₃', hn, -⟩ := intern2_spec hwf₃
            (kidsOK_imax (by unfold LvL; rw [decodeL_ext hx₃ hd₁]; rfl) (by unfold LvL; rw [hd₃]; rfl)) hrun
          rw [ih₁ a st a' st₁ hwf hp hz hda hs st₂ hwf₂ (NodesLe.trans hx₃.nodes (NodesLe.trans hx₃'.nodes hx₂))]
          simp only []
          rw [ih₂ b st₁ b' st₃ hwf₁ (decodeN_ext hx₁ hp) (decodeL_ext hx₁ hz) (decodeL_ext hx₁ hdb) hs' st₂ hwf₂
            (NodesLe.trans hx₃'.nodes hx₂)]
          exact intern2_found hwf₂ (hx₂.node? hn)

/-! ## `substSimpLHF2` -/

theorem substSimp_rep (p z u : Handle) (s₀ : RState) (hinv : LvInv s₀) (hp : (s₀.store.decodeN p).isSome = true)
    (hz : LvL s₀.store z) (hu : LvL s₀.store u) :
    RepAt (substSimpLHF2 p z u) s₀ (fun h s => LvL s.store h) := by
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp hp
  obtain ⟨Z, hZ⟩ := Option.isSome_iff_exists.mp hz
  obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hu
  intro v s₂ hrun
  cases hs : substLWF2 s₀.store [p] [z] u with
  | none => rw [substSimpLHF2, rm_get_bind] at hrun; simp only [hs] at hrun; cases hrun
  | some q =>
    obtain ⟨h, st'⟩ := q
    rw [ConLecheX86.F2.Prove.Lvl.LeqModel.substSimp_ok hs] at hrun
    obtain ⟨hwf', hx, -⟩ := substLW_spec_extF2 U u s₀.store h st' hinv.wf (.cons hP .nil) (hzl hZ) hU hs
    have hinv₁ : LvInv { s₀ with store := st' } := ⟨hwf', fun a b hab => (hinv.back a b hab).ext hx.nodes⟩
    obtain ⟨hi2, hq2, hab2, hr2⟩ := simplify_rep h _ hinv₁ v s₂ hrun
    refine ⟨hi2, hq2, ⟨NodesLe.trans hx.nodes hab2.ext, fun a b hab => hab2.ls a b hab⟩, fun σ hσ hab => ?_⟩
    have hs₂ : substLWF2 σ.store [p] [z] u = some (h, σ.store) :=
      substLW_replay U u s₀.store h st' hinv.wf hP hZ hU hs σ.store hσ (NodesLe.trans hab2.ext hab.ext)
    rw [ConLecheX86.F2.Prove.Lvl.LeqModel.substSimp_ok hs₂]
    exact hr2 σ hσ hab

/-! ## The comparison -/

section leq

open ConLecheX86.F2.Prove.Lvl.LeqModel (ir_unfold rc byCases_eq)

theorem rc_up {s σ : RState} (hwf : s.store.WF) (hx : NodesLe s.store σ.store) {l : Handle} {vl : NodeL}
    (hl : s.store.viewL? l = some vl) : rc σ vl = rc s vl := by
  cases vl with
  | imax a b =>
    obtain ⟨-, hb⟩ := kid_imax hwf hl
    obtain ⟨w, hw⟩ := view_of_lvL hb
    simp only [rc]; rw [hw, hx.viewL? hw]
  | _ => rfl

theorem byCases_rep (n : Nat)
    (IH : ∀ l r d s, LvInv s → RepAt (leqCoreLHF2 n l r d) s (fun _ _ => True))
    (q p l r : Handle) (d : Int) (s₀ : RState) (hinv : LvInv s₀) (hq : s₀.store.viewL? q = some (.param p))
    (hl : LvL s₀.store l) (hr : LvL s₀.store r) :
    RepAt (byCasesLHF2 n q p l r d) s₀ (fun _ _ => True) := by
  rw [byCases_eq]
  have hq0 : LvL s₀.store q := lvL_of_view hinv.wf hq
  have hpn := kid_param hinv.wf hq
  have hpn' : ∀ {st : Store}, NodesLe s₀.store st → (st.decodeN p).isSome = true := fun hx => by
    obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp hpn
    rw [hx.decodeN hP]; rfl
  refine RepAt.bind (internLH_rep' _ s₀ hinv kidsOK_zero) (fun z s₁ _ hinv₁ hz hab₁ => ?_)
  refine RepAt.bind (substSimp_rep p z l s₁ hinv₁ (hpn' hab₁.ext) hz (hl.ext hab₁.ext))
    (fun l₀ s₂ _ hinv₂ hl₀ hab₂ => ?_)
  have h02 := hab₁.trans hab₂
  refine RepAt.bind (substSimp_rep p z r s₂ hinv₂ (hpn' h02.ext) (hz.ext hab₂.ext) (hr.ext h02.ext))
    (fun r₀ s₃ _ hinv₃ hr₀ hab₃ => ?_)
  have h03 := h02.trans hab₃
  refine RepAt.bind (IH l₀ r₀ d s₃ hinv₃) (fun o s₄ _ hinv₄ _ hab₄ => ?_)
  have h04 := h03.trans hab₄
  split
  · refine RepAt.bind (internLH_rep' _ s₄ hinv₄ (kidsOK_succ (hq0.ext h04.ext)))
      (fun sq s₅ _ hinv₅ hsq hab₅ => ?_)
    have h05 := h04.trans hab₅
    refine RepAt.bind (substSimp_rep p sq l s₅ hinv₅ (hpn' h05.ext) hsq (hl.ext h05.ext))
      (fun ls s₆ _ hinv₆ _ hab₆ => ?_)
    have h06 := h05.trans hab₆
    refine RepAt.bind (substSimp_rep p sq r s₆ hinv₆ (hpn' h06.ext) (hsq.ext hab₆.ext) (hr.ext h06.ext))
      (fun rs s₇ _ hinv₇ _ _ => ?_)
    exact IH ls rs d s₇ hinv₇
  · exact RepAt.pure hinv₄ trivial

theorem imax_rep (n : Nat)
    (IH : ∀ l r d s, LvInv s → RepAt (leqCoreLHF2 n l r d) s (fun _ _ => True))
    (l r : Handle) (vl vr : NodeL) (d : Int) (s₀ : RState) (hinv : LvInv s₀)
    (hl : s₀.store.viewL? l = some vl) (hr : s₀.store.viewL? r = some vr) :
    RepAt (imaxRulesLHF2 n l r vl vr d) s₀ (fun _ _ => True) := by
  refine RepAt.of_eq ?_ (ir_unfold n l r d s₀ vl vr) (fun σ _ hab => by
    rw [ir_unfold, rc_up hinv.wf hab.ext hl, rc_up hinv.wf hab.ext hr])
  have hl0 := lvL_of_view hinv.wf hl
  have hr0 := lvL_of_view hinv.wf hr
  generalize hcl : rc s₀ vl = cl
  generalize hcr : rc s₀ vr = cr
  split
  · rename_i x q p
    simp only [rc] at hcl
    exact byCases_rep n IH q p l r d s₀ hinv hcl hl0 hr0
  · rename_i x q p _
    simp only [rc] at hcr
    exact byCases_rep n IH q p l r d s₀ hinv hcr hl0 hr0
  · rename_i a b x y _
    simp only [rc] at hcl
    obtain ⟨ha, hb⟩ := kid_imax hinv.wf hl
    have hy := (kid_imax hinv.wf hcl).2
    refine RepAt.bind (internLH_rep' _ s₀ hinv (kidsOK_imax ha hy)) (fun t s₁ _ hinv₁ ht hab₁ => ?_)
    refine RepAt.bind (internLH_rep' _ s₁ hinv₁ (kidsOK_max ht (hb.ext hab₁.ext))) (fun m s₂ _ hinv₂ _ _ => ?_)
    exact IH m r d s₂ hinv₂
  · rename_i a b x y _ _
    simp only [rc] at hcl
    obtain ⟨ha, -⟩ := kid_imax hinv.wf hl
    obtain ⟨hx, hy⟩ := kid_max hinv.wf hcl
    refine RepAt.bind (internLH_rep' _ s₀ hinv (kidsOK_imax ha hx)) (fun t₁ s₁ _ hinv₁ ht₁ hab₁ => ?_)
    refine RepAt.bind (internLH_rep' _ s₁ hinv₁ (kidsOK_imax (ha.ext hab₁.ext) (hy.ext hab₁.ext)))
      (fun t₂ s₂ _ hinv₂ ht₂ hab₂ => ?_)
    refine RepAt.bind (internLH_rep' _ s₂ hinv₂ (kidsOK_max (ht₁.ext hab₂.ext) ht₂)) (fun m s₃ _ hinv₃ _ _ => ?_)
    refine RepAt.bind (simplify_rep m s₃ hinv₃) (fun ms s₄ _ hinv₄ _ _ => ?_)
    exact IH ms r d s₄ hinv₄
  · rename_i x c j k _ _ _
    simp only [rc] at hcr
    obtain ⟨hx, hc⟩ := kid_imax hinv.wf hr
    have hk := (kid_imax hinv.wf hcr).2
    refine RepAt.bind (internLH_rep' _ s₀ hinv (kidsOK_imax hx hk)) (fun t s₁ _ hinv₁ ht hab₁ => ?_)
    refine RepAt.bind (internLH_rep' _ s₁ hinv₁ (kidsOK_max ht (hc.ext hab₁.ext))) (fun m s₂ _ hinv₂ _ _ => ?_)
    exact IH l m d s₂ hinv₂
  · rename_i x c j k _ _ _ _
    simp only [rc] at hcr
    obtain ⟨hx, -⟩ := kid_imax hinv.wf hr
    obtain ⟨hj, hk⟩ := kid_max hinv.wf hcr
    refine RepAt.bind (internLH_rep' _ s₀ hinv (kidsOK_imax hx hj)) (fun t₁ s₁ _ hinv₁ ht₁ hab₁ => ?_)
    refine RepAt.bind (internLH_rep' _ s₁ hinv₁ (kidsOK_imax (hx.ext hab₁.ext) (hk.ext hab₁.ext)))
      (fun t₂ s₂ _ hinv₂ ht₂ hab₂ => ?_)
    refine RepAt.bind (internLH_rep' _ s₂ hinv₂ (kidsOK_max (ht₁.ext hab₂.ext) ht₂)) (fun m s₃ _ hinv₃ _ _ => ?_)
    refine RepAt.bind (simplify_rep m s₃ hinv₃) (fun ms s₄ _ hinv₄ _ _ => ?_)
    exact IH l ms d s₄ hinv₄
  · exact RepAt.pure hinv trivial

theorem rest_rep (n : Nat)
    (IH : ∀ l r d s, LvInv s → RepAt (leqCoreLHF2 n l r d) s (fun _ _ => True))
    (l r : Handle) (vl vr : NodeL) (d : Int) (s₀ : RState) (hinv : LvInv s₀)
    (hl : s₀.store.viewL? l = some vl) (hr : s₀.store.viewL? r = some vr) :
    RepAt (restLHF2 n l r vl vr d) s₀ (fun _ _ => True) := by
  rw [restLHF2.eq_def]
  split
  all_goals first
    | exact RepAt.pure hinv trivial
    | exact IH _ _ _ s₀ hinv
    | exact imax_rep n IH l r _ _ d s₀ hinv hl hr
    | exact RepAt.bind (IH _ _ _ s₀ hinv) (fun o s₁ _ hinv₁ _ _ => by
        split
        · exact IH _ _ _ s₁ hinv₁
        · exact RepAt.pure hinv₁ trivial)
    | (split
       · exact RepAt.pure hinv trivial
       · exact imax_rep n IH l r _ _ d s₀ hinv hl hr)

/-- **The comparison replays**, at every fuel. -/
theorem leq_rep : ∀ (n : Nat) (l r : Handle) (d : Int) (s₀ : RState), LvInv s₀ →
    RepAt (leqCoreLHF2 n l r d) s₀ (fun _ _ => True) := by
  intro n
  induction n with
  | zero =>
    intro l r d s₀ hinv v s₁ hrun
    rw [leqCore_zero] at hrun
    cases hrun
    exact ⟨hinv, trivial, LvAbove.refl _, fun σ _ _ => leqCore_zero _ _ _ _⟩
  | succ n ih =>
    intro l r d s₀ hinv
    cases hl : s₀.store.viewL? l with
    | none =>
      intro v s₁ hrun; rw [leqCoreLHF2, rm_get_bind] at hrun; simp only [hl] at hrun; cases hrun
    | some vl =>
      cases hr : s₀.store.viewL? r with
      | none =>
        intro v s₁ hrun; rw [leqCoreLHF2, rm_get_bind] at hrun; simp only [hl, hr] at hrun; cases hrun
      | some vr =>
        refine RepAt.of_eq ?_ (leqCore_succ n l r d s₀ hl hr)
          (fun σ _ hab => leqCore_succ n l r d σ (hab.ext.viewL? hl) (hab.ext.viewL? hr))
        split
        · exact RepAt.pure hinv trivial
        · split
          · exact RepAt.pure hinv trivial
          · exact rest_rep n ih l r vl vr d s₀ hinv hl hr

end leq

/-- **LEQ-REPLAY**: a successful comparison from a state with the start condition ends above it with the start
condition, and from every state above its end whose store is `WF` returns the same answer and changes nothing. -/
theorem leq_replay {n l r : Nat} {d : Int} {s₀ s₁ : RState} {v : Option Bool}
    (h : leqCoreLHF2 n l r d s₀ = .ok (v, s₁)) (hinv : LvInv s₀) :
    LvInv s₁ ∧ LvAbove s₀ s₁ ∧ ∀ σ : RState, σ.store.WF → LvAbove s₁ σ → leqCoreLHF2 n l r d σ = .ok (v, σ) := by
  obtain ⟨a, -, c, e⟩ := leq_rep n l r d s₀ hinv v s₁ h
  exact ⟨a, c, e⟩

/-! ## From the machine's image -/

open ConLecheX86.F2.Prove.Lvl.LvlC (LsRel)

/-- The start condition from `WF` and the lsimp cells' relation. -/
theorem LvInv.of_lsRel {σ : RState} {us : List (BitVec 32)} (hwf : σ.store.WF) (hl : LsRel σ us) : LvInv σ :=
  ⟨hwf, fun u v h => by
    obtain ⟨lu, -, hv⟩ := hl.back u v h
    unfold LvL; rw [hv]; rfl⟩

/-- `σ'` is above `σ` when the store extends and every old level node's lsimp cell (unit `h + 4`) is kept. -/
theorem LvAbove.of_lsRel {σ σ' : RState} {us us' : List (BitVec 32)} (hl : LsRel σ us) (hl' : LsRel σ' us')
    (hx : NodesLe σ.store σ'.store) (hc : ∀ h, IsL σ.store h → us'.getD (h + 4) 0#32 = us.getD (h + 4) 0#32) :
    LvAbove σ σ' := by
  refine ⟨hx, fun u v h => ?_⟩
  obtain ⟨w, hw⟩ := hl.dom u v h
  have hu' : IsL σ'.store u := ⟨w, hx.viewL? hw⟩
  rw [hl'.cell u hu', hc u ⟨w, hw⟩, ← hl.cell u ⟨w, hw⟩]
  exact h

end ConLecheX86.Hand.LlqReplay

namespace ConLecheX86.Hand.LlqReplay

/-! ## The table's promise (statement; lemmas below) -/

/-- Slot `i`'s key word `l | r << 32` (word `4 i`). -/
def llqKey (q : List (BitVec 64)) (i : Nat) : BitVec 64 := q.getD (4 * i) 0#64
/-- Slot `i`'s diff (word `4 i + 1`, read as a signed 64-bit value). -/
def llqDiff (q : List (BitVec 64)) (i : Nat) : BitVec 64 := q.getD (4 * i + 1) 0#64
/-- Slot `i`'s fuel (low half) and code (high half) (word `4 i + 2`). -/
def llqFC (q : List (BitVec 64)) (i : Nat) : BitVec 64 := q.getD (4 * i + 2) 0#64

/-- **What a slot of the table promises**: for every slot with a nonzero key, the comparison of the key's two
handles at the slot's fuel and diff, run from `σ`, returns `.ok (v, σ)` and the slot's code is `ocode v`. -/
def LlqOK (σ : RState) (q : List (BitVec 64)) : Prop :=
  ∀ i, llqKey q i ≠ 0#64 → ∃ v, leqCoreLHF2 (lo32 (llqFC q i)) (lo32 (llqKey q i)) (hi32 (llqKey q i))
    (llqDiff q i).toInt σ = .ok (v, σ) ∧ hi32 (llqFC q i) = ocode v

end ConLecheX86.Hand.LlqReplay

namespace ConLecheX86.Hand.LlqReplay

/-! ## The table's lemmas -/

theorem LlqOK.zero (σ : RState) (n : Nat) : LlqOK σ (List.replicate n 0#64) := by
  intro i hk
  exfalso; apply hk
  unfold llqKey
  rw [List.getD_eq_getElem?_getD]
  cases h : (List.replicate n 0#64)[4 * i]? with
  | none => rfl
  | some w => exact List.eq_of_mem_replicate (List.mem_of_getElem? h)

/-- **The table stays true when the state goes up.** -/
theorem LlqOK.up {σ σ' : RState} {q : List (BitVec 64)} (h : LlqOK σ q) (hinv : LvInv σ) (hwf : σ'.store.WF)
    (hab : LvAbove σ σ') : LlqOK σ' q := by
  intro i hk
  obtain ⟨v, hr, hc⟩ := h i hk
  exact ⟨v, (leq_replay hr hinv).2.2 σ' hwf hab, hc⟩

end ConLecheX86.Hand.LlqReplay

namespace ConLecheX86.Hand.LlqReplay

open ConLecheX86.F2.Prove.Lvl.LeqModel (rm_ite)
open ConLecheX86.F2.Prove.Lvl.EquivRun (eqv_same eqvL_nil eqvL_nil_cons eqvL_cons_nil eqvL_cons_true eqvL_cons_stop)

theorem putEqv_inv {s : RState} (k : Handle × Handle) (b : Bool) (hinv : LvInv s) : LvInv (s.putEqv k b) :=
  ⟨hinv.wf, hinv.back⟩

theorem putEqv_above (s : RState) (k : Handle × Handle) (b : Bool) : LvAbove s (s.putEqv k b) :=
  ⟨NodesLe.refl _, fun _ _ h => h⟩

/-- A write of the state followed by a return. -/
theorem modify_bind_pure {α : Type} {f : RState → RState} {a : α} {t s' : RState} {r : α}
    (h : ((modify f : RM Unit) >>= fun _ => (pure a : RM α)) t = .ok (r, s')) : r = a ∧ s' = f t := by
  have e : ((modify f : RM Unit) >>= fun _ => (pure a : RM α)) t = .ok (a, f t) := rfl
  rw [e] at h
  cases h
  exact ⟨rfl, rfl⟩

theorem throw_ok' {α : Type} {e : Stop} {s s' : RState} {r : α} (h : (throw e : RM α) s = .ok (r, s')) : False := by
  cases h

/-- **`leqSplitLHF2` goes up**: a successful run from a state with the start condition ends in a state with the
start condition, above the start. -/
theorem leqSplit_above : ∀ (n : Nat) {l r : Handle} {s s' : RState} {o : Option Bool}, LvInv s → LvL s.store l →
    LvL s.store r → leqSplitLHF2 n l r s = .ok (o, s') → LvInv s' ∧ LvAbove s s' := by
  have done : ∀ {o o' : Option Bool} {s s' s₁ : RState}, LvInv s₁ → LvAbove s s₁ →
      (pure o : RM (Option Bool)) s₁ = .ok (o', s') → LvInv s' ∧ LvAbove s s' := by
    intro o o' s s' s₁ hi ha h
    rw [rm_pure] at h
    cases h
    exact ⟨hi, ha⟩
  intro n
  induction n with
  | zero =>
    intro l r s s' o hinv hl hr h
    rw [leqSplitLHF2.eq_def] at h
    obtain ⟨c, s₁, h1, h⟩ := bind_ok h
    obtain ⟨i1, a1, -⟩ := leq_replay h1 hinv
    rcases c with _ | _ | _
    · exact (throw_ok' h).elim
    · simp only at h
      rw [rm_get_bind] at h
      generalize (pivotAtLH s₁.store l).or (pivotAtLH s₁.store r) = pv at h
      cases pv with
      | none => exact done i1 a1 h
      | some q => exact (throw_ok' h).elim
    · exact done i1 a1 h
  | succ n ih =>
    intro l r s s' o hinv hl hr h
    rw [leqSplitLHF2.eq_def] at h
    obtain ⟨c, s₁, h1, h⟩ := bind_ok h
    obtain ⟨i1, a1, -⟩ := leq_replay h1 hinv
    rcases c with _ | _ | _
    · exact (throw_ok' h).elim
    · simp only at h
      rw [rm_get_bind] at h
      generalize (pivotAtLH s₁.store l).or (pivotAtLH s₁.store r) = pv at h
      cases pv with
      | none => exact done i1 a1 h
      | some q =>
        simp only at h
        cases hq : s₁.store.viewL? q with
        | none => rw [hq] at h; exact (throw_ok' h).elim
        | some vq =>
          rw [hq] at h
          cases vq with
          | param p =>
            simp only at h
            have hq0 : LvL s₁.store q := lvL_of_view i1.wf hq
            have hpn := kid_param i1.wf hq
            have hpn' : ∀ {st : Store}, NodesLe s₁.store st → (st.decodeN p).isSome = true := fun hx => by
              obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp hpn
              rw [hx.decodeN hP]; rfl
            have hl1 := hl.ext a1.ext
            have hr1 := hr.ext a1.ext
            obtain ⟨z, s₂, h2, h⟩ := bind_ok h
            obtain ⟨i2, hz, a2, -⟩ := internLH_rep' _ s₁ i1 kidsOK_zero _ _ h2
            obtain ⟨l₀, s₃, h3, h⟩ := bind_ok h
            obtain ⟨i3, hl₀, a3, -⟩ := substSimp_rep p z l s₂ i2 (hpn' a2.ext) hz (hl1.ext a2.ext) _ _ h3
            have a23 := a2.trans a3
            obtain ⟨r₀, s₄, h4, h⟩ := bind_ok h
            obtain ⟨i4, hr₀, a4, -⟩ :=
              substSimp_rep p z r s₃ i3 (hpn' a23.ext) (hz.ext a3.ext) (hr1.ext a23.ext) _ _ h4
            have a24 := a23.trans a4
            obtain ⟨o₁, s₅, h5, h⟩ := bind_ok h
            obtain ⟨i5, a5⟩ := ih i4 (hl₀.ext a4.ext) hr₀ h5
            have a25 := a24.trans a5
            rcases o₁ with _ | _ | _
            · exact done i5 (a1.trans a25) h
            · exact done i5 (a1.trans a25) h
            · simp only at h
              obtain ⟨sq, s₆, h6, h⟩ := bind_ok h
              obtain ⟨i6, hsq, a6, -⟩ := internLH_rep' _ s₅ i5 (kidsOK_succ (hq0.ext a25.ext)) _ _ h6
              have a26 := a25.trans a6
              obtain ⟨ls, s₇, h7, h⟩ := bind_ok h
              obtain ⟨i7, hls, a7, -⟩ :=
                substSimp_rep p sq l s₆ i6 (hpn' a26.ext) hsq (hl1.ext a26.ext) _ _ h7
              have a27 := a26.trans a7
              obtain ⟨rs, s₈, h8, h⟩ := bind_ok h
              obtain ⟨i8, hrs, a8, -⟩ :=
                substSimp_rep p sq r s₇ i7 (hpn' a27.ext) (hsq.ext a7.ext) (hr1.ext a27.ext) _ _ h8
              obtain ⟨i9, a9⟩ := ih i8 (hls.ext a8.ext) hrs h
              exact ⟨i9, a1.trans ((a27.trans a8).trans a9)⟩
          | _ => exact (throw_ok' h).elim
    · exact done i1 a1 h

/-- **`isEquivLHF2` goes up**: a successful run from a state with the start condition ends in a state with the
start condition, above the start (every store node and every `lsimp` answer kept). -/
theorem isEquiv_above {u v : Handle} {s s' : RState} {r : Option Bool} (hinv : LvInv s)
    (h : isEquivLHF2 u v s = .ok (r, s')) : LvInv s' ∧ LvAbove s s' := by
  by_cases huv : u = v
  · subst huv
    rw [eqv_same] at h
    cases h
    exact ⟨hinv, LvAbove.refl _⟩
  have hb : (u == v) = false := by simp [huv]
  unfold isEquivLHF2 at h
  rw [rm_ite] at h
  simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
  rw [rm_get_bind] at h
  cases hq : s.eqv.get? (u, v) with
  | some b =>
    simp only [hq] at h
    rw [rm_pure] at h
    cases h
    exact ⟨hinv, LvAbove.refl _⟩
  | none =>
    simp only [hq] at h
    obtain ⟨u', s₁, h1, h⟩ := bind_ok h
    obtain ⟨i1, q1, a1, -⟩ := simplify_rep u s hinv _ _ h1
    obtain ⟨v', s₂, h2, h⟩ := bind_ok h
    obtain ⟨i2, q2, a2, -⟩ := simplify_rep v s₁ i1 _ _ h2
    have a12 : LvAbove s s₂ := a1.trans a2
    rw [rm_ite] at h
    split at h
    · rw [rm_bind_ok (rm_pure (some true) s₂)] at h
      have it := i2
      have at_ := a12
      have hk := h
      (first | split at hk | dsimp only at hk
       all_goals first
         | (obtain ⟨rfl, rfl⟩ := modify_bind_pure hk
            exact ⟨putEqv_inv _ _ it, at_.trans (putEqv_above _ _ _)⟩)
         | (rw [rm_pure] at hk
            cases hk
            exact ⟨it, at_⟩))
    · rw [rm_get_bind] at h
      split at h
      ·
        rw [rm_bind_ok (rm_pure _ s₂)] at h
        have it := i2
        have at_ := a12
        have hk := h
        (first | split at hk | dsimp only at hk
         all_goals first
           | (obtain ⟨rfl, rfl⟩ := modify_bind_pure hk
              exact ⟨putEqv_inv _ _ it, at_.trans (putEqv_above _ _ _)⟩)
           | (rw [rm_pure] at hk
              cases hk
              exact ⟨it, at_⟩))
      · obtain ⟨o1, t1, g1, g⟩ := bind_ok h
        have q1' := q1.ext a2.ext
        obtain ⟨j1, b1⟩ := leqSplit_above _ i2 q1' q2 g1
        split at g
        · obtain ⟨o2, t2, g2, g'⟩ := bind_ok g
          obtain ⟨j2, b2⟩ := leqSplit_above _ j1 (q2.ext b1.ext) (q1'.ext b1.ext) g2
          have it := j2
          have at_ := a12.trans (b1.trans b2)
          have hk := g'
          (first | split at hk | dsimp only at hk
           all_goals first
             | (obtain ⟨rfl, rfl⟩ := modify_bind_pure hk
                exact ⟨putEqv_inv _ _ it, at_.trans (putEqv_above _ _ _)⟩)
             | (rw [rm_pure] at hk
                cases hk
                exact ⟨it, at_⟩))
        · rw [rm_bind_ok (rm_pure _ t1)] at g
          have it := j1
          have at_ := a12.trans b1
          have hk := g
          (first | split at hk | dsimp only at hk
           all_goals first
             | (obtain ⟨rfl, rfl⟩ := modify_bind_pure hk
                exact ⟨putEqv_inv _ _ it, at_.trans (putEqv_above _ _ _)⟩)
             | (rw [rm_pure] at hk
                cases hk
                exact ⟨it, at_⟩))

/-- **`isEquivListLHF2` goes up**: the same for the pointwise compare of two handle lists. -/
theorem isEquivList_above : ∀ (us vs : List Handle) {s s' : RState} {r : Option Bool}, LvInv s →
    isEquivListLHF2 us vs s = .ok (r, s') → LvInv s' ∧ LvAbove s s'
  | [], [], s, s', r, hinv, h => by
    rw [eqvL_nil] at h
    cases h
    exact ⟨hinv, LvAbove.refl _⟩
  | [], v :: vs, s, s', r, hinv, h => by
    rw [eqvL_nil_cons] at h
    cases h
    exact ⟨hinv, LvAbove.refl _⟩
  | u :: us, [], s, s', r, hinv, h => by
    rw [eqvL_cons_nil] at h
    cases h
    exact ⟨hinv, LvAbove.refl _⟩
  | u :: us, v :: vs, s, s', r, hinv, h => by
    cases hc : isEquivLHF2 u v s with
    | error e =>
      simp only [isEquivListLHF2, bind, StateT.bind, Except.bind, hc] at h
      cases h
    | ok p =>
      obtain ⟨o, t⟩ := p
      obtain ⟨i1, a1⟩ := isEquiv_above hinv hc
      by_cases ho : o = some true
      · subst ho
        rw [eqvL_cons_true hc] at h
        obtain ⟨i2, a2⟩ := isEquivList_above us vs i1 h
        exact ⟨i2, a1.trans a2⟩
      · rw [eqvL_cons_stop hc ho] at h
        cases h
        exact ⟨i1, a1⟩

end ConLecheX86.Hand.LlqReplay
