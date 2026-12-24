import ConLecheX86.Prove.F11.EnvKeepRead
import ConLecheX86.M3a.Asks

open Kraken.X64

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Link.Rerun

namespace ConLecheX86.Prove.F11.ExtKeep

/-! ## The relation -/

/-- **Every node of the store lies below `top`** (the half of `Store.WF` that `Store.Ext` across an
`addNode` needs). -/
def TopOK (st : Store) : Prop :=
  ∀ (g : Handle) (ent : Entry), st.nodes[g]? = some ent → g < st.top

/-- **The index points at its node** (the forward half of `Store.WF.index`): a handle the index gives for `v`
holds `v`. It is what makes a FOUND intern's handle a node of the kind interned (`intern_node`), so that a walk's
answer is `LiveE` with no `Store.WF`. -/
def IdxOK (st : Store) : Prop :=
  ∀ (v : Node) (h : Handle), st.index[v]? = some h → st.node? h = some v

/-- **The other half of the index, and the nodes' ends**: every node is in the index at its handle, and ends below `top`. With `ExtB.below` this is what lets
`Store.WF` go BACK from a later store to an earlier one (`wf_back`). -/
structure FullOK (st : Store) : Prop where
  index : ∀ (v : Node) (h : Handle), st.node? h = some v → st.index[v]? = some h
  span : ∀ (g : Handle) (ent : Entry), st.nodes[g]? = some ent → g + ent.node.words ≤ st.top

/-- The invariant the relation carries: `TopOK`, `IdxOK` and `FullOK`. -/
def StOK (st : Store) : Prop := TopOK st ∧ IdxOK st ∧ FullOK st

/-- **The store grows above its top**: `Store.Ext`, and below the old `top` every handle holds what it held, an absent entry included. -/
structure ExtB (st st' : Store) : Prop extends Store.Ext st st' where
  below : ∀ g : Handle, g < st.top → st'.nodes[g]? = st.nodes[g]?

instance {st st' : Store} : Coe (ExtB st st') (Store.Ext st st') := ⟨ExtB.toExt⟩

theorem ExtB.refl (st : Store) : ExtB st st := ⟨Store.Ext.refl st, fun _ _ => rfl⟩

theorem ExtB.trans {a b c : Store} (h1 : ExtB a b) (h2 : ExtB b c) : ExtB a c :=
  ⟨h1.toExt.trans h2.toExt, fun g hg => (h2.below g (Nat.lt_of_lt_of_le hg h1.top)).trans (h1.below g hg)⟩

/-- **The step extends the store**: from a store whose nodes lie below `top` and whose index points at its
nodes, one with the same two properties that keeps every node of the first. -/
def ExtTop (st st' : Store) : Prop :=
  StOK st → StOK st' ∧ ExtB st st'

@[refl] theorem ExtTop.refl (st : Store) : ExtTop st st := fun h => ⟨h, ExtB.refl st⟩

theorem ExtTop.trans {a b c : Store} (h1 : ExtTop a b) (h2 : ExtTop b c) : ExtTop a c := fun ha =>
  ⟨(h2 (h1 ha).1).1, (h1 ha).2.trans (h2 (h1 ha).1).2⟩

/-- `ExtTop.trans` under the name the replayed proofs use for field notation (`DeclFlags.trans'` there has the
same order: first step first). -/
theorem ExtTop.trans' {a b c : Store} (h1 : ExtTop a b) (h2 : ExtTop b c) : ExtTop a c := h1.trans h2

/-- `ExtTop.trans` in the order of an equation chain of the numbers (`x.trans y` with `x` the LATER step), the
order the replayed `DK` layer is written in. -/
theorem ExtTop.transR {a b c : Store} (h2 : ExtTop b c) (h1 : ExtTop a b) : ExtTop a c := h1.trans h2

theorem extTop_of_eq {st st' : Store} (h : st' = st) : ExtTop st st' := h ▸ ExtTop.refl st

/-- A store with the same nodes, index, `top` and `cap` (a write of another field: `res`, `decl`, the flags). -/
theorem ExtTop.of_same {st st' : Store} (hn : st'.nodes = st.nodes) (hx : st'.index = st.index)
    (ht : st'.top = st.top) (hc : st'.cap = st.cap) (hG : st'.ctx = st.ctx) : ExtTop st st' := fun h =>
  ⟨⟨fun g ent he => by rw [hn] at he; rw [ht]; exact h.1 g ent he,
    fun v g hg => by rw [hx] at hg; unfold Store.node?; rw [hn]; exact h.2.1 v g hg,
    ⟨fun v g hg => by unfold Store.node? at hg; rw [hn] at hg; rw [hx]; exact h.2.2.index v g hg,
      fun g ent he => by rw [hn] at he; rw [ht]; exact h.2.2.span g ent he⟩⟩,
    ⟨⟨fun g ent he => by rw [hn]; exact he, by rw [ht]; exact Nat.le_refl _, hc, hG⟩, fun g _ => by rw [hn]⟩⟩

/-- What is open is nothing to the invariant. -/
theorem StOK.withCtx {st : Store} (h : StOK st) (G : List Handle) : StOK (st.withCtx G) := ⟨h.1, h.2.1, ⟨h.2.2.index, h.2.2.span⟩⟩

/-- **A step under another open context, the first one put back.** -/
theorem ExtTop.ctx {a b c : Store} {G : List Handle} (h1 : ExtTop a b) (h2 : ExtTop (b.withCtx G) c) : ExtTop a (c.withCtx a.ctx) := fun ha => by
  obtain ⟨hb, e1⟩ := h1 ha
  obtain ⟨hc, e2⟩ := h2 (hb.withCtx G)
  exact ⟨hc.withCtx _, ⟨fun g ent he => e2.nodes g ent (e1.nodes g ent he), Nat.le_trans e1.top e2.top, e2.cap.trans e1.cap, rfl⟩,
    fun g hg => (e2.below g (Nat.lt_of_lt_of_le hg e1.top)).trans (e1.below g hg)⟩

theorem TopOK.of_WF {st : Store} (h : st.WF) : TopOK st := fun _ _ he => h.lt_top he

theorem IdxOK.of_WF {st : Store} (h : st.WF) : IdxOK st := fun v g hg => (h.index v g).1 hg

theorem FullOK.of_WF {st : Store} (h : st.WF) : FullOK st := ⟨fun v g hg => (h.index v g).2 hg, fun g ent he => (h.span g ent he).2⟩

theorem StOK.of_WF {st : Store} (h : st.WF) : StOK st := ⟨TopOK.of_WF h, IdxOK.of_WF h, FullOK.of_WF h⟩

/-- **What a caller takes**: on a well-formed store, the step's `Ext`. -/
theorem ExtTop.ext {st st' : Store} (h : ExtTop st st') (hwf : st.WF) : Store.Ext st st' :=
  (h (StOK.of_WF hwf)).2

theorem ExtTop.stOK {st st' : Store} (h : ExtTop st st') (ht : StOK st) : StOK st' := (h ht).1

/-! ## The store's primitive writes -/

/-- **A node added at `top`** (one that the index does not have) keeps every node, leaves every node below the new `top`, and its index points
at its nodes, at all of them. -/
theorem addNode_extTop (st : Store) (v : Node) (hv : st.index[v]? = none) : ExtTop st (ConLecheX86.Link.addNode st v) := by
  intro ht
  have hwp := Node.words_pos v
  refine ⟨⟨fun g ent he => ?_, fun w g hg => ?_, ⟨fun w g hg => ?_, fun g ent he => ?_⟩⟩, ⟨⟨fun g ent he => ?_, ?_, rfl, rfl⟩, fun g hg => ?_⟩⟩
  · rw [ConLecheX86.Link.addNode_nodes] at he
    show g < st.top + v.words
    split at he
    · rename_i hg; rw [← hg]; exact Nat.lt_add_of_pos_right hwp
    · exact Nat.lt_of_lt_of_le (ht.1 g ent he) (Nat.le_add_right _ _)
  · rw [ConLecheX86.Link.addNode_index] at hg
    unfold Store.node?
    rw [ConLecheX86.Link.addNode_nodes]
    split at hg
    · rename_i hvw
      obtain rfl := Option.some.inj hg
      subst hvw
      simp
    · have hn := ht.2.1 w g hg
      unfold Store.node? at hn
      cases he : st.nodes[g]? with
      | none => rw [he] at hn; cases hn
      | some ent =>
        have hne : st.top ≠ g := Nat.ne_of_gt (ht.1 g ent he)
        rw [ite_eq_right hne]
        first | exact hn | (rw [he] at hn; exact hn)
  · unfold Store.node? at hg
    rw [ConLecheX86.Link.addNode_nodes] at hg
    rw [ConLecheX86.Link.addNode_index]
    split at hg
    · rename_i hg'
      simp only [Option.map_some, Option.some.injEq] at hg
      rw [ite_eq_left hg, hg']
    · have hi := ht.2.2.index w g hg
      have hne : v ≠ w := by rintro rfl; rw [hv] at hi; cases hi
      rw [ite_eq_right hne]; exact hi
  · rw [ConLecheX86.Link.addNode_nodes] at he
    show g + ent.node.words ≤ st.top + v.words
    split at he
    · rename_i hg; cases he; rw [← hg]; exact Nat.le_refl _
    · exact Nat.le_trans (ht.2.2.span g ent he) (Nat.le_add_right _ _)
  · have hne : st.top ≠ g := Nat.ne_of_gt (ht.1 g ent he)
    rw [ConLecheX86.Link.addNode_nodes, ite_eq_right hne, he]
  · show st.top ≤ st.top + v.words
    exact Nat.le_add_right _ _
  · rw [ConLecheX86.Link.addNode_nodes, ite_eq_right (Nat.ne_of_gt hg)]

/-- **A successful intern extends the store**: a found node leaves it, a new one is `addNode`. -/
theorem intern_extTop {st st' : Store} {v : Node} {h : Handle} (hi : st.intern v = some (h, st')) :
    ExtTop st st' := by
  rcases ConLecheX86.Link.intern_cases hi with ⟨_, rfl⟩ | ⟨hn, _, _, _, rfl⟩
  · exact ExtTop.refl _
  · exact addNode_extTop st _ hn

open Lean Meta Elab Tactic in
/-- **`extchain`**: close `ExtTop a b` by `ExtTop.refl` or by a chain of hypotheses `ExtTop x y`. -/
elab "extchain" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOfArity ``ExtTop 2 do throwError "extchain: the goal is not `ExtTop _ _`"
  let src := t.appFn!.appArg!
  let dst := t.appArg!
  let mut edges : Array (Lean.Expr × Lean.Expr × Lean.Expr) := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    if ty.isAppOfArity ``ExtTop 2 then
      edges := edges.push (ty.appFn!.appArg!, ty.appArg!, d.toExpr)
  let mut reached : Array (Lean.Expr × Lean.Expr) := #[(src, ← mkAppM ``ExtTop.refl #[src])]
  let mut i := 0
  while i < reached.size do
    let (cur, prf) := reached[i]!
    i := i + 1
    if ← isDefEq cur dst then
      if ← isDefEq (← inferType prf) t then
        g.assign prf
        replaceMainGoal []
        return
    for (a, b, p) in edges do
      if ← isDefEq cur a then
        let mut new := true
        for (r, _) in reached do
          if ← isDefEq r b then new := false
        if new then
          reached := reached.push (b, ← mkAppOptM ``ExtTop.trans #[none, none, none, prf, p])
  throwError "extchain: no chain of `ExtTop` hypotheses reaches the goal"

/-- The closer of a walk case at `ExtTop`: `wclose`'s clean-up, then `extchain`. -/
macro "wcloseX " hg:ident : tactic => `(tactic| ((try simp only [Option.some.injEq, Prod.mk.injEq,
  reduceCtorEq, WS.record] at $hg:ident) <;> (try obtain ⟨_, _⟩ := $hg:ident) <;> (try subst_vars) <;>
  first | extchain | (simp_all <;> extchain) | simp_all))

/-! ## The store walks `inst1W` and `instListW` (`EnvKeepRead`'s, at `ExtTop`) -/

theorem ws_internX {s : WS} {v : NodeE} {r : Handle} {s' : WS} (h : s.intern v = some (r, s')) :
    ExtTop s.st s'.st := by
  unfold WS.intern at h
  split at h
  · rename_i h1 st1 hi
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact intern_extTop hi
  · cases h

theorem ws_rebuildX {s : WS} {h : Handle} {o n : NodeE} {r : Handle} {s' : WS}
    (hr : s.rebuild h o n = some (r, s')) : ExtTop s.st s'.st := by
  unfold WS.rebuild at hr
  split at hr
  · simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨-, rfl⟩ := hr
    exact ExtTop.refl _
  · exact ws_internX hr

theorem ws_withMemoX {u : MemoPolicy} {h : Handle} {c : Nat} {s : WS} {k : WS → Option (Handle × WS)}
    (hk : ∀ r s', k s = some (r, s') → ExtTop s.st s'.st) {r : Handle} {s' : WS}
    (hg : withMemo u h c s k = some (r, s')) : ExtTop s.st s'.st := by
  unfold withMemo at hg
  repeat' split at hg
  all_goals fwd [hk]
  all_goals wcloseX hg

theorem inst1Go_ext (v : Handle) : ∀ (h d : Nat) (s : WS) (r : Handle) (s' : WS),
    inst1Go v h d s = some (r, s') → ExtTop s.st s'.st := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
  intro d s r s' hg
  rw [inst1Go] at hg
  repeat' split at hg
  all_goals
    fwd [ih _ (by assumption) _ _ _ _, ws_rebuildX, ws_internX]
  all_goals wcloseX hg

theorem inst1W_ext {st st' : Store} {e v r : Handle} {d : Nat} (hg : inst1W st e v d = some (r, st')) :
    ExtTop st st' := by
  unfold inst1W at hg
  split at hg
  · rename_i r1 s1 h1
    have := inst1Go_ext v e d { st := st } r1 s1 h1
    simp only [Option.some.injEq, Prod.mk.injEq] at hg
    obtain ⟨-, rfl⟩ := hg
    exact this
  · cases hg

theorem instListEnter_ofX {u : MemoPolicy} {args : Array Handle} {k c : Nat}
    (hgo : ∀ (d : Nat) (s : WS) (r : Handle) (s' : WS), instListGo u args k c d s = some (r, s') →
      ExtTop s.st s'.st)
    {d : Nat} {s : WS} {r : Handle} {s' : WS} (he : instListEnter u args k c d s = some (r, s')) :
    ExtTop s.st s'.st := by
  rw [instListEnter] at he
  split at he
  · wcloseX he
  · exact hgo _ _ _ _ he

theorem instListGo_ext (u : MemoPolicy) (args : Array Handle) :
    ∀ (k h d : Nat) (s : WS) (r : Handle) (s' : WS),
      instListGo u args k h d s = some (r, s') → ExtTop s.st s'.st := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
  intro h
  induction h using Nat.strongRecOn with
  | ind h ihh =>
  intro d s r s' hg
  rw [instListGo] at hg
  simp only [] at hg
  repeat' split at hg
  all_goals
    fwd [ihk _ (by assumption) _ _ _ _ _, ws_internX,
      ws_withMemoX (fun _ _ hk => by
        repeat' split at hk
        all_goals fwd [instListEnter_ofX (ihh _ (by assumption)), ws_internX]
        all_goals wcloseX hk)]
  all_goals wcloseX hg

theorem instListW_ext {u : MemoPolicy} {st st' : Store} {e r : Handle} {args : Array Handle}
    {d : Nat} (hg : instListW u st e args d = some (r, st')) : ExtTop st st' := by
  unfold instListW at hg
  repeat' split at hg
  all_goals fwd [instListGo_ext u args _ _ _ _ _ _]
  all_goals wcloseX hg

namespace Knot

/-- **A run of a knot slot that answers extends the store.** -/
abbrev KExtKeep {α : Type} (c : RM α) : Prop :=
  Keeps (fun s s' : RState => ExtTop s.store s'.store) c

theorem kExtKeep_of_stateSame {α : Type} {c : RM α} (h : KStateSame c) : KExtKeep c :=
  keeps_mono (fun _ _ he => by subst he; exact ExtTop.refl _) h

theorem kExtKeep_pure {α : Type} (a : α) : KExtKeep (pure a : RM α) :=
  keeps_pure (fun s s' : RState => ExtTop s.store s'.store) (fun _ => ExtTop.refl _) a

theorem kExtKeep_bind {α β : Type} {c : RM α} {f : α → RM β} (hc : KExtKeep c)
    (hf : ∀ a, KExtKeep (f a)) : KExtKeep (c >>= f) :=
  keeps_bind (fun _ _ _ h1 h2 => h1.trans h2) hc hf

theorem kExtKeep_throw {α : Type} (e : Stop) : KExtKeep (throw e : RM α) := keeps_throw e

/-- **An opened binder**: behind the body the open context is put back, so what the body keeps is kept. -/
theorem kExtKeep_withOpen {α : Type} {d : Nat} {T : Handle} {body : Handle → RM α} {first : Bool} (hb : ∀ v, KExtKeep (body v)) :
    KExtKeep (withOpen d T body first) := fun s s' r h => by
  obtain ⟨-, -, v, st, s₁, hi, -, hr, rfl⟩ := OpenRun.withOpen_run h
  have h1 := hi (fun a b => ExtTop a b) (fun _ => ExtTop.refl _) (fun _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h => intern_extTop h)
  exact h1.ctx (hb v _ s₁ r hr)

/-- A nest closed: nodes are interned, nothing else. -/
theorem kExtKeep_closeH (d : Nat) (vs : List Handle) (e : Handle) (c : Nat) : KExtKeep (closeH d vs e c) := fun s s' r h => by
  obtain ⟨st, h1, rfl⟩ := OpenRun.runW_ok h
  exact OpenRun.closeW_interned h1 (fun a b => ExtTop a b) (fun _ => ExtTop.refl _) (fun _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h => intern_extTop h)

/-- **A cache write**: `modify f` keeps whatever `f` keeps. -/
theorem kExtKeep_modify {f : RState → RState} (hf : ∀ s, ExtTop s.store (f s).store) :
    KExtKeep (modify f : RM Unit) := by
  intro s s' a h
  have he : (((), f s) : Unit × RState) = (a, s') := Except.ok.inj h
  have hs : f s = s' := congrArg Prod.snd he
  rw [← hs]
  exact hf s

theorem kExtKeep_asks {α : Type} {m : RM α} (h : KExtKeep m) : KExtKeep (asks m) := fun s s' a hr => h s.asked s' a hr

theorem kExtKeep_asksIf {α : Type} {b : Bool} {m : RM α} (h : KExtKeep m) : KExtKeep (asksIf b m) := by
  cases b
  · exact h
  · exact kExtKeep_asks h

/-- **The R-bit walk extends the store**: `resMarkH` answers the store with a new `res` field and nothing else
changed, or the store itself (`EnvKeepRead.Knot.resMarkH_decl`'s split). -/
theorem resMarkH_extTop {st : Store} {V : EnvV} {ln : Bool} {ls : Bool × Bool} {k : Handle} {p : Bool × Store}
    (h : resMarkH st V ln ls k = some p) : ExtTop st p.2 := by
  unfold resMarkH at h
  split at h
  · obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ExtTop.of_same rfl rfl rfl rfl rfl
  · obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ExtTop.of_same rfl rfl rfl rfl rfl

/-- **The refresh at a put site extends the store.** -/
theorem fresh_extTop {fe : EnvV} {s s' : RState} {k : Handle} (h : RState.freshFor fe s k = some s') :
    ExtTop s.store s'.store := by
  unfold RState.freshFor at h
  split at h
  · obtain rfl := Option.some.inj h
    exact ExtTop.refl _
  · unfold RState.fresh at h
    split at h
    · obtain ⟨p, hp, hq⟩ := Option.map_eq_some_iff.1 h
      rw [← hq]
      exact resMarkH_extTop hp
    · obtain rfl := Option.some.inj h
      exact ExtTop.refl _

theorem kExtKeep_freshH (fe : EnvV) (k : Handle) : KExtKeep (freshH fe k) := by
  intro s s' a h
  unfold freshH at h
  obtain ⟨s₀, s₁, h1, h2⟩ := gen_bind_ok h
  obtain ⟨ha, hs⟩ := kGet_ok h1
  rw [ha, hs] at h2
  cases hf : RState.freshFor fe s k with
  | none => simp only [hf] at h2; exact (gen_throw_ok h2).elim
  | some t =>
    simp only [hf] at h2
    have he : (((), t) : Unit × RState) = (a, s') := Except.ok.inj h2
    have ht : t = s' := congrArg Prod.snd he
    rw [← ht]
    exact fresh_extTop hf

theorem kExtKeep_putConstTy (k v : Handle) : KExtKeep (putConstTy k v) := by
  unfold putConstTy
  exact kExtKeep_modify (fun s => by split <;> exact ExtTop.refl _)

/-- The mark 'asked once' leaves the store. -/
theorem kExtKeep_markConstTy (k : Handle) : KExtKeep (markConstTy k) := by
  unfold markConstTy
  exact kExtKeep_modify (fun s => ExtTop.refl _)

theorem kExtKeep_putConstVal (k v : Handle) : KExtKeep (putConstVal k v) := by
  unfold putConstVal
  exact kExtKeep_modify (fun s => by split <;> exact ExtTop.refl _)

theorem kExtKeep_putRuleBody (fe : EnvV) (k : Handle × Handle × Handle) (v : Handle) :
    KExtKeep (putRuleBody fe k v) := by
  unfold putRuleBody
  exact kExtKeep_modify (fun s => by
    split <;> first | exact extTop_of_eq (store_putRule _ _ _) | exact ExtTop.refl _)

/-! ## The wrappers -/

theorem kExtKeep_putBM (fe : EnvV) (e : Bool) (a b : Handle) (r : Bool) :
    KExtKeep (putBM fe e a b r) := by
  unfold putBM
  refine kExtKeep_bind (kExtKeep_freshH fe a) (fun _ => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => ?_)
  have hput : KExtKeep (modify fun s => s.putB fe e a b r) :=
    kExtKeep_modify (fun s => extTop_of_eq (store_putB _ _ _ _ _ _))
  split
  · exact kExtKeep_bind (kExtKeep_freshH fe b) (fun _ => hput)
  · exact hput

theorem kExtKeep_putConstTyF (fe : EnvV) (k v : Handle) : KExtKeep (putConstTyF fe k v) := by
  unfold putConstTyF
  exact kExtKeep_bind (kExtKeep_freshH fe k) (fun _ => kExtKeep_putConstTy k v)

theorem kExtKeep_putConstValF (fe : EnvV) (k v : Handle) : KExtKeep (putConstValF fe k v) := by
  unfold putConstValF
  exact kExtKeep_bind (kExtKeep_freshH fe k) (fun _ => kExtKeep_putConstVal k v)

theorem kExtKeep_forM {α : Type} {f : α → RM Unit} (hf : ∀ x, KExtKeep (f x)) :
    ∀ l : List α, KExtKeep (l.forM f)
  | [] => kExtKeep_pure _
  | x :: l => kExtKeep_bind (hf x) (fun _ => kExtKeep_forM hf l)

theorem kExtKeep_memoB (fe : EnvV) (e : Bool) {body : Nat → Handle → Handle → RM Bool}
    (hb : ∀ d a b, KExtKeep (body d a b)) (d : Nat) (a b : Handle) :
    KExtKeep (memoB fe e body d a b) := by
  unfold memoB
  split
  · exact kExtKeep_pure _
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_probeB fe e a b)) (fun o => ?_)
    split
    · exact kExtKeep_pure _
    · refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => ?_)
      refine kExtKeep_bind (hb d a b) (fun r => ?_)
      split
      · exact kExtKeep_bind (kExtKeep_modify (fun s => extTop_of_eq (store_putBRaw _ _ _ _))) (fun _ => kExtKeep_pure _)
      · exact kExtKeep_bind (kExtKeep_putBM fe e a b r) (fun _ => kExtKeep_pure _)

theorem kExtKeep_constTyAtFH (fe : EnvV) {compute : Handle → RM Handle}
    (hc : ∀ k, KExtKeep (compute k)) (k : Handle) : KExtKeep (constTyAtFH fe compute k) := by
  unfold constTyAtFH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_probeConstTyAt k)) (fun o => ?_)
  split
  · exact kExtKeep_pure _
  · refine kExtKeep_bind (hc k) (fun i => ?_)
    exact kExtKeep_bind (kExtKeep_putConstTyF fe k i) (fun _ => kExtKeep_pure _)

theorem kExtKeep_constValAtFH (fe : EnvV) {compute : Handle → RM Handle}
    (hc : ∀ k, KExtKeep (compute k)) (k : Handle) : KExtKeep (constValAtFH fe compute k) := by
  unfold constValAtFH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_probeConstVal k)) (fun o => ?_)
  split
  · exact kExtKeep_pure _
  · refine kExtKeep_bind (hc k) (fun i => ?_)
    exact kExtKeep_bind (kExtKeep_putConstValF fe k i) (fun _ => kExtKeep_pure _)

theorem kExtKeep_ruleBodyAtH (fe : EnvV) {compute : Handle × Handle × Handle → RM Handle}
    (hc : ∀ k, KExtKeep (compute k)) (k : Handle × Handle × Handle) :
    KExtKeep (ruleBodyAtH fe compute k) := by
  unfold ruleBodyAtH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_probeRuleBody k)) (fun o => ?_)
  split
  · exact kExtKeep_pure _
  · refine kExtKeep_bind (hc k) (fun i => ?_)
    exact kExtKeep_bind (kExtKeep_putRuleBody fe k i) (fun _ => kExtKeep_pure _)

/-! ## The knot: the level recursion, with the five bodies as its only obligation -/

/-- **Every slot of a knot record extends the store.** -/
structure KnotKeepsX (K : KnotH) : Prop where
  whnfCore : ∀ c d i, KExtKeep (K.whnfCore c d i)
  whnf : ∀ d i, KExtKeep (K.whnf d i)
  infer : ∀ d i, KExtKeep (K.infer d i)
  inferIO : ∀ d i, KExtKeep (K.inferIO d i)
  defeq : ∀ d a b, KExtKeep (K.defeq d a b)
  defeqE : ∀ d a b, KExtKeep (K.defeqE d a b)

structure BodiesKeepX (B : Bodies) : Prop where
  whnfCore : ∀ e K, KnotKeepsX K → ∀ c d i, KExtKeep (B.whnfCore e K c d i)
  whnf : ∀ e K, KnotKeepsX K → ∀ d i, KExtKeep (B.whnf e K d i)
  infer : ∀ e K, KnotKeepsX K → ∀ d i, KExtKeep (B.infer e K d i)
  inferIO : ∀ e K, KnotKeepsX K → ∀ d i, KExtKeep (B.inferIO e K d i)
  defeq : ∀ e K, KnotKeepsX K → ∀ d a b, KExtKeep (B.defeq e K d a b)
  inferW : ∀ e K, KnotKeepsX K → ∀ d i p, KExtKeep (B.inferW e K d i p)

/-- Level `0` stops in every slot. -/
theorem knotKeepsX_exhausted : KnotKeepsX KnotH.exhausted where
  whnfCore := fun _ _ _ => kExtKeep_throw _
  whnf := fun _ _ => kExtKeep_throw _
  infer := fun _ _ => kExtKeep_throw _
  inferIO := fun _ _ => kExtKeep_throw _
  defeq := fun _ _ _ => kExtKeep_throw _
  defeqE := fun _ _ _ => kExtKeep_throw _

end Knot

end ConLecheX86.Prove.F11.ExtKeep
