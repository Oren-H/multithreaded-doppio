import ConLecheX86.Prove.F11.Tier
import ConLecheX86.Prove.F11.KnotKeepInfer
import ConLecheX86.M4b.GenRec
import ConLecheX86.M4b.RecCheck
import ConLecheX86.M4b.BlockRec

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead

namespace ConLecheX86.Prove.F11.DeclKeepA

/-- The three numbers, as a value. -/
abbrev Flags := Std.HashMap Handle Nat × Bool × Bool × Bool

/-- The three numbers of a store. -/
abbrev flags (st : Store) : Flags := (st.decl, st.natRes, st.strRes)

theorem declFlags_iff {st st' : Store} : DeclFlags st st' ↔ flags st' = flags st := Iff.rfl

/-! ## The store's maker and the walk state -/

/-- `Store.intern` keeps all three (the shared fact; `EnvKeepRead.intern_flags`). -/
theorem storeIntern_decl {st st' : Store} {v : Node} {h : Handle} (hr : st.intern v = some (h, st')) :
    DeclFlags st st' := intern_flags hr

/-- `Store.intern`, in the form the walks' search takes. -/
theorem sI {st st' : Store} {v : Node} {h : Handle} {D : Flags}
    (hr : st.intern v = some (h, st')) (hD : flags st = D) : flags st' = D :=
  (storeIntern_decl hr).trans hD

theorem sLs {st st' : Store} {u h : Handle} {D : Flags}
    (hr : st.mkLSucc u = some (h, st')) (hD : flags st = D) : flags st' = D := sI hr hD
theorem sLm {st st' : Store} {u v h : Handle} {D : Flags}
    (hr : st.mkLMax u v = some (h, st')) (hD : flags st = D) : flags st' = D := sI hr hD
theorem sLi {st st' : Store} {u v h : Handle} {D : Flags}
    (hr : st.mkLIMax u v = some (h, st')) (hD : flags st = D) : flags st' = D := sI hr hD
theorem sLl {st st' : Store} {us : List Handle} {h : Handle} {D : Flags}
    (hr : st.internLs us = some (h, st')) (hD : flags st = D) : flags st' = D := sI hr hD

theorem wI {s s' : WS} {v : NodeE} {h : Handle} {D : Flags}
    (hr : s.intern v = some (h, s')) (hD : flags s.st = D) : flags s'.st = D := by
  unfold WS.intern at hr
  cases hi : s.st.internE v with
  | none => rw [hi] at hr; cases hr
  | some q =>
    rw [hi] at hr
    obtain ⟨h1, st1⟩ := q
    cases hr
    exact sI hi hD

theorem wB {s s' : WS} {h : Handle} {o n : NodeE} {r : Handle} {D : Flags}
    (hr : s.rebuild h o n = some (r, s')) (hD : flags s.st = D) : flags s'.st = D := by
  unfold WS.rebuild at hr
  split at hr
  · cases hr; exact hD
  · exact wI hr hD

theorem wR {s : WS} {h : Handle} {c : Nat} {r : Handle} {D : Flags}
    (hD : flags s.st = D) : flags (s.record h c r).st = D := hD

/-- `withMemo`: a memo hit keeps the walk state's store; a miss is the descent's, then a memo write. -/
theorem wM {p : MemoPolicy} {h : Handle} {c : Nat} {s s' : WS} {desc : WS → Option (Handle × WS)}
    {r : Handle} {D : Flags}
    (hr : withMemo p h c s desc = some (r, s')) (hD : flags s.st = D)
    (hd : ∀ r1 s1, desc s = some (r1, s1) → flags s1.st = D) : flags s'.st = D := by
  unfold withMemo at hr
  split at hr
  · split at hr
    · cases hr; exact hD
    · cases hdsc : desc s with
      | none => rw [hdsc] at hr; cases hr
      | some q =>
        rw [hdsc] at hr
        obtain ⟨r1, s1⟩ := q
        cases hr
        exact hd _ s1 hdsc
  · exact hd _ _ hr

set_option hygiene false in
scoped macro "dkA_walk" : tactic => `(tactic| (
  repeat' (first
    | (refine wM hr hD ?_; intro _ _ hr; try dsimp only at hr)
    | (cases hr; done)
    | (split at hr))
  all_goals (try cases hr)
  all_goals (first | assumption | solve_by_elim (maxDepth := 24) only [*, wI, wB, wR, sI, sLs, sLm, sLi, sLl])))

/-! ## The walks keep `decl` -/

theorem inst1W_keepsDecl {st st' : Store} {e v r : Handle} {d : Nat}
    (hr : inst1W st e v d = some (r, st')) : DeclFlags st st' := EnvKeepRead.inst1W_decl hr

theorem inst1Go_keepsDecl (v : Handle) : ∀ (h : Handle) (d : Nat) (s : WS) (r : Handle) (s' : WS)
    (D : Flags), inst1Go v h d s = some (r, s') → flags s.st = D → flags s'.st = D :=
  fun h d s r s' _ hr hD => (EnvKeepRead.inst1Go_decl v h d s r s' hr).trans hD

theorem absRangeW_keepsDecl {p : MemoPolicy} {st st' : Store} {e r : Handle} {d k c : Nat}
    (hr : absRangeW p st e d k c = some (r, st')) : DeclFlags st st' :=
  KnotKeepInfer.absRangeW_decl hr

theorem absRange_keepsDecl (p : MemoPolicy) (d k : Nat) : ∀ (h : Handle),
    (∀ (c : Nat) (s : WS) (r : Handle) (s' : WS) (D : Flags),
      absRangeGo p d k h c s = some (r, s') → flags s.st = D → flags s'.st = D) ∧
    (∀ (c : Nat) (s : WS) (r : Handle) (s' : WS) (D : Flags),
      absRangeEnter p d k h c s = some (r, s') → flags s.st = D → flags s'.st = D) :=
  fun h =>
    ⟨fun c s r s' _ hr hD => (KnotKeepInfer.absRangeGo_decl p d k h c s r s' hr).trans hD,
     fun _c _s _r _s' _ hr hD =>
       (KnotKeepInfer.absRangeEnter_of (KnotKeepInfer.absRangeGo_decl p d k h) hr).trans hD⟩

theorem substLW_keepsDecl (ks us : List Handle) : ∀ (h : Handle) (st : Store) (r : Handle) (st' : Store)
    (D : Flags), substLW st ks us h = some (r, st') → flags st = D → flags st' = D := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
  have ih' : ∀ {m st r st' D}, substLW st ks us m = some (r, st') → m < h → flags st = D → flags st' = D :=
    fun hr hm hD => ih _ hm _ _ _ _ hr hD
  intro st r st' D hr hD
  rw [substLW] at hr
  dkA_walk

theorem substLsW_keepsDecl (ks us : List Handle) : ∀ (l : List Handle) (st : Store) (r : List Handle) (st' : Store)
    (D : Flags), substLsW ks us st l = some (r, st') → flags st = D → flags st' = D := by
  intro l
  induction l with
  | nil => intro st r st' D hr hD; rw [substLsW] at hr; cases hr; exact hD
  | cons v vs ih =>
    have ih' : ∀ {st r st' D}, substLsW ks us st vs = some (r, st') → flags st = D → flags st' = D :=
      fun hr hD => ih _ _ _ _ hr hD
    have hv : ∀ {h st r st' D}, substLW st ks us h = some (r, st') → flags st = D → flags st' = D :=
      fun hr hD => substLW_keepsDecl ks us _ _ _ _ _ hr hD
    intro st r st' D hr hD
    rw [substLsW] at hr
    dkA_walk

theorem substLsNodeW_keepsDecl {st st' : Store} {ks us : List Handle} {ush r : Handle} {D : Flags}
    (hr : substLsNodeW st ks us ush = some (r, st')) (hD : flags st = D) : flags st' = D := by
  have hl : ∀ {st r st' D} {l : List Handle}, substLsW ks us st l = some (r, st') → flags st = D → flags st' = D :=
    fun hr hD => substLsW_keepsDecl ks us _ _ _ _ _ hr hD
  unfold substLsNodeW at hr
  dkA_walk

theorem instLP_keepsDecl (p : MemoPolicy) (ks us : List Handle) : ∀ (h : Handle),
    (∀ (s : WS) (r : Handle) (s' : WS) (D : Flags),
      instLPGo p ks us h s = some (r, s') → flags s.st = D → flags s'.st = D) ∧
    (∀ (s : WS) (r : Handle) (s' : WS) (D : Flags),
      instLPEnter p ks us h s = some (r, s') → flags s.st = D → flags s'.st = D) := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
  have ih' : ∀ {m s r s' D}, instLPEnter p ks us m s = some (r, s') → m < h → flags s.st = D →
flags       s'.st = D :=
    fun hr hm hD => (ih _ hm).2 _ _ _ _ hr hD
  have hl : ∀ {h st r st' D}, substLW st ks us h = some (r, st') → flags st = D → flags st' = D :=
    fun hr hD => substLW_keepsDecl ks us _ _ _ _ _ hr hD
  have hn : ∀ {ush st r st' D}, substLsNodeW st ks us ush = some (r, st') → flags st = D → flags st' = D :=
    fun hr hD => substLsNodeW_keepsDecl hr hD
  have hgo : ∀ (s : WS) (r : Handle) (s' : WS) (D : Flags),
      instLPGo p ks us h s = some (r, s') → flags s.st = D → flags s'.st = D := by
    intro s r s' D hr hD
    rw [instLPGo] at hr
    dkA_walk
  refine ⟨hgo, ?_⟩
  intro s r s' D hr hD
  rw [instLPEnter] at hr
  split at hr
  · cases hr; exact hD
  · exact hgo _ _ _ _ hr hD

theorem instLPW_keepsDecl {p : MemoPolicy} {st st' : Store} {ks us : List Handle} {e r : Handle}
    (hr : instLPW p st ks us e = some (r, st')) : DeclFlags st st' := by
  unfold instLPW at hr
  repeat' (first | (cases hr; done) | (split at hr))
  all_goals (try cases hr)
  all_goals (first | rfl | exact (instLP_keepsDecl p ks us e).1 _ _ _ _ (by assumption) rfl)

/-! ## Runs of the tier's monad that keep `decl` -/

/-- **A run keeps the declaration words**: every accepting run leaves `store.decl` as it found it. -/
def DK {ε α : Type} (m : StateT RState (Except ε) α) : Prop :=
  ∀ σ v σ', m σ = .ok (v, σ') → DeclFlags σ.store σ'.store

theorem DK.pure {ε α : Type} (a : α) : DK (Pure.pure a : StateT RState (Except ε) α) := by
  intro σ v σ' h
  have h' : (Except.ok (a, σ) : Except ε (α × RState)) = .ok (v, σ') := h
  cases h'; rfl

theorem DK.bind {ε α β : Type} {m : StateT RState (Except ε) α} {f : α → StateT RState (Except ε) β}
    (h1 : DK m) (h2 : ∀ a, DK (f a)) : DK (m >>= f) := by
  intro σ v σ' h
  have e : (m >>= f) σ = (m σ) >>= (fun p => f p.1 p.2) := rfl
  rw [e] at h
  cases hm : m σ with
  | error x => rw [hm] at h; exact nomatch h
  | ok p =>
    rw [hm] at h
    obtain ⟨a, σ1⟩ := p
    exact (h2 a σ1 v σ' h).trans (h1 σ a σ1 hm)

theorem DK.fail {α : Type} (x : CheckError) : DK (@Ind.fail RState α x) := by
  intro σ v σ' h
  have h' : (Except.error x.exit : Except Exit (α × RState)) = .ok (v, σ') := h
  cases h'

theorem DK.ite {ε α : Type} {c : Prop} [Decidable c] {a b : StateT RState (Except ε) α} (ha : DK a)
    (hb : DK b) : DK (if c then a else b) := by
  split
  · exact ha
  · exact hb

theorem DK.dite {ε α : Type} {c : Prop} [Decidable c] {a : c → StateT RState (Except ε) α}
    {b : ¬c → StateT RState (Except ε) α} (ha : ∀ h, DK (a h)) (hb : ∀ h, DK (b h)) :
    DK (if h : c then a h else b h) := by
  split
  · exact ha _
  · exact hb _

/-- A join point of a `do` block (a `have` of a run-valued function): its runs keep `decl`, and the rest
is proved for any function whose runs do. -/
theorem DK.let_fn {ε β γ α : Type} {v : β → StateT RState (Except ε) γ}
    {k : (β → StateT RState (Except ε) γ) → StateT RState (Except ε) α}
    (hv : ∀ b, DK (v b)) (hk : ∀ j : β → StateT RState (Except ε) γ, (∀ b, DK (j b)) → DK (k j)) :
    DK (k v) := hk v hv

/-- Any other `have` (a value): the rest is proved for every value. -/
theorem DK.let_gen {ε β α : Type} {v : β} {k : β → StateT RState (Except ε) α} (hk : ∀ x, DK (k x)) :
    DK (k v) := hk v

open Lean Meta Elab Tactic in
/-- A `have` at the head of a `DK` goal, kept abstract (no inlining of join points). -/
scoped elab "dkA_let" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    unless t.isAppOfArity ``DK 3 do throwError "dkA_let: not a DK goal"
    let m := t.appArg!
    let .letE n ty v b _ := m | throwError "dkA_let: not a let"
    let k := Expr.lam n ty b .default
    let isJp ← match (← whnfR ty) with
      | .forallE _ _ cod _ =>
        if cod.hasLooseBVars then pure false else pure ((← whnfR cod).isAppOf ``StateT)
      | _ => pure false
    let pf ← if isJp then mkAppOptM ``DK.let_fn #[none, none, none, none, some v, some k]
      else mkAppOptM ``DK.let_gen #[none, none, none, some v, some k]
    let gs ← g.apply pf
    let mut out := #[]
    for g' in gs do
      let (_, g'') ← g'.intros
      let ty' ← instantiateMVars (← g''.getType)
      out := out.push (← g''.replaceTargetDefEq (← Core.betaReduce ty'))
    replaceMainGoal out.toList

open Lean Meta Elab Tactic in
/-- A hypothesis `∀ …, DK _` (an induction hypothesis, a join point's), applied by reducible matching. -/
scoped elab "dkA_hyp" : tactic => do
  let g ← getMainGoal
  g.withContext do
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if ty.isForall && ty.getForallBody.isAppOf ``DK then
        try
          let gs ← withReducible (g.apply (.fvar d.fvarId))
          replaceMainGoal gs
          return
        catch _ => pure ()
    throwError "dkA_hyp: no hypothesis applies"

variable (T : TierI)

def KeepsFlags : Prop :=
  (∀ fe n e,
    (∀ d h σ r σ', (T.K fe n e).infer d h σ = .ok (r, σ') → DeclFlags σ.store σ'.store) ∧
    (∀ d a b σ r σ', (T.K fe n e).defeq d a b σ = .ok (r, σ') → DeclFlags σ.store σ'.store) ∧
    (∀ d h σ r σ', (T.K fe n e).whnf d h σ = .ok (r, σ') → DeclFlags σ.store σ'.store)) ∧
  (∀ fe cv a b c σ v σ', T.I.checkConstantVal fe cv a b c σ = .ok (v, σ') → DeclFlags σ.store σ'.store)

theorem dkA_getStore_ok {σ σ1 : RState} {st : Store} (h : (@getStore RState T.I) σ = .ok (st, σ1)) :
    st = σ.store ∧ σ1 = σ := by
  have h' : (Except.ok (T.I.store σ, σ) : Except Exit (Store × RState)) = .ok (st, σ1) := h
  cases h'
  exact ⟨T.store_eq σ, rfl⟩

theorem dkA_setStore_ok {σ σ1 : RState} {st : Store} {u : Unit}
    (h : (@setStore RState T.I st) σ = .ok (u, σ1)) : σ1 = { σ with store := st } := by
  have h' : (Except.ok ((), T.I.setStore σ st) : Except Exit (Unit × RState)) = .ok (u, σ1) := h
  cases h'
  exact T.setStore_eq σ st

theorem dkA_bind_ok {ε α β : Type} {m : StateT RState (Except ε) α} {f : α → StateT RState (Except ε) β}
    {σ σ' : RState} {b : β} (h : (m >>= f) σ = .ok (b, σ')) :
    ∃ a σ1, m σ = .ok (a, σ1) ∧ f a σ1 = .ok (b, σ') := by
  have e : (m >>= f) σ = (m σ) >>= (fun p => f p.1 p.2) := rfl
  rw [e] at h
  cases hm : m σ with
  | error x => rw [hm] at h; exact nomatch h
  | ok p => rw [hm] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem dkA_pure_ok {ε α : Type} {a v : α} {σ σ' : RState}
    (h : (Pure.pure a : StateT RState (Except ε) α) σ = .ok (v, σ')) : v = a ∧ σ' = σ := by
  have h' : (Except.ok (a, σ) : Except ε (α × RState)) = .ok (v, σ') := h
  cases h'; exact ⟨rfl, rfl⟩

theorem dk_getStore : DK (@getStore RState T.I) := by
  intro σ v σ' h
  rw [(dkA_getStore_ok T h).2]

/-- A store write of a walk that keeps `decl`, run at the store just read (`runStoreW`). -/
theorem dk_storeW {α : Type} (f : Store → Option (α × Store))
    (hf : ∀ st a st', f st = some (a, st') → DeclFlags st st') : DK (@runStoreW RState T.I α f) := by
  intro σ v σ' h
  unfold runStoreW at h
  obtain ⟨st, σ1, h1, h2⟩ := dkA_bind_ok h
  obtain ⟨e1, e2⟩ := dkA_getStore_ok T h1
  subst e1; subst σ1
  try dsimp only at h2
  cases hfs : f σ.store with
  | none => rw [hfs] at h2; exact nomatch h2
  | some q =>
    rw [hfs] at h2
    obtain ⟨a, st'⟩ := q
    try dsimp only at h2
    obtain ⟨u, σ2, h3, h4⟩ := dkA_bind_ok h2
    have e2 := dkA_setStore_ok T h3
    obtain ⟨-, e3⟩ := dkA_pure_ok h4
    rw [e3, e2]
    exact hf _ _ _ hfs

theorem dk_intern (v : Node) : DK (@Ind.intern RState T.I v) := by
  intro σ r σ' h
  unfold Ind.intern at h
  obtain ⟨st, σ1, h1, h2⟩ := dkA_bind_ok h
  obtain ⟨e1, e2⟩ := dkA_getStore_ok T h1
  subst e1; subst σ1
  try dsimp only at h2
  cases hfs : σ.store.intern v with
  | none => rw [hfs] at h2; exact nomatch h2
  | some q =>
    rw [hfs] at h2
    obtain ⟨a, st'⟩ := q
    try dsimp only at h2
    obtain ⟨u, σ2, h3, h4⟩ := dkA_bind_ok h2
    have e2 := dkA_setStore_ok T h3
    obtain ⟨-, e3⟩ := dkA_pure_ok h4
    rw [e3, e2]
    exact storeIntern_decl hfs

theorem dk_mapM {α β : Type} {f : α → AM RState β} (hf : ∀ a, DK (f a)) : ∀ l : List α, DK (l.mapM f) := by
  intro l
  induction l with
  | nil => exact DK.pure _
  | cons a l ih =>
    rw [List.mapM_cons]
    exact DK.bind (hf a) fun b => DK.bind ih fun bs => DK.pure _

/-! ### The search -/

scoped syntax "dkA_known" : tactic
macro_rules | `(tactic| dkA_known) => `(tactic| fail "dkA_known: no lemma")
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_getStore)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_intern)
macro_rules | `(tactic| dkA_known) => `(tactic| (apply dk_mapM; intro _))

scoped syntax "dkA" : tactic
macro_rules
  | `(tactic| dkA) => `(tactic| repeat' (first
      | with_reducible exact DK.pure _
      | with_reducible exact DK.fail _
      | with_reducible dkA_known
      | with_reducible assumption
      | dkA_hyp
      | with_reducible (refine DK.bind ?_ (fun _ => ?_))
      | dkA_let
      | with_reducible (refine DK.ite ?_ ?_)
      | with_reducible (refine DK.dite (fun _ => ?_) (fun _ => ?_))
      | (dsimp -zeta only)
      | split))

/-! ### The reads and makers -/

theorem dk_failDanglingE {α : Type} : DK (@failDanglingE RState α) := DK.fail _
theorem dk_failDanglingLs {α : Type} : DK (@failDanglingLs RState α) := DK.fail _
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_failDanglingE)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_failDanglingLs)

theorem dk_internE (v : NodeE) : DK (@internE RState T.I v) := dk_intern T _
theorem dk_internNNode (v : NodeN) : DK (@internNNode RState T.I v) := dk_intern T _
theorem dk_internS (x : String) : DK (@Ind.internS RState T.I x) := dk_intern T _
theorem dk_internBVarE (i : Nat) : DK (@internBVarE RState T.I i) := dk_intern T _
theorem dk_internFVarE (idx : Nat) (ty : Handle) : DK (@internFVarE RState T.I idx ty) := dk_intern T _
theorem dk_internSortE (u : Handle) : DK (@internSortE RState T.I u) := dk_intern T _
theorem dk_internConstE (n us : Handle) : DK (@internConstE RState T.I n us) := dk_intern T _
theorem dk_internAppE (f a : Handle) : DK (@internAppE RState T.I f a) := dk_intern T _
theorem dk_internLamE (ty b : Handle) : DK (@internLamE RState T.I ty b) := dk_intern T _
theorem dk_internForallEE (ty b : Handle) : DK (@internForallEE RState T.I ty b) := dk_intern T _
theorem dk_internLNode (v : NodeL) : DK (@internLNode RState T.I v) := dk_intern T _
theorem dk_internLsNode (us : List Handle) : DK (@internLsNode RState T.I us) := dk_intern T _
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_internE)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_internBVarE)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_internFVarE)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_internSortE)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_internConstE)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_internAppE)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_internLamE)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_internForallEE)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_internLNode)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_internLsNode)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_internNNode)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_internS)

theorem dk_view (h : Handle) : DK (@Ind.view RState T.I h) := by unfold Ind.view; dkA
theorem dk_viewBind (h : Handle) : DK (@Ind.viewBind RState T.I h) := by unfold Ind.viewBind; dkA
theorem dk_viewSort (h : Handle) : DK (@Ind.viewSort RState T.I h) := by unfold Ind.viewSort; dkA
theorem dk_viewLs (h : Handle) : DK (@Ind.viewLs RState T.I h) := by unfold Ind.viewLs; dkA
theorem dk_tagOf (h : Handle) : DK (@Ind.tagOf RState T.I h) := by unfold Ind.tagOf; dkA
theorem dk_readLevelM (h : Handle) : DK (@Ind.readLevelM RState T.I h) := by unfold Ind.readLevelM; dkA
theorem dk_find (fe : EnvV) (n : Handle) : DK (@EnvV.find? RState T.I fe n) := by unfold EnvV.find?; dkA
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_view)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_viewBind)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_viewSort)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_viewLs)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_tagOf)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_readLevelM)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_find)

/-! ## `ib_large_elim_allowed`: `blockLargeElimAllowed` -/

theorem dk_blockLargeElimAllowed (p : BlockShape) (nested : Bool) :
    DK (@blockLargeElimAllowed RState T.I p nested) := by
  unfold blockLargeElimAllowed; dkA

/-- **`ib_large_elim_allowed`'s model declares nothing.** -/
theorem large_elim_decl {p : BlockShape} {nested : Bool} {σ σ' : RState} {v : Bool}
    (h : @blockLargeElimAllowed RState T.I p nested σ = .ok (v, σ')) : DeclFlags σ.store σ'.store :=
  dk_blockLargeElimAllowed T p nested σ v σ' h

/-! ## `ib_target_pins`: `targetRecPins` -/

theorem dk_internName (n : ConLeche.Name) : DK (@internName RState T.I n) := by
  induction n with
  | anonymous => unfold Ind.internName; dkA
  | str pre s ih => unfold Ind.internName; dkA
  | num pre k ih => unfold Ind.internName; dkA
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_internName)

theorem dk_pinBool : DK (@pinBool RState T.I) := by unfold pinBool; dkA
theorem dk_pinBoolTrue : DK (@pinBoolTrue RState T.I) := by unfold pinBoolTrue; dkA
theorem dk_pinBoolFalse : DK (@pinBoolFalse RState T.I) := by unfold pinBoolFalse; dkA
theorem dk_litGuardNamesSh : DK (@litGuardNamesSh RState T.I) := by unfold litGuardNamesSh; dkA
theorem dk_natOpNamesSh : DK (@natOpNamesSh RState T.I) := by unfold natOpNamesSh; dkA
theorem dk_natDivModNamesSh : DK (@natDivModNamesSh RState T.I) := by unfold natDivModNamesSh; dkA
theorem dk_byteOpNamesSh : DK (@byteOpNamesSh RState T.I) := by unfold byteOpNamesSh; dkA
theorem dk_ofListGateNamesSh : DK (@ofListGateNamesSh RState T.I) := by unfold ofListGateNamesSh; dkA
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_byteOpNamesSh)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_ofListGateNamesSh)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_pinBool)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_pinBoolTrue)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_pinBoolFalse)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_litGuardNamesSh)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_natOpNamesSh)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_natDivModNamesSh)

theorem dk_reservedRecBoolSh (n : Handle) : DK (@reservedRecBoolSh RState T.I n) := by
  unfold reservedRecBoolSh; dkA
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_reservedRecBoolSh)

theorem dk_reservedRecName (n : Handle) : DK (@reservedRecName RState T.I n) := by
  unfold reservedRecName; dkA
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_reservedRecName)

theorem dk_blockRecNamesUnreserved (l : List RecShape) : DK (@blockRecNamesUnreserved RState T.I l) := by
  induction l with
  | nil => unfold blockRecNamesUnreserved; dkA
  | cons rc rest ih => unfold blockRecNamesUnreserved; dkA
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_blockRecNamesUnreserved)

theorem dk_blockRecNameSetOk (ms : List MemberShape) (recs : List RecShape) :
    DK (@blockRecNameSetOk RState T.I ms recs) := by
  unfold blockRecNameSetOk; dkA
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_blockRecNameSetOk)

theorem dk_targetRecPins (p : BlockShape) (block : List CInfoH) : DK (@targetRecPins RState T.I p block) := by
  unfold targetRecPins; dkA

/-- **`ib_target_pins`'s model declares nothing.** -/
theorem pins_decl {p : BlockShape} {block : List CInfoH} {σ σ' : RState} {v : Unit}
    (h : @targetRecPins RState T.I p block σ = .ok (v, σ')) : DeclFlags σ.store σ'.store :=
  dk_targetRecPins T p block σ v σ' h

theorem dk_checkConstantVal (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (cv : CValH)
    (a b c : Bool) : DK (@Ind.checkConstantVal RState T.I mode fe cv a b c) := by
  intro σ v σ' h
  exact hT.2 fe cv a b c σ v σ' h
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_checkConstantVal)

theorem dk_classStreamRecs (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (l : List RecShape) :
    DK (@classStreamRecs RState T.I mode fe l) := by
  induction l with
  | nil => unfold classStreamRecs; dkA
  | cons rc rcs ih => unfold classStreamRecs; dkA

theorem stream_recs_decl (hT : KeepsFlags T) {mode : ConLeche.CheckMode} {fe : EnvV} {recs : List RecShape}
    {σ σ' : RState} {v : List CValH}
    (h : @classStreamRecs RState T.I mode fe recs σ = .ok (v, σ')) : DeclFlags σ.store σ'.store :=
  dk_classStreamRecs T hT mode fe recs σ v σ' h

/-! ## `ib_class_former_ty`: `classFormerTy` -/

theorem dk_whnf (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (fuel d : Nat) (e : Handle) :
    DK (@Ind.whnf RState T.I mode fe fuel d e) := by
  intro σ v σ' h
  have h' : (T.K fe fuelTop false).whnf d e σ = .ok (v, σ') := by
    rw [← T.whnf_eq]; exact h
  exact (hT.1 fe fuelTop false).2.2 d e σ v σ' h'
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_whnf)

theorem dk_instantiate1Fast (fuel : Nat) (e v : Handle) (d : Nat) :
    DK (@instantiate1Fast RState T.I fuel e v d) :=
  dk_storeW T _ fun _ _ _ hr => inst1W_keepsDecl hr
theorem dk_abstractRangeFast (fuel : Nat) (e : Handle) (d k c : Nat) :
    DK (@abstractRangeFast RState T.I fuel e d k c) :=
  dk_storeW T _ fun _ _ _ hr => absRangeW_keepsDecl hr
theorem dk_instLPFast (fuel : Nat) (ks : List Handle) (us e : Handle) :
    DK (@instLPFast RState T.I fuel ks us e) := by
  unfold instLPFast
  exact DK.bind (dk_viewLs T us) fun usL => dk_storeW T _ fun _ _ _ hr => instLPW_keepsDecl hr
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_instantiate1Fast)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_abstractRangeFast)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_instLPFast)

theorem dk_piResult (fuel : Nat) (h : Handle) : DK (@piResult RState T.I fuel h) := by
  induction fuel generalizing h with
  | zero => unfold piResult; dkA
  | succ n ih => unfold piResult; dkA
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_piResult)

theorem dk_formerResSortSh (ty : Handle) : DK (@formerResSortSh RState T.I ty) := by
  unfold formerResSortSh; dkA
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_formerResSortSh)

theorem dk_formerDefHeaded (cv : CValH) : DK (@formerDefHeaded RState T.I cv) := by
  unfold formerDefHeaded; dkA
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_formerDefHeaded)

theorem dk_whnfTelescope (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) :
    ∀ (n i : Nat) (e : Handle) (out : List Handle), DK (@whnfTelescope RState T.I mode fe i n e out) := by
  intro n
  induction n with
  | zero => intro i e out; unfold whnfTelescope; dkA
  | succ n ih => intro i e out; unfold whnfTelescope; dkA
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_whnfTelescope)

theorem dk_closeTelescopeGo (i : Nat) : ∀ (bs : List Handle) (k : Nat) (body : Handle),
    DK (@closeTelescopeGo RState T.I i k bs body) := by
  intro bs
  induction bs with
  | nil => intro k body; unfold closeTelescopeGo; dkA
  | cons d bs ih => intro k body; unfold closeTelescopeGo; dkA
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_closeTelescopeGo)

theorem dk_closeTelescope (bs : List Handle) (i : Nat) (body : Handle) :
    DK (@closeTelescope RState T.I bs i body) := by
  unfold closeTelescope; dkA
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_closeTelescope)

theorem dk_reducedFormer (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (cv : CValH) (n : Nat) :
    DK (@reducedFormer RState T.I mode fe cv n) := by
  unfold reducedFormer; dkA
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_reducedFormer)

theorem dk_familyTelescope (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (cv : CValH)
    (caps : IndCapsH) : DK (@familyTelescope RState T.I mode fe cv caps) := by
  unfold familyTelescope; dkA
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_familyTelescope)

theorem dk_classFormerTy (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (formers : List CValH)
    (m : TargetMajor) : DK (@classFormerTy RState T.I mode fe formers m) := by
  unfold classFormerTy; dkA

/-- **`ib_class_former_ty`'s model declares nothing**, given the knot keeps `decl` (its `whnf`). -/
theorem former_ty_decl (hT : KeepsFlags T) {mode : ConLeche.CheckMode} {fe : EnvV} {formers : List CValH}
    {m : TargetMajor} {σ σ' : RState} {v : Handle}
    (h : @classFormerTy RState T.I mode fe formers m σ = .ok (v, σ')) : DeclFlags σ.store σ'.store :=
  dk_classFormerTy T hT mode fe formers m σ v σ' h

end ConLecheX86.Prove.F11.DeclKeepA
